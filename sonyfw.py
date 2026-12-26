#!/usr/bin/env python3
#
# SPDX-License-Identifier: Apache-2.0
#

"""sonyfw - download stock firmware for Sony Xperia devices.

Talks to Sony's public software update service, the one Sony's own
update tools use:

  product/v2                  products, hardware variants and models
  device-service/match/v2     firmware offered to a model with a given
                              Sony Product Code or CDF id
  software-service/...        files of a firmware, linked from the above
  file/<id>                   chunks of a file, linked from the above

Every step but the first two follows the links handed out by the previous
one, nothing here builds or signs those URLs.

Only the Python standard library is needed.
"""

from __future__ import annotations

import argparse
import fcntl
import fnmatch
import gzip
import hashlib
import http.client
import os
import re
import shutil
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from os import path
from typing import BinaryIO, Dict, Iterable, List, NamedTuple, Optional, Tuple
from zipfile import BadZipFile, ZipFile, is_zipfile

VERSION = '1.0'

API_URL = 'https://app.swup.update.sony.net/ess-distribution/public/api'
PRODUCT_LIST_URL = f'{API_URL}/product/v2'
MATCH_URL = f'{API_URL}/device-service/match/v2'

USER_AGENT = f'sonyfw/{VERSION}'
TIMEOUT = 60
RETRIES = 5
READ_BLOCK_SIZE = 1024 * 1024
QUERY_JOBS = 4

HW_SETUP_KEY = 'Default'
SECURITY_STATE_TYPE = 'COMMERCIAL'

# Full firmware which wipes the user data when flashed. CR_SOFTWARE_UPDATE
# is the same set of files flashed without the wipe.
DEFAULT_LOGIC_TYPE = 'SOFTWARE_UPDATE_CONTENT_ERASE'

PROBLEM_NONE = 'NO_PROBLEM'
PROBLEM_OTHER_HW_VARIANT_SUFFIX = '_FROM_OTHER_HW_VARIANT'

# Models from 2021 on are told apart by a Sony Product Code, older ones by
# the CDF id of their customization
PRODUCT_CODE_RE = re.compile(r'\d{8}')
CDF_ID_RE = re.compile(r'\d{4}-\d{4}')
MD5_RE = re.compile(r'[0-9a-f]{32}')

SCAN_MAX_CODES = 2000

PART_EXT = '.part'
# Names of the archives which were unpacked into a firmware folder
UNPACKED_FILE_NAME = '.sonyfw-unpacked'
BOOT_ZIP_NAME = 'boot.zip'
BOOT_DIR_NAME = 'boot'

USER_DEVICES_FILE_NAME = 'devices.txt'


EXAMPLES = """examples:
  sonyfw                               guided download
  sonyfw models pdx246                 models of a product
  sonyfw list XQ-ES72                  customizations of a model
  sonyfw info XQ-ES72 tw               versions and files of a customization
  sonyfw get XQ-ES72 tw                download the latest firmware
  sonyfw get XQ-ES72 tw -v 70.1.A.3.263 --only APP_SW
  sonyfw get XQ-ES72 43041459 --unpack -o firmware
  sonyfw get J9110 1319-2606           older model, by the CDF id of the device

An interrupted download is picked up where it stopped when the same command
is run again.

All the customizations of the models from 2021 on are built in. For older
models only some are, pass the CDF id of the device for the others: it is
shown in the service menu of the device (Service info, Software info,
Customization Version).
"""


class Error(Exception):
    pass


#
# HTTP
#


def open_url(url: str, offset: int = 0):
    if not url.startswith('https://'):
        raise Error(f'Refusing to open {url}, it is not an https link')

    headers = {'User-Agent': USER_AGENT}
    if offset:
        headers['Range'] = f'bytes={offset}-'

    request = urllib.request.Request(url, headers=headers)
    return urllib.request.urlopen(request, timeout=TIMEOUT)


def fetch(url: str) -> bytes:
    error: Optional[Exception] = None

    for attempt in range(RETRIES):
        if attempt:
            time.sleep(attempt)

        try:
            with open_url(url) as response:
                return response.read()
        except urllib.error.HTTPError as e:
            # The service answers bad parameters with a 4xx, retrying is moot
            if 400 <= e.code < 500:
                raise Error(f'Server refused the request ({e.code})') from None
            error = e
        except (urllib.error.URLError, http.client.HTTPException, OSError) as e:
            error = e

    raise Error(f'Failed to reach the update service: {error}')


def fetch_xml(url: str) -> ET.Element:
    data = fetch(url)

    try:
        return ET.fromstring(data)
    except ET.ParseError as e:
        raise Error(f'Unexpected answer from the update service: {e}') from None


def text(element: ET.Element, tag: str) -> str:
    return (element.findtext(tag) or '').strip()


def link(element: ET.Element, tag: str = 'link') -> str:
    link_element = element.find(tag)
    if link_element is None:
        return ''

    return link_element.get('href', '')


#
# Models
#


class Model(NamedTuple):
    name: str
    model_id: str
    hw_variant: str
    hw_variant_id: str
    product: str
    product_id: str
    platform: str


def fetch_models() -> List[Model]:
    root = fetch_xml(PRODUCT_LIST_URL)

    products = {text(p, 'id'): p for p in root.iterfind('products/product')}
    hw_variants = {
        text(h, 'Id'): h for h in root.iterfind('hwvariants/hwvariant')
    }

    models: List[Model] = []
    for model in root.iterfind('models/model'):
        hw_variant_id = text(model, 'hwVariantId')
        hw_variant = hw_variants.get(hw_variant_id)
        if hw_variant is None:
            continue

        product_id = text(hw_variant, 'productId')
        product = products.get(product_id)
        if product is None:
            continue

        models.append(
            Model(
                name=text(model, 'name'),
                model_id=text(model, 'Id'),
                hw_variant=text(hw_variant, 'name'),
                hw_variant_id=hw_variant_id,
                product=text(product, 'name'),
                product_id=product_id,
                platform=text(product, 'updatePlatformKey'),
            )
        )

    models.sort(key=lambda m: (m.product, m.name))
    return models


def normalize(name: str) -> str:
    # pdx246 and PDX-246 are the same thing to whoever types it
    return re.sub(r'[\s_-]+', '', name.lower())


def match_models(models: List[Model], pattern: str) -> List[Model]:
    pattern = normalize(pattern)

    exact = [m for m in models if pattern == normalize(m.name)]
    if exact:
        return exact

    glob = pattern if any(c in pattern for c in '*?[') else f'*{pattern}*'
    return [
        m
        for m in models
        if any(
            fnmatch.fnmatch(normalize(name), glob)
            for name in (m.name, m.hw_variant, m.product, m.platform)
        )
    ]


def find_model(models: List[Model], name: str) -> Model:
    found = match_models(models, name)

    if not found:
        raise Error(f'Unknown model {name}, see the "models" command')
    if len(found) > 1:
        names = ', '.join(m.name for m in found[:12])
        more = ', ...' if len(found) > 12 else ''
        raise Error(f'{name} matches more than one model: {names}{more}')

    return found[0]


#
# Firmware offered to a device
#


class Service:
    def __init__(self, element: ET.Element):
        self.name = text(element, 'name')
        self.customer = text(element, 'customization/customer')
        self.logic_type = text(element, 'logic-type')
        self.version = text(element, 'software-version')
        self.android_version = text(element, 'android-version')
        self.release_state = text(element, 'release-state')
        self.url = link(element)

        codes = [
            text(item, 'sony-product-code')
            for item in element.iterfind('customization/sales-item')
        ]
        codes.append(text(element, 'customization/cdf-id'))
        self.codes = sorted(code for code in codes if code)


def version_key(version: str):
    # 70.2.A.4.203 sorts after 70.1.A.3.263 and 70.2.A.4.22
    return [
        (0, int(part), '') if part.isdigit() else (1, 0, part)
        for part in re.split(r'[.-]', version)
    ]


def code_param(code: str) -> str:
    if PRODUCT_CODE_RE.fullmatch(code):
        return 'SonyProductCode'
    if CDF_ID_RE.fullmatch(code):
        return 'CDFId'

    raise Error(
        f'{code} is neither a Sony Product Code (8 digits) nor a CDF id '
        '(1234-5678)'
    )


def fetch_services(model: Model, code: str) -> Tuple[str, List[Service]]:
    """Returns the problem reported by the service and the firmware found."""

    query = urllib.parse.urlencode(
        {
            'HwSetupKey': HW_SETUP_KEY,
            'HWVariantId': model.hw_variant_id,
            'ModelObjectId': model.model_id,
            'ProductObjectId': model.product_id,
            'SecurityStateType': SECURITY_STATE_TYPE,
            code_param(code): code,
        }
    )
    root = fetch_xml(f'{MATCH_URL}?{query}')

    services = [
        Service(element)
        for element in root.iterfind(
            'device-service-infos/software-device-service-info'
        )
    ]
    services.sort(key=lambda s: (version_key(s.version), s.logic_type))

    return text(root, 'device-problem'), services


def describe_problem(problem: str, model: Model) -> str:
    if problem.endswith(PROBLEM_OTHER_HW_VARIANT_SUFFIX) or problem.endswith(
        '_FROM_OTHER_MODEL'
    ):
        return f'belongs to another model of {model.product}, not {model.name}'
    if problem.endswith('_FROM_OTHER_PRODUCT'):
        return f'belongs to another product, not {model.product}'
    if problem.endswith('_UNKNOWN'):
        return 'is not known to the update service'

    return f'does not match {model.name}: {problem}'


def fetch_model_services(model: Model, code: str) -> List[Service]:
    problem, services = fetch_services(model, code)

    if problem != PROBLEM_NONE:
        raise Error(f'{code} {describe_problem(problem, model)}')
    if not services:
        raise Error(f'No firmware is offered for {model.name} {code}')

    return services


def latest_service(
    services: List[Service],
    logic_type: str = DEFAULT_LOGIC_TYPE,
    version: Optional[str] = None,
) -> Optional[Service]:
    services = [s for s in services if s.logic_type == logic_type]
    if version is not None:
        services = [s for s in services if s.version == version]

    # Sorted by version, last one is the latest
    return services[-1] if services else None


#
# Known customizations
#


class Customization:
    def __init__(self, model: str, name: str, codes: List[str]):
        self.model = model
        self.name = name
        self.codes = codes


def parse_devices(data: str) -> List[Customization]:
    customizations: List[Customization] = []

    for line in data.splitlines():
        line = line.strip()
        if not line or line.startswith('#'):
            continue

        parts = [part.strip() for part in line.split('|')]
        if len(parts) != 3:
            continue

        model, name, codes = parts
        customizations.append(
            Customization(model, name, [c.strip() for c in codes.split(',')])
        )

    return customizations


def user_devices_path() -> str:
    config_dir = os.environ.get('XDG_CONFIG_HOME') or path.join(
        path.expanduser('~'), '.config'
    )
    return path.join(config_dir, 'sonyfw', USER_DEVICES_FILE_NAME)


def load_customizations() -> List[Customization]:
    customizations = parse_devices(DEVICES)

    try:
        with open(user_devices_path(), encoding='utf-8') as f:
            user_customizations = parse_devices(f.read())
    except OSError:
        user_customizations = []

    # What a scan found wins over the built-in list
    known = {(c.model, c.name) for c in user_customizations}
    customizations = [
        c for c in customizations if (c.model, c.name) not in known
    ]

    return customizations + user_customizations


def save_customizations(customizations: List[Customization]):
    file_path = user_devices_path()
    os.makedirs(path.dirname(file_path), exist_ok=True)

    try:
        with open(file_path, encoding='utf-8') as f:
            existing = parse_devices(f.read())
    except OSError:
        existing = []

    merged = {(c.model, c.name): c for c in existing}
    for c in customizations:
        merged[(c.model, c.name)] = c

    with open(file_path, 'w', encoding='utf-8') as f:
        f.write('# Found by "sonyfw scan": model|customization|codes\n')
        for c in merged.values():
            f.write(f'{c.model}|{c.name}|{",".join(c.codes)}\n')


def model_customizations(model: Model) -> List[Customization]:
    customizations = [c for c in load_customizations() if c.model == model.name]
    customizations.sort(key=lambda c: c.name.lower())
    return customizations


def is_code(value: str) -> bool:
    return bool(PRODUCT_CODE_RE.fullmatch(value) or CDF_ID_RE.fullmatch(value))


def find_customization(model: Model, value: str) -> List[Customization]:
    """Customizations of a model matching a code, a name or part of a name."""

    customizations = model_customizations(model)
    lowered = value.lower()

    for exact in (
        [c for c in customizations if value in c.codes],
        [c for c in customizations if c.name.lower() == lowered],
    ):
        if exact:
            return exact

    return [c for c in customizations if lowered in c.name.lower()]


def resolve_code(model: Model, value: str) -> str:
    if is_code(value):
        return value

    found = find_customization(model, value)
    if not found:
        raise Error(
            f'No customization of {model.name} matches "{value}", see '
            f'"sonyfw list {model.name}"'
        )
    if len(found) > 1:
        names = ', '.join(c.name for c in found)
        raise Error(f'"{value}" matches more than one customization: {names}')

    return found[0].codes[0]


#
# Files
#


class FileResource:
    def __init__(self, element: ET.Element):
        self.key = text(element, 'file-key')
        self.name = path.basename(text(element, 'name'))
        self.size = int(text(element, 'plain-size') or 0)
        self.gzipped = text(element, 'gzipped') == 'true'
        self.url = link(element)


def fetch_file_resources(service: Service) -> List[FileResource]:
    root = fetch_xml(service.url)

    files = [
        FileResource(element)
        for element in root.iterfind('file-resources/file-resource')
    ]
    if any(not f.name or not f.url for f in files):
        raise Error('Unexpected file list')

    return files


def fetch_chunks(file: FileResource) -> List[Tuple[int, str]]:
    """Returns the (size, url) of the chunks of a file, in order."""

    root = fetch_xml(file.url)

    chunks = sorted(
        (
            int(chunk.get('number', '0')),
            int(text(chunk, 'size')),
            link(chunk),
        )
        for chunk in root.iterfind('file-chunk')
    )
    if not chunks or any(not url for _, _, url in chunks):
        raise Error(f'Unexpected chunk list for {file.name}')

    return [(size, url) for _, size, url in chunks]


def format_size(size: float) -> str:
    for unit in ('B', 'KiB', 'MiB'):
        if size < 1024:
            return f'{size:.0f} {unit}' if unit == 'B' else f'{size:.1f} {unit}'
        size /= 1024

    return f'{size:.2f} GiB'


class Progress:
    def __init__(self, name: str, total: int, done: int):
        self.name = name
        self.total = total
        self.done = done
        self.start_done = done
        self.start_time = time.monotonic()
        self.last_time = 0.0
        self.last_line = ''
        self.tty = sys.stdout.isatty()

    def update(self, size: int, force: bool = False):
        self.done += size

        now = time.monotonic()
        # A line every now and then when the output is being logged
        if not force and now - self.last_time < (0.5 if self.tty else 30):
            return
        self.last_time = now

        elapsed = max(now - self.start_time, 0.001)
        speed = (self.done - self.start_done) / elapsed
        percent = self.done * 100 / self.total if self.total else 100
        line = (
            f'{self.name}: {percent:5.1f}% of {format_size(self.total)} '
            f'({format_size(speed)}/s)'
        )

        if self.tty:
            print(f'\r{line}\033[K', end='', flush=True)
        elif line != self.last_line:
            print(line, flush=True)
        self.last_line = line

    def finish(self):
        self.update(0, force=True)
        if self.tty:
            print()


def hash_chunk_part(f: BinaryIO, chunk_offset: int, size: int):
    """Returns how much of a chunk is in f already and the MD5 of that part."""

    f.seek(0, os.SEEK_END)
    done = min(max(f.tell() - chunk_offset, 0), size)

    md5 = hashlib.md5()
    f.seek(chunk_offset)
    left = done
    while left:
        data = f.read(min(left, READ_BLOCK_SIZE))
        md5.update(data)
        left -= len(data)

    return done, md5


def fetch_chunk_rest(
    url: str,
    f: BinaryIO,
    chunk_offset: int,
    done: int,
    md5,
    progress: Progress,
) -> Tuple[int, str, str]:
    """Write what is missing of a chunk to its place in f.

    Returns how much of the chunk is in f now, its MD5 and the ETag the
    storage sent.
    """

    with open_url(url, done) as response:
        if done and response.status != 206:
            # No ranges, start the chunk over
            progress.update(-done)
            done = 0
            md5 = hashlib.md5()

        f.seek(chunk_offset + done)
        f.truncate()

        while True:
            data = response.read(READ_BLOCK_SIZE)
            if not data:
                break
            f.write(data)
            md5.update(data)
            done += len(data)
            progress.update(len(data))

        etag = response.headers.get('ETag', '').strip('"').lower()

    return done, md5.hexdigest(), etag


def download_chunk(
    url: str,
    size: int,
    f: BinaryIO,
    chunk_offset: int,
    progress: Progress,
):
    """Download a chunk to its place in f, picking up what is already there."""

    error: Optional[Exception] = None

    for attempt in range(RETRIES):
        if attempt:
            time.sleep(attempt)

        # What a previous attempt or run left behind is kept
        done, md5 = hash_chunk_part(f, chunk_offset, size)
        if done == size:
            # Nothing left to ask for, and no checksum to compare against
            return

        try:
            done, digest, etag = fetch_chunk_rest(
                url, f, chunk_offset, done, md5, progress
            )
        except urllib.error.HTTPError as e:
            if 400 <= e.code < 500 and e.code != 416:
                raise Error(
                    f'Server refused the download ({e.code}), the links '
                    'might have expired: run the command again'
                ) from None
            error = e
            continue
        except (urllib.error.URLError, http.client.HTTPException, OSError) as e:
            error = e
            continue

        if done != size:
            error = Error(f'got {done} of {size} bytes')
            continue

        # The storage reports the MD5 of the chunk as its ETag
        if MD5_RE.fullmatch(etag) and etag != digest:
            progress.update(-done)
            f.seek(chunk_offset)
            f.truncate()
            error = Error('checksum mismatch')
            continue

        return

    raise Error(f'Failed to download {url}: {error}')


def gunzip_file(file_path: str):
    temp_file_path = f'{file_path}.gunzip'
    with gzip.open(file_path, 'rb') as f, open(temp_file_path, 'wb') as o:
        shutil.copyfileobj(f, o, READ_BLOCK_SIZE)
    os.replace(temp_file_path, file_path)


def read_unpacked_names(output_dir: str) -> List[str]:
    try:
        unpacked_path = path.join(output_dir, UNPACKED_FILE_NAME)
        with open(unpacked_path, encoding='utf-8') as f:
            return f.read().splitlines()
    except OSError:
        return []


def download_file(file: FileResource, output_dir: str) -> Optional[str]:
    output_file_path = path.join(output_dir, file.name)

    if file.name in read_unpacked_names(output_dir):
        print(f'{file.name}: already downloaded and unpacked')
        return None

    if path.isfile(output_file_path):
        if path.getsize(output_file_path) == file.size:
            print(f'{file.name}: already downloaded')
            return output_file_path
        os.remove(output_file_path)

    chunks = fetch_chunks(file)
    total = sum(size for size, _ in chunks)

    part_file_path = f'{output_file_path}{PART_EXT}'
    # Keep what a previous run left behind
    fd = os.open(part_file_path, os.O_RDWR | os.O_CREAT, 0o644)

    with os.fdopen(fd, 'r+b') as f:
        # Two downloads writing to the same file would ruin it
        try:
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            raise Error(
                f'{file.name} is being downloaded by another sonyfw'
            ) from None

        f.seek(0, os.SEEK_END)
        existing = f.tell()
        if existing > total:
            f.truncate(0)
            existing = 0

        progress = Progress(file.name, total, existing)

        chunk_offset = 0
        for size, url in chunks:
            # Chunks are written back to back, the size of the partial file
            # tells which ones are complete
            if existing < chunk_offset + size:
                download_chunk(url, size, f, chunk_offset, progress)
                existing = chunk_offset + size
            chunk_offset += size

        progress.finish()

    if file.gzipped:
        gunzip_file(part_file_path)

    size = path.getsize(part_file_path)
    if size != file.size:
        raise Error(f'{file.name} is {size} bytes, expected {file.size} bytes')

    os.replace(part_file_path, output_file_path)
    return output_file_path


def verify_files(file_paths: List[str]):
    """Read the archives back and check the checksums stored in them."""

    for file_path in file_paths:
        if not is_zipfile(file_path):
            continue

        name = path.basename(file_path)
        print(f'Verifying {name}', flush=True)

        try:
            with ZipFile(file_path) as zip_file:
                bad_name = zip_file.testzip()
        except (BadZipFile, OSError) as e:
            raise Error(f'{name} is damaged: {e}') from None

        if bad_name is not None:
            os.remove(file_path)
            raise Error(
                f'{name} was damaged ({bad_name} fails its checksum) and has '
                'been deleted, run the command again to download it'
            )


def unpack_files(file_paths: List[str], output_dir: str):
    """Lay the firmware out the way flashing tools expect it."""

    for file_path in file_paths:
        if not is_zipfile(file_path):
            continue

        name = path.basename(file_path)
        print(f'Unpacking {name}', flush=True)
        with ZipFile(file_path) as zip_file:
            zip_file.extractall(output_dir)
        unpacked_path = path.join(output_dir, UNPACKED_FILE_NAME)
        with open(unpacked_path, 'a', encoding='utf-8') as f:
            f.write(f'{name}\n')
        os.remove(file_path)

    # The bootloader files are looked up in boot/, partition.zip stays as is
    boot_zip_path = path.join(output_dir, BOOT_ZIP_NAME)
    if path.isfile(boot_zip_path) and is_zipfile(boot_zip_path):
        with ZipFile(boot_zip_path) as zip_file:
            zip_file.extractall(path.join(output_dir, BOOT_DIR_NAME))
        os.remove(boot_zip_path)


#
# Commands
#


def print_table(rows: Iterable[Iterable[str]]):
    rows = [list(row) for row in rows]
    if not rows:
        return

    widths = [max(len(row[i]) for row in rows) for i in range(len(rows[0]))]
    for row in rows:
        print('  '.join(c.ljust(w) for c, w in zip(row, widths)).rstrip())


def cmd_models(args: argparse.Namespace):
    models = fetch_models()
    if args.pattern:
        models = match_models(models, args.pattern)

    known: Dict[str, int] = {}
    for c in load_customizations():
        known[c.model] = known.get(c.model, 0) + 1

    rows = [['MODEL', 'PRODUCT', 'PLATFORM', 'KNOWN CUSTOMIZATIONS']]
    for m in models:
        rows.append([m.name, m.product, m.platform, str(known.get(m.name, 0))])

    print_table(rows)


def customization_rows(
    model: Model,
    customizations: List[Customization],
    offline: bool,
) -> List[List[str]]:
    def check(c: Customization):
        try:
            problem, services = fetch_services(model, c.codes[0])
        except Error as e:
            return f'({e})', ''

        service = latest_service(services)
        if problem != PROBLEM_NONE or service is None:
            return '(not offered)', ''

        return service.version, service.android_version

    if offline:
        versions = [('', '')] * len(customizations)
    else:
        with ThreadPoolExecutor(QUERY_JOBS) as executor:
            versions = list(executor.map(check, customizations))

    rows = []
    for i, c in enumerate(customizations):
        version, android = versions[i]
        rows.append([str(i + 1), c.name, version, android, ' '.join(c.codes)])

    return rows


def print_customizations(model: Model, offline: bool) -> List[Customization]:
    customizations = model_customizations(model)

    if not customizations:
        print(
            f'No customization of {model.name} is known. Pass the Sony '
            'Product Code or the CDF id of the device instead of a '
            'customization name, or look for codes with the "scan" command.'
        )
        return customizations

    rows = [['#', 'CUSTOMIZATION', 'LATEST', 'ANDROID', 'CODES']]
    rows += customization_rows(model, customizations, offline)
    print_table(rows)

    return customizations


def cmd_list(args: argparse.Namespace):
    model = find_model(fetch_models(), args.model)
    print(f'{model.name} ({model.product}, {model.platform})\n')
    if print_customizations(model, args.offline):
        print(f'\nDownload one with: sonyfw get {model.name} CUSTOMIZATION')


def cmd_info(args: argparse.Namespace):
    model = find_model(fetch_models(), args.model)
    code = resolve_code(model, args.customization)
    services = fetch_model_services(model, code)

    rows = [['VERSION', 'ANDROID', 'TYPE', 'STATE', 'CUSTOMIZATION']]
    for s in services:
        rows.append(
            [
                s.version,
                s.android_version,
                s.logic_type,
                s.release_state,
                s.customer,
            ]
        )
    print_table(rows)

    service = latest_service(services, args.logic_type, args.version)
    if service is None:
        raise Error('No such firmware among the ones above')

    print(f'\nFiles of {service.version}:')
    rows = [['KEY', 'SIZE', 'NAME']]
    for file in fetch_file_resources(service):
        rows.append([file.key, format_size(file.size), file.name])
    print_table(rows)

    codes = sorted({code for s in services for code in s.codes})
    print(f'\nCodes of this customization: {" ".join(codes)}')


def default_output_dir(model: Model, service: Service) -> str:
    name = service.customer or service.name
    # Newer customizations are already named after their model
    if not name.startswith(model.name):
        name = f'{model.name}_{name}'

    return re.sub(r'[^\w.-]+', '_', f'{name}_{service.version}')


def download_service(
    model: Model,
    service: Service,
    output_dir: Optional[str],
    only: Optional[List[str]],
    verify: bool,
    unpack: bool,
) -> str:
    files = fetch_file_resources(service)
    if only:
        keys = {key.upper() for key in only}
        files = [f for f in files if f.key.upper() in keys]
    if not files:
        raise Error('No files to download')

    if output_dir is None:
        output_dir = default_output_dir(model, service)
    os.makedirs(output_dir, exist_ok=True)

    print(
        f'{service.name} {service.version} (Android '
        f'{service.android_version}), {len(files)} files, '
        f'{format_size(sum(f.size for f in files))}'
    )

    downloaded = [download_file(file, output_dir) for file in files]
    file_paths = [file_path for file_path in downloaded if file_path]

    if verify:
        verify_files(file_paths)
    if unpack:
        unpack_files(file_paths, output_dir)

    print(f'\nFirmware is at {output_dir}')
    return output_dir


def cmd_get(args: argparse.Namespace):
    model = find_model(fetch_models(), args.model)
    code = resolve_code(model, args.customization)
    services = fetch_model_services(model, code)

    service = latest_service(services, args.logic_type, args.version)
    if service is None:
        raise Error('No such firmware, see the "info" command')

    download_service(
        model,
        service,
        args.output_dir,
        args.only,
        not args.no_verify,
        args.unpack,
    )


def parse_scan_code(value: str) -> Tuple[int, bool]:
    if PRODUCT_CODE_RE.fullmatch(value):
        return int(value), False
    if CDF_ID_RE.fullmatch(value):
        return int(value.replace('-', '')), True

    raise Error(f'{value} is neither a Sony Product Code nor a CDF id')


def format_scan_code(number: int, is_cdf: bool) -> str:
    if is_cdf:
        return f'{number // 10000:04}-{number % 10000:04}'

    return f'{number:08}'


def scan_codes(first_code: str, last_code: str, step: int) -> List[str]:
    first, is_cdf = parse_scan_code(first_code)
    last, last_is_cdf = parse_scan_code(last_code)
    if is_cdf != last_is_cdf:
        raise Error('The first and the last code are not of the same kind')
    if last < first:
        raise Error('The last code is before the first one')
    if step < 1:
        raise Error('The step has to be at least 1')

    codes = [
        format_scan_code(number, is_cdf)
        for number in range(first, last + 1, step)
    ]
    if len(codes) > SCAN_MAX_CODES:
        raise Error(f'Refusing to check more than {SCAN_MAX_CODES} codes')

    return codes


def cmd_scan(args: argparse.Namespace):
    codes = scan_codes(args.first, args.last or args.first, args.step)

    model = find_model(fetch_models(), args.model)
    print(f'Checking {len(codes)} codes against {model.name}')

    def check(code: str):
        return code, fetch_services(model, code)

    # A customization is found once for each of its codes
    found: Dict[str, Customization] = {}
    other_variants: List[str] = []

    with ThreadPoolExecutor(QUERY_JOBS) as executor:
        for code, (problem, services) in executor.map(check, codes):
            if problem.endswith(PROBLEM_OTHER_HW_VARIANT_SUFFIX):
                other_variants.append(code)
                continue
            if problem != PROBLEM_NONE or not services:
                continue

            service = services[-1]
            if service.customer not in found:
                print(f'{code}  {service.customer}  (latest {service.version})')
                found[service.customer] = Customization(
                    model.name, service.customer, []
                )

            customization = found[service.customer]
            customization.codes = sorted(
                set(customization.codes) | set(service.codes) | {code}
            )

    if not found:
        print(f'No code in this range belongs to {model.name}')
    else:
        save_customizations(list(found.values()))
        print(f'\nSaved to {user_devices_path()}')

    if other_variants:
        print(
            f'\nCodes of other models of {model.product}: '
            f'{" ".join(other_variants)}'
        )


def ask(prompt: str) -> str:
    try:
        return input(prompt).strip()
    except EOFError:
        raise Error('No answer') from None


def ask_choice(count: int) -> int:
    while True:
        answer = ask(f'Number [1-{count}]: ')
        if answer.isdigit() and 1 <= int(answer) <= count:
            return int(answer) - 1


def cmd_interactive(_args: argparse.Namespace):
    models = fetch_models()

    while True:
        pattern = ask('Model or product (e.g. XQ-ES72, pdx246): ')
        found = match_models(models, pattern) if pattern else []
        if found:
            break
        print('No such model')

    if len(found) == 1:
        model = found[0]
    else:
        rows = [['#', 'MODEL', 'PRODUCT', 'PLATFORM']]
        for i, m in enumerate(found):
            rows.append([str(i + 1), m.name, m.product, m.platform])
        print_table(rows)
        model = found[ask_choice(len(found))]

    print(f'\n{model.name} ({model.product}, {model.platform})\n')
    customizations = print_customizations(model, False)

    if customizations:
        code = customizations[ask_choice(len(customizations))].codes[0]
    else:
        code = ask('Sony Product Code or CDF id: ')
        code_param(code)

    services = fetch_model_services(model, code)
    service = latest_service(services)
    if service is None:
        raise Error('No firmware is offered')

    output_dir = default_output_dir(model, service)
    answer = ask(f'\nDownload {service.version} to ./{output_dir}? [Y/n] ')
    if answer.lower() not in ('', 'y', 'yes'):
        return

    download_service(model, service, output_dir, None, True, False)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog='sonyfw',
        description='Download stock firmware for Sony Xperia devices. '
        'Run without a command for a guided download.',
        epilog=EXAMPLES,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument(
        '--version', action='version', version=f'sonyfw {VERSION}'
    )
    parser.set_defaults(fn=cmd_interactive)
    subparsers = parser.add_subparsers(dest='command')

    models_parser = subparsers.add_parser(
        'models',
        help='list the models known to the update service',
    )
    models_parser.add_argument(
        'pattern',
        nargs='?',
        help='only models, products or platforms containing this',
    )
    models_parser.set_defaults(fn=cmd_models)

    list_parser = subparsers.add_parser(
        'list',
        help='list the customizations (regions, carriers) of a model',
    )
    list_parser.add_argument('model', help='model, e.g. XQ-ES72')
    list_parser.add_argument(
        '--offline',
        action='store_true',
        help='do not ask the update service for the latest versions',
    )
    list_parser.set_defaults(fn=cmd_list)

    def add_firmware_args(subparser: argparse.ArgumentParser):
        subparser.add_argument('model', help='model, e.g. XQ-ES72')
        subparser.add_argument(
            'customization',
            help='name of a customization or a part of it (see "list"), a '
            'Sony Product Code (8 digits) or a CDF id (1234-5678)',
        )
        subparser.add_argument(
            '-v',
            '--version',
            help='firmware version, defaults to the latest one',
        )
        subparser.add_argument(
            '--logic-type',
            default=DEFAULT_LOGIC_TYPE,
            help=f'service type (default: {DEFAULT_LOGIC_TYPE})',
        )

    info_parser = subparsers.add_parser(
        'info',
        help='show the versions and the files offered to a device',
    )
    add_firmware_args(info_parser)
    info_parser.set_defaults(fn=cmd_info)

    get_parser = subparsers.add_parser('get', help='download a firmware')
    add_firmware_args(get_parser)
    get_parser.add_argument(
        '--only',
        action='append',
        metavar='KEY',
        help='only download this kind of file, e.g. APP_SW (see "info"), '
        'can be repeated',
    )
    get_parser.add_argument(
        '-o',
        '--output-dir',
        help='output directory, defaults to <model>_<customization>_<version>',
    )
    get_parser.add_argument(
        '--unpack',
        action='store_true',
        help='unpack the downloaded archives into a firmware folder that '
        'flashing tools can use, instead of keeping them',
    )
    get_parser.add_argument(
        '--no-verify',
        action='store_true',
        help='do not read the downloaded archives back to check them',
    )
    get_parser.set_defaults(fn=cmd_get)

    scan_parser = subparsers.add_parser(
        'scan',
        help='look for codes of a model which are not in the built-in list',
    )
    scan_parser.add_argument('model', help='model, e.g. XQ-ES72')
    scan_parser.add_argument(
        'first',
        help='first Sony Product Code or CDF id to check',
    )
    scan_parser.add_argument('last', nargs='?', help='last one to check')
    scan_parser.add_argument(
        '--step',
        type=int,
        default=1,
        help='only check every Nth code',
    )
    scan_parser.set_defaults(fn=cmd_scan)

    return parser


def main(argv: Optional[List[str]] = None):
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.fn is cmd_interactive and not sys.stdin.isatty():
        parser.print_help()
        return 2

    try:
        args.fn(args)
    except BrokenPipeError:
        # The reader of a pipe went away, e.g. "sonyfw models | head"
        os.dup2(os.open(os.devnull, os.O_WRONLY), sys.stdout.fileno())
        return 1
    except (Error, OSError) as e:
        print(f'Error: {e}', file=sys.stderr)
        return 1
    except KeyboardInterrupt:
        print('\nInterrupted, run the same command again to resume')
        return 130

    return 0


# Customizations found on the update service: model|customization|codes.
# A code is the Sony Product Code (8 digits) or the CDF id (1234-5678) of a
# device sold with that customization, any code of a customization gets the
# same firmware. More can be found with the "scan" command.
DEVICES = """
H8216|Customized_CH|1313-2246
H8216|Customized_CL|1313-8456
H8266|Customized_MM|1314-0158
H8266|Customized_TH|1313-4799
H8266|Customized_US|1313-4500
H8296|Customized_CN|1313-4040
H8416|Vodafone_LC_Net_Locked|1316-5987
H8314|Commercial_and_Journalists|1311-9895
H8314|StoreFront|1315-1037
H8116|Customized_IBE|1313-3189
H8166|Customized_UA|1313-4638
SOV41|KDDI_JP|1319-8624
E5303|Customized_IT|1295-1453
E5303|Customized_RU|1296-6012
E5303|Customized_TR|1295-8468
E5306|Claro_PR|1298-7080
E5353|Customized_AU|1295-0280
H3213|Service_Exchange_Unit|1314-3493
H3223|Nextel_PE|1312-7002
H4213|Customized_MEA|1312-1390
I3312|3_IE|1318-4640
I3312|Customized_ZA|1318-1098
I4312|T-Mobile_SK|1318-6710
J9110|Telekom_LC|1319-2606
J3273|MVNO_JP|1322-0727
SOV42|KDDI_UQ_JP|1320-4144
SO-02L|NTT_DoCoMo_JP|1318-0959
E6533|GNT_Telecom_DZ|1296-7093
E6533|PT._Surya_Citra_Multimedia|1295-3224
SGP712|Generic_GLOBAL|1294-0896
SGP771|Customized_FR|1295-4742
SGP771|StoreFront|1297-1716
I3113|Vodafone_LC_Net_Locked|1317-8890
I4113|T-Mobile_NL|1318-3007
E5506|Service_Exchange_Unit|1296-7530
E5533|Customized_MEA|1296-8542
E5553|Singtel_SG|1296-9002
I4293|Commercial_and_Journalists|1319-2690
A001SO|SoftBank_JP|1321-6541
SOV43|KDDI_JP|1321-6564
XQ-AT51|Service_Exchange_Unit|1320-8464
XQ-AQ62|Customized_US|1322-1486
A002SO|A002SO_SoftBank_JP|43040119,43040120,43040121,43040122,43040125
SO-52A|SO-52A_NTT_DoCoMo_JP|43040101,43040102,43040103,43040104,43040105,43040106,43040107,43040108,43040109,43040110
SOG02|SOG02_KDDI_JP|43040111,43040112,43040113,43040114,43040115,43040116,43040117,43040118
XQ-AS42|XQ-AS42_Customized_JP|43040127,43040128,43040129,43040130
XQ-AS52|XQ-AS52_ALTICE_FR_PT|43040152,43040154
XQ-AS52|XQ-AS52_Customized_EEA|43040137,43040138,43040139,43040214,43040215,43040216,43040446,43040590
XQ-AS52|XQ-AS52_Customized_RU|43040195,43040196
XQ-AS52|XQ-AS52_Customized_UK|43040134,43040136
XQ-AS52|XQ-AS52_EE_UK|43040146
XQ-AS52|XQ-AS52_O2_UK|43040143,43040144
XQ-AS52|XQ-AS52_Orange_MCV|43040140
XQ-AS52|XQ-AS52_VF_LC_Net_Locked|43040161,43040162
XQ-AS52|XQ-AS52_Vodafone|43040155,43040156
XQ-AS62|XQ-AS62_Customized_US|43040175,43040177
XQ-AS72|XQ-AS72_Customized_CN|43040179,43040180,43040181,43040182
XQ-AS72|XQ-AS72_Customized_HK|43040183,43040185,43040186
XQ-AS72|XQ-AS72_Customized_SEA|43040191,43040192,43040193,43040194
XQ-AS72|XQ-AS72_Customized_TW|43040187,43040188,43040189,43040190
SO-41B|SO-41B_NTT_DoCoMo_JP|43040375,43040376,43040377,43040378,43040379,43040380
A102SO|A102SO_YMOBILE_JP|43040314,43040315,43040316,43040317,43040320
SO-52B|SO-52B_NTT_DoCoMo_JP|43040298,43040299,43040300,43040301,43040302,43040303,43040304,43040305,43040441,43040442
SOG04|SOG04_KDDI-UQ|43040306,43040307,43040308,43040309,43040310,43040311,43040312,43040313,43040514,43040515,43040516,43040517,43040518,43040519,43040520,43040521
XQ-BT44|XQ-BT44_MVNO_JP|43040326,43040327,43040328,43040329
XQ-BT44|XQ-BT44_RAKUTEN_JP|43040322,43040323,43040324,43040325
XQ-BT52|XQ-BT52_ALTICE_FR_PT|43040350,43040351
XQ-BT52|XQ-BT52_CUSTOMIZED_EEA|43040213,43040334,43040335,43040336,43040338,43040339,43040340,43040591,43040592,43040593,43040594
XQ-BT52|XQ-BT52_CUSTOMIZED_HK|43040363,43040364,43040365,43040366
XQ-BT52|XQ-BT52_CUSTOMIZED_SEA|43040371,43040373
XQ-BT52|XQ-BT52_CUSTOMIZED_TW|43040367,43040368,43040369,43040370
XQ-BT52|XQ-BT52_CUSTOMIZED_UK|43040330,43040331,43040332
XQ-BT52|XQ-BT52_EEUK|43040347
XQ-BT52|XQ-BT52_O2_UK|43040344
XQ-BT52|XQ-BT52_ORANGE_MCV|43040341
XQ-BT52|XQ-BT52_VF_IE_UK|43040356
XQ-BT52|XQ-BT52_VODAFONE|43040353
A103SO|A103SO_SoftBank_JP|43040557,43040559,43040560,43040561,43040563,43040564
SO-53B|SO-53B_NTT_DoCoMo_JP|43040541,43040542,43040543,43040544,43040545,43040546,43040547,43040548
SOG05|SOG05_KDDI_JP|43040549,43040550,43040551,43040552,43040553,43040554,43040555,43040556
XQ-BQ42|XQ-BQ42_Customized_JP|43040565,43040566,43040567
XQ-BQ52|XQ-BQ52_ALTICE_FR_PT|43040399,43040400
XQ-BQ52|XQ-BQ52_Customized_EEA|43040384,43040385,43040386,43040387,43040388,43040570
XQ-BQ52|XQ-BQ52_Customized_UK|43040381,43040382,43040569
XQ-BQ52|XQ-BQ52_EE_UK|43040396
XQ-BQ52|XQ-BQ52_O2_UK|43040393
XQ-BQ52|XQ-BQ52_Orange_MCV|43040390
XQ-BQ52|XQ-BQ52_VF_UK|43040405
XQ-BQ52|XQ-BQ52_Vodafone|43040402
XQ-BQ62|XQ-BQ62_Customized_US|43040414,43040415
XQ-BQ72|XQ-BQ72_Customized_CN|43040417,43040418,43040419
XQ-BQ72|XQ-BQ72_Customized_HK|43040420,43040421,43040422
XQ-BQ72|XQ-BQ72_Customized_RU|43040411,43040412
XQ-BQ72|XQ-BQ72_Customized_SEA|43040427
XQ-BQ72|XQ-BQ72_Customized_TW|43040423,43040424,43040425
A101SO|A101SO_SoftBank_JP|43040229,43040231,43040232
SO-51B|SO-51B_NTT_DoCoMo_JP|43040217,43040218,43040219,43040220,43040221,43040222
SOG03|SOG03_KDDI_JP|43040223,43040225,43040226
XQ-BC42|XQ-BC42_Customized_JP|43040238,43040239,43040240,43040571
XQ-BC52|XQ-BC52_Customized_EEA|43040244,43040245,43040247,43040248,43040249
XQ-BC52|XQ-BC52_Customized_UK|43040241,43040243
XQ-BC52|XQ-BC52_EE_UK|43040256
XQ-BC52|XQ-BC52_O2_UK|43040253
XQ-BC52|XQ-BC52_Orange_MCV|43040250
XQ-BC62|XQ-BC62_Customized_US|43040274,43040276
XQ-BC72|XQ-BC72_Customized_CN|43040277,43040278,43040279,43040280,43040282,43040572
XQ-BC72|XQ-BC72_Customized_HK|43040283,43040284,43040285,43040286,43040287,43040288,43040573
XQ-BC72|XQ-BC72_Customized_RU|43040271
XQ-BC72|XQ-BC72_Customized_SEA|43040443,43040445
XQ-BC72|XQ-BC72_Customized_TW|43040289,43040290,43040291,43040292,43040294,43040574
XQ-BE42|XQ-BE42_Customized_JP|43040526
XQ-BE52|XQ-BE52_Customized_EEA|43040528,43040529
XQ-BE52|XQ-BE52_Customized_UK|43040527
XQ-BE52|XQ-BE52_O2_UK|43040531
XQ-BE62|XQ-BE62_Customized_US|43040536
XQ-BE72|XQ-BE72_Customized_CN|43040537
XQ-BE72|XQ-BE72_Customized_HK|43040538
XQ-BE72|XQ-BE72_Customized_RU|43040535
XQ-BE72|XQ-BE72_Customized_SEA|43040540
XQ-BE72|XQ-BE72_Customized_TW|43040539
A201SO|A201SO_SoftBank_JP|43040611,43040614,43040976
SO-51C|SO-51C_NTT_DoCoMo_JP|43040596,43040597,43040598,43040599,43040600,43040601
SOG06|SOG06_KDDI_JP|43040602,43040603,43040605,43040606
XQ-CT44|XQ-CT44_Customized_JP|43040620,43040621,43040622,43040623
XQ-CT54|XQ-CT54_ALTICE_FR_PT|43040644
XQ-CT54|XQ-CT54_Customized_EU_UK|43040629,43040630,43040631
XQ-CT54|XQ-CT54_EE_UK|43040641
XQ-CT54|XQ-CT54_O2_UK|43040638
XQ-CT62|XQ-CT62_Customized_US|43040660,43040662
XQ-CT72|XQ-CT72_Customized_CN|43040575,43040663,43040664,43040665,43040666,43040667
XQ-CT72|XQ-CT72_Customized_HK|43040671,43040672,43040673,43040674,43040675,43040676,43040677
XQ-CT72|XQ-CT72_Customized_SEA|43040689,43040691
XQ-CT72|XQ-CT72_Customized_TW|43040680,43040681,43040682,43040683,43040685,43040686
A204SO|A204SO_SoftBank_JP|43040906,43040907,43040910,43040911
SO-54C|SO-54C_NTT_DoCoMo_JP|43040890,43040891,43040893,43040894,43040895,43040897,43041005,43041006
SOG09|SOG09_KDDI_JP|43040898,43040899,43040901,43040902,43040903,43040905
XQ-CQ44|XQ-CQ44_Customized_JP|43040918,43040919,43040921
XQ-CQ44|XQ-CQ44_Rakuten_JP|43040914,43040915
XQ-CQ54|XQ-CQ54_ALTICE_FR_PT|43040937,43040940
XQ-CQ54|XQ-CQ54_Customized_EU_UK|43040595,43040922,43040924
XQ-CQ54|XQ-CQ54_O2_UK|43040929
XQ-CQ54|XQ-CQ54_Orange_MCV|43040925
XQ-CQ62|XQ-CQ62_Customized_US|43040954,43040957
XQ-CQ72|XQ-CQ72_Customized_CN|43040958,43040959,43040961
XQ-CQ72|XQ-CQ72_Customized_HK|43040962,43040963,43040965
XQ-CQ72|XQ-CQ72_Customized_SEA|43040970
XQ-CQ72|XQ-CQ72_Customized_TW|43040966,43040967,43040969
A202SO|A202SO_SoftBank_JP|43040717,43040718,43040720,43040721,43040722,43040724
SO-52C|SO-52C_NTT_DoCoMo_JP|43040695,43040696,43040697,43040698,43040700,43040701,43040702,43040703
SOG07|SOG07_KDDI_JP|43040705,43040706,43040707,43040708,43040709,43040710,43040711,43040712
XQ-CC44|XQ-CC44_MVNO_JP|43040733,43040734,43041229,43041230
XQ-CC44|XQ-CC44_Rakuten_JP|43040729,43040730,43040731,43040732
XQ-CC54|XQ-CC54_ALTICE_FR_PT|43040761,43040764
XQ-CC54|XQ-CC54_Customized_EU_UK|43040741,43040742,43040743,43040744
XQ-CC54|XQ-CC54_EE_UK|43040757
XQ-CC54|XQ-CC54_O2_UK|43040753
XQ-CC54|XQ-CC54_Orange_MCV|43040749
XQ-CC54|XQ-CC54_Vodafone_MCV|43040765
XQ-CC72|XQ-CC72_Customized_HK|43040777,43040778,43040779,43040780
XQ-CC72|XQ-CC72_Customized_SEA|43040785,43040788
XQ-CC72|XQ-CC72_Customized_TW|43040781,43040782,43040783,43040784
A203SO|A203SO_Y-Mobile_JP|43040813,43040815,43040816,43040817,43040819,43040820
SO-53C|SO-53C_NTT_DoCoMo_JP|43040789,43040790,43040791,43040793,43040794,43040795
SOG08|SOG08_KDDI_JP|43040798,43040800,43040802,43040804
A301SO|A301SO_SoftBank_JP|43041028,43041029,43041299,43041300,43041301
SO-51D|SO-51D_NTT_DoCoMo_JP|43041013,43041014,43041017,43041018
SOG10|SOG10_KDDI_JP|43041022,43041023,43041025,43041026
XQ-DQ44|XQ-DQ44_Customized_JP|43041034,43041035,43041036
XQ-DQ54|XQ-DQ54_Customized_EU_UK|43041038,43041039,43041040
XQ-DQ54|XQ-DQ54_EE_UK|43041050,43041051,43041052
XQ-DQ54|XQ-DQ54_O2_UK|43041047,43041048,43041049
XQ-DQ62|XQ-DQ62_Customized_US|43041076,43041077,43041078
XQ-DQ72|XQ-DQ72_Customized_CN|43041011,43041079,43041080,43041081,43041082,43041083
XQ-DQ72|XQ-DQ72_Customized_HK|43041085,43041086,43041087,43041088,43041089,43041090
XQ-DQ72|XQ-DQ72_Customized_SEA|43041099,43041101
XQ-DQ72|XQ-DQ72_Customized_TW|43041092,43041094,43041095,43041097
A302SO|A302SO_SoftBank_JP|43041118,43041119,43041120,43041121,43041124
SO-52D|SO-52D_NTT_DoCoMo_JP|43041102,43041103,43041104,43041105,43041106,43041107,43041108,43041109
SO-52D|SO-52D_NTT_DoCoMo_JP_MLK|43041320
SOG11|SOG11_KDDI_JP|43041110,43041111,43041112,43041114,43041115,43041116
XQ-DC44|XQ-DC44_Customized_JP|43041290,43041291,43041292,43041293
XQ-DC44|XQ-DC44_MVNO_JP|43041130,43041131
XQ-DC44|XQ-DC44_Rakuten_JP|43041126,43041127,43041128,43041129
XQ-DC54|XQ-DC54_Customized_EU_UK|43041134,43041135,43041136,43041137
XQ-DC54|XQ-DC54_EE_UK|43041150,43041151,43041152,43041153
XQ-DC54|XQ-DC54_O2_UK|43041146,43041147,43041148,43041149
XQ-DC54|XQ-DC54_Orange_MCV|43041142,43041143,43041144,43041145
XQ-DC72|XQ-DC72_Customized_HK|43041171,43041172,43041173,43041174
XQ-DC72|XQ-DC72_Customized_SEA|43041179,43041181
XQ-DC72|XQ-DC72_Customized_TW|43041175,43041176,43041177,43041178
SO-53D|SO-53D_NTT_DoCoMo_JP|43041231,43041232,43041233,43041235,43041236,43041237
SOG12|SOG12_KDDI_JP|43041239,43041240,43041241,43041242,43041243,43041244
XQ-DE44|XQ-DE44_Customized_JP|43041254,43041255,43041256
XQ-DE44|XQ-DE44_Rakuten_JP|43041251,43041252
XQ-DE54|XQ-DE54_Customized_EU_UK|43041183,43041257,43041258
XQ-DE54|XQ-DE54_O2_UK|43041262,43041263,43041264
XQ-DE54|XQ-DE54_Orange_MCV|43041259
XQ-DE72|XQ-DE72_Customized_CN|43041278,43041279,43041280
XQ-DE72|XQ-DE72_Customized_HK|43041281,43041282,43041283
XQ-DE72|XQ-DE72_Customized_SEA|43041287
XQ-DE72|XQ-DE72_Customized_TW|43041284,43041285,43041286
A401SO|A401SO_SoftBank_JP|43041332,43041334,43041467
SO-51E|SO-51E_NTT_DoCoMo_JP|43041322,43041323,43041325,43041326
SOG13|SOG13_KDDI_JP|43041328,43041329,43041330
XQ-EC44|XQ-EC44_Customized_JP|43041336,43041337,43041338,43041339,43041509,43041510,43041511,43041512,43041513,43041514
XQ-EC54|XQ-EC54_Customized_EU_UK|43041340,43041341,43041342,43041515
XQ-EC54|XQ-EC54_EE_UK|43041349,43041350,43041351
XQ-EC54|XQ-EC54_O2_UK|43041346,43041347,43041348
XQ-EC72|XQ-EC72_Customized_HK|43041372,43041373,43041374,43041375,43041376,43041377,43041378,43041379
XQ-EC72|XQ-EC72_Customized_SEA|43041388,43041389,43041390
XQ-EC72|XQ-EC72_Customized_TW|43041380,43041381,43041382,43041383,43041384,43041385,43041386,43041387
A402SO|A402SO_SoftBank_JP|43041408,43041409,43041410,43041414
SO-52E|SO-52E_NTT_DoCoMo_JP|43041392,43041393,43041394,43041396,43041397,43041398
SOG14|SOG14_KDDI_JP|43041400,43041401,43041402,43041406
XQ-ES44|XQ-ES44_Customized_JP|43041424,43041425,43041426
XQ-ES44|XQ-ES44_Rakuten_Open_Device|43041416,43041417,43041418
XQ-ES54|XQ-ES54_Customized_EU_UK|43041321,43041428,43041429
XQ-ES54|XQ-ES54_EE_UK|43041439,43041440,43041441
XQ-ES54|XQ-ES54_O2_UK|43041435,43041436,43041437
XQ-ES72|XQ-ES72_Customized_HK|43041455,43041456,43041457
XQ-ES72|XQ-ES72_Customized_SEA|43041463,43041465
XQ-ES72|XQ-ES72_Customized_TW|43041459,43041460,43041461
A501SO|A501SO_SoftBank_JP|43041531,43041532,43041534
SO-51F|SO-51F_NTT_DoCoMo_JP|43041519,43041520,43041521,43041522
SOG15|SOG15_KDDI_JP|43041525,43041526,43041527
XQ-FS44|XQ-FS44_Customized_JP|43041537,43041538,43041539,43041540,43041541,43041542,43041543,43041544,43041545
XQ-FS54|XQ-FS54_Customized_EU_UK|43041546,43041547,43041548
XQ-FS72|XQ-FS72_Customized_HK|43041550,43041551,43041552,43041553,43041554,43041555
XQ-FS72|XQ-FS72_Customized_SEA|43041562,43041563,43041564
XQ-FS72|XQ-FS72_Customized_TW|43041556,43041557,43041558,43041559,43041560,43041561
XQ-FS72|XQ-FS72_Customized_VN|43041580,43041581,43041582
A502SO|A502SO_SoftBank_JP|43041592,43041593,43041596
SO-52F|SO-52F_NTT_DoCoMo_JP|43041583,43041584,43041585,43041586,43041587,43041588
SOG16|SOG16_KDDI_JP|43041589,43041590,43041591,43041631
XQ-FE44|XQ-FE44_Customized_JP|43041598,43041599,43041600
XQ-FE54|XQ-FE54_Customized_EU_UK|43041518,43041601,43041602
XQ-FE72|XQ-FE72_Customized_HK|43041603,43041604,43041605
XQ-FE72|XQ-FE72_Customized_SEA|43041609,43041610,43041611
XQ-FE72|XQ-FE72_Customized_TW|43041606,43041607,43041608
A601SO|A601SO_SoftBank_JP|43041645,43041646,43041647,43041648
SO-51G|SO-51G_NTT_DoCoMo_JP|43041633,43041634,43041635,43041636
SOG17|SOG17_KDDI_JP|43041639,43041640,43041641
XQ-GE44|XQ-GE44_Customized_JP|43041651,43041652,43041653,43041654,43041655,43041656,43041657,43041658,43041659,43041660,43041661,43041662,43041663,43041664,43041665,43041666
XQ-GE54|XQ-GE54_Customized_EU_UK|43041667,43041668,43041669,43041670,43041718
XQ-GE74|XQ-GE74_Customized_HK|43041672,43041673,43041674,43041675,43041676,43041677,43041678,43041679,43041683
XQ-GE74|XQ-GE74_Customized_SEA|43041696,43041697,43041698,43041699,43041719
XQ-GE74|XQ-GE74_Customized_TW|43041684,43041685,43041686,43041687,43041688,43041689,43041690,43041691,43041695
A602SO|A602SO_SoftBank_JP|43041726,43041727,43041728,43041760,43041761
SO-52G|SO-52G_NTT_DoCoMo_JP|43041720,43041721,43041722,43041758
SOG18|SOG18_KDDI_JP|43041723,43041724,43041725,43041759
XQ-GH44|XQ-GH44_Customized_JP|43041729,43041730,43041731
XQ-GH54|XQ-GH54_Customized_EU_UK|43041632,43041732,43041733
XQ-GH74|XQ-GH74_Customized_HK|43041734,43041735,43041736
XQ-GH74|XQ-GH74_Customized_SEA|43041740,43041741,43041742
XQ-GH74|XQ-GH74_Customized_TW|43041737,43041738,43041739
H3113|Proximus_(Vfe)_BE|1312-3759
H3113|Swisscom_CH|1312-1459
H3123|Claro_PE|1312-5829
H4133|Commercial_and_Journalists|1314-0020
H3321|Entel_PCS_CL|1312-5070
H3321|Movistar_AR|1313-3212
H4311|Customized_UA|1313-4661
H4311|Service_Exchange_Unit|1313-5742
H4331|Customized_PH|1312-6542
E2303|Orange_PL|1294-7221
E2303|Service_Exchange_Unit|1293-4939
E2303|T-Mobile_CZ|1295-2672
E2303|T-Mobile_SK|1295-2833
E2303|Telekom_RO|1293-9378
E2303|Telekom_Srbija_RS|1293-7722
E2303|Vodafone_IT|1294-6071
E2306|TELCEL_GSM_MX|1294-5151
E2333|StoreFront|1297-2613
H4413|Customized_NOBA|1316-2877
"""


if __name__ == '__main__':
    sys.exit(main())

