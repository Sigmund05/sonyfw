#!/usr/bin/env python3
#
# SPDX-License-Identifier: Apache-2.0
#

"""Tests for sonyfw. They talk to a made up update service, not to Sony's.

Run with: python3 -m unittest -v test_sonyfw
"""

from __future__ import annotations

import contextlib
import fcntl
import gzip
import hashlib
import io
import os
import tempfile
import unittest
import urllib.error
import urllib.parse
import zipfile
from os import path
from unittest import mock
from xml.sax.saxutils import escape

import sonyfw

STORAGE_URL = 'https://storage.example/'
SERVICE_URL = 'https://service.example/'

MODELS = [
    # product, platform, model, hw variant
    ('PDX-999', 'TESTLAKE', 'XQ-TT54', 'PDX-999A4'),
    ('PDX-999', 'TESTLAKE', 'XQ-TT72', 'PDX-999C2'),
    ('Oldie', 'TESTHILL', 'T1234', 'T1234'),
]

DEVICES = """
# model|customization|codes
XQ-TT54|XQ-TT54_Customized_EU|43049001,43049002
XQ-TT54|XQ-TT54_Customized_EU_UK|43049003
XQ-TT54|XQ-TT54_Customized_TW|43049004
T1234|Customized_XX|1399-0001
"""


def make_zip(files) -> bytes:
    data = io.BytesIO()
    # Stored, to have files of a known size which span several chunks
    with zipfile.ZipFile(data, 'w', zipfile.ZIP_STORED) as zip_file:
        for name, content in files.items():
            zip_file.writestr(name, content)
    return data.getvalue()


def pattern(size: int, seed: int) -> bytes:
    return bytes((i * 31 + seed) % 251 for i in range(size))


class FakeResponse:
    def __init__(self, data: bytes, status: int = 200, etag: str = ''):
        self.data = io.BytesIO(data)
        self.status = status
        self.headers = {'ETag': f'"{etag}"'} if etag else {}

    def read(self, size: int = -1) -> bytes:
        return self.data.read(size)

    def __enter__(self):
        return self

    def __exit__(self, *args):
        return False


class FakeService:
    """Stands in for the update service and its file storage."""

    def __init__(self):
        self.pages = {}
        self.matches = {}
        self.chunks = {}
        self.requests = []
        # url -> faults to apply to the next requests for it, in order
        self.faults = {}
        self.ranges = True
        self.model_ids = {}

        self.pages[sonyfw.PRODUCT_LIST_URL] = self.product_list()

    def product_list(self) -> bytes:
        products, hw_variants, models = {}, [], []
        for product, platform, model, hw_variant in MODELS:
            products[product] = (
                f'<product><id>p-{product}</id><name>{product}</name>'
                f'<updatePlatformKey>{platform}</updatePlatformKey></product>'
            )
            hw_variants.append(
                f'<hwvariant><Id>h-{model}</Id><name>{hw_variant}</name>'
                f'<productId>p-{product}</productId></hwvariant>'
            )
            models.append(
                f'<model><name>{model}</name><Id>m-{model}</Id>'
                f'<hwVariantId>h-{model}</hwVariantId></model>'
            )
            self.model_ids[f'm-{model}'] = model

        return (
            (
                '<list><products>{}</products><hwvariants>{}</hwvariants>'
                '<models>{}</models></list>'
            )
            .format(
                ''.join(products.values()),
                ''.join(hw_variants),
                ''.join(models),
            )
            .encode()
        )

    def add_firmware(
        self,
        model: str,
        customer: str,
        codes,
        version: str,
        files,
        logic_type: str = sonyfw.DEFAULT_LOGIC_TYPE,
        android: str = '16',
        chunk_size: int = 1000,
    ):
        """files maps a (key, name) to the plain data or (data, gzipped)."""

        service_url = f'{SERVICE_URL}{model}/{customer}/{version}/{logic_type}'

        resources = []
        for (key, name), content in files.items():
            plain, gzipped = (
                content if isinstance(content, tuple) else (content, False)
            )
            stored = gzip.compress(plain) if gzipped else plain

            chunk_list_url = f'{service_url}/{name}/chunks'
            chunk_elements = []
            for number, start in enumerate(range(0, len(stored), chunk_size)):
                chunk_url = f'{STORAGE_URL}{model}/{version}/{name}/{number}'
                self.chunks[chunk_url] = stored[start : start + chunk_size]
                chunk_elements.append(
                    f'<file-chunk number="{number}">'
                    f'<size>{len(self.chunks[chunk_url])}</size>'
                    f'<link rel="download" href="{chunk_url}"/></file-chunk>'
                )
            # The service does not promise an order
            chunk_elements.reverse()
            self.pages[chunk_list_url] = (
                f'<file-chunks>{"".join(chunk_elements)}</file-chunks>'
            ).encode()

            resources.append(
                f'<file-resource><file-key>{key}</file-key>'
                f'<name>{name}</name><plain-size>{len(plain)}</plain-size>'
                f'<link rel="file-chunk-info" href="{chunk_list_url}"/>'
                f'<gzipped>{str(gzipped).lower()}</gzipped></file-resource>'
            )

        if '-' in codes[0]:
            customization = f'<cdf-id>{codes[0]}</cdf-id>'
        else:
            customization = ''.join(
                '<sales-item><sony-product-code>'
                f'{code}</sony-product-code></sales-item>'
                for code in codes
            )

        info = (
            f'<name>{model} {customer}</name>'
            f'<logic-type>{logic_type}</logic-type>'
            f'<link rel="self" href="{escape(service_url)}"/>'
            '<release-state>RELEASED</release-state>'
            f'<customization><customer>{customer}</customer>'
            f'{customization}</customization>'
            f'<software-version>{version}</software-version>'
            f'<android-version>{android}</android-version>'
        )
        self.pages[service_url] = (
            f'<software-device-service>{info}<file-resources>'
            f'{"".join(resources)}</file-resources></software-device-service>'
        ).encode()

        for code in codes:
            self.matches.setdefault((model, code), []).append(
                f'<software-device-service-info>{info}'
                '</software-device-service-info>'
            )

    def match(self, url: str) -> bytes:
        query = urllib.parse.parse_qs(urllib.parse.urlsplit(url).query)
        model = self.model_ids[query['ModelObjectId'][0]]
        kind = 'SPC' if 'SonyProductCode' in query else 'CDF'
        code = (query.get('SonyProductCode') or query['CDFId'])[0]

        infos = self.matches.get((model, code))
        if infos is not None:
            problem = sonyfw.PROBLEM_NONE
        elif any(c == code for _, c in self.matches):
            problem = f'{kind}_FROM_OTHER_HW_VARIANT'
        else:
            problem = f'{kind}_UNKNOWN'

        return (
            f'<match-response><device-problem>{problem}</device-problem>'
            f'<device-service-infos>{"".join(infos or [])}'
            '</device-service-infos></match-response>'
        ).encode()

    def open_url(self, url: str, offset: int = 0):
        self.requests.append((url, offset))

        faults = self.faults.get(url)
        fault = faults.pop(0) if faults else None

        if fault == 'unreachable':
            raise urllib.error.URLError('unreachable')
        if isinstance(fault, int):
            raise urllib.error.HTTPError(url, fault, 'fault', {}, None)  # type: ignore

        if url.startswith(sonyfw.MATCH_URL):
            return FakeResponse(self.match(url))
        if url in self.pages:
            return FakeResponse(self.pages[url])

        data = self.chunks[url]
        etag = hashlib.md5(data).hexdigest()
        if fault == 'no etag':
            etag = ''
        if fault == 'corrupt':
            data = bytes(b ^ 0xFF for b in data)
        if fault == 'cut':
            data = data[: len(data) // 2]

        if offset and self.ranges:
            return FakeResponse(data[offset:], 206, etag)
        return FakeResponse(data, 200, etag)

    def chunk_requests(self):
        return [(u, o) for u, o in self.requests if u in self.chunks]


APP_SW_FILES = {
    'super_X-FLASH-ALL-0000.sin': pattern(4000, 1),
    'boot_X-FLASH-ALL-0000.sin': pattern(700, 2),
    'update.xml': b'<update/>',
    'partition.zip': make_zip({'partition-image_X-FLASH-ALL.sin': b'p'}),
    'boot.zip': make_zip({'bootloader_X-FLASH-ALL.sin': b'b'}),
}
APP_SW = make_zip(APP_SW_FILES)
CUSTOMER_ID = make_zip({'CustomerID_test.ta': b'ta'})
NOTES = b'plain text ' * 300


class SonyfwTest(unittest.TestCase):
    def setUp(self):
        self.service = FakeService()
        self.service.add_firmware(
            'XQ-TT54',
            'XQ-TT54_Customized_EU',
            ['43049001', '43049002'],
            '99.1.A.2.50',
            {('APP_SW', 'APP-SW_OLD.zip'): APP_SW},
            android='15',
        )
        for logic_type in (sonyfw.DEFAULT_LOGIC_TYPE, 'CR_SOFTWARE_UPDATE'):
            self.service.add_firmware(
                'XQ-TT54',
                'XQ-TT54_Customized_EU',
                ['43049001', '43049002'],
                '99.1.A.2.203',
                {
                    ('APP_SW', 'APP-SW_TEST.zip'): APP_SW,
                    ('CUSTOMER_ID', 'CustomerID_test.zip'): CUSTOMER_ID,
                    ('NOTES', 'notes.txt'): (NOTES, True),
                },
                logic_type=logic_type,
            )
        self.service.add_firmware(
            'XQ-TT54',
            'XQ-TT54_Customized_TW',
            ['43049004'],
            '99.1.A.2.203',
            {('CUSTOMER_ID', 'CustomerID_tw.zip'): CUSTOMER_ID},
        )
        self.service.add_firmware(
            'XQ-TT72',
            'XQ-TT72_Customized_HK',
            ['43049010'],
            '99.1.A.2.203',
            {('CUSTOMER_ID', 'CustomerID_hk.zip'): CUSTOMER_ID},
        )
        self.service.add_firmware(
            'T1234',
            'Customized_XX',
            ['1399-0001'],
            '50.2.A.3.77-R1B',
            {('FSP', 'FSP_test.zip'): CUSTOMER_ID},
            android='',
        )

        self.temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp_dir.cleanup)
        self.dir = self.temp_dir.name

        old_cwd = os.getcwd()
        os.chdir(self.dir)
        self.addCleanup(os.chdir, old_cwd)

        for patch in (
            mock.patch.object(sonyfw, 'open_url', self.service.open_url),
            mock.patch.object(sonyfw, 'DEVICES', DEVICES),
            mock.patch.object(sonyfw.time, 'sleep'),
            mock.patch.dict(
                os.environ, {'XDG_CONFIG_HOME': path.join(self.dir, 'config')}
            ),
        ):
            patch.start()
            self.addCleanup(patch.stop)

    def run_main(self, *argv, tty: bool = False, answers=()):
        """Returns the exit status, what was printed and the errors."""

        out, err = io.StringIO(), io.StringIO()
        with contextlib.ExitStack() as stack:
            stack.enter_context(contextlib.redirect_stdout(out))
            stack.enter_context(contextlib.redirect_stderr(err))
            stack.enter_context(
                mock.patch.object(sonyfw.sys.stdin, 'isatty', return_value=tty)
            )
            stack.enter_context(
                mock.patch('builtins.input', side_effect=[*answers, EOFError])
            )
            status = sonyfw.main(list(argv))

        return status, out.getvalue(), err.getvalue()

    def model(self, name: str) -> sonyfw.Model:
        return sonyfw.find_model(sonyfw.fetch_models(), name)

    def app_sw(self) -> sonyfw.FileResource:
        services = sonyfw.fetch_model_services(
            self.model('XQ-TT54'), '43049001'
        )
        service = sonyfw.latest_service(services)
        assert service is not None
        files = sonyfw.fetch_file_resources(service)
        return next(f for f in files if f.key == 'APP_SW')

    def download(self, file: sonyfw.FileResource, output_dir: str = 'out'):
        os.makedirs(output_dir, exist_ok=True)
        with contextlib.redirect_stdout(io.StringIO()):
            return sonyfw.download_file(file, output_dir)

    #
    # Models and customizations
    #

    def test_models(self):
        models = sonyfw.fetch_models()

        self.assertEqual(
            [m.name for m in models], ['T1234', 'XQ-TT54', 'XQ-TT72']
        )
        model = models[1]
        self.assertEqual(
            (model.product, model.platform, model.hw_variant),
            ('PDX-999', 'TESTLAKE', 'PDX-999A4'),
        )
        self.assertEqual(model.model_id, 'm-XQ-TT54')

    def test_match_models(self):
        models = sonyfw.fetch_models()

        def match(value: str):
            return [m.name for m in sonyfw.match_models(models, value)]

        self.assertEqual(match('pdx999'), ['XQ-TT54', 'XQ-TT72'])
        self.assertEqual(match('PDX-999'), ['XQ-TT54', 'XQ-TT72'])
        self.assertEqual(match('xqtt54'), ['XQ-TT54'])
        self.assertEqual(match('xq-tt*'), ['XQ-TT54', 'XQ-TT72'])
        self.assertEqual(match('testhill'), ['T1234'])
        self.assertEqual(match('nothing'), [])

    def test_find_model_errors(self):
        models = sonyfw.fetch_models()

        with self.assertRaisesRegex(sonyfw.Error, 'Unknown model'):
            sonyfw.find_model(models, 'nothing')
        with self.assertRaisesRegex(sonyfw.Error, 'more than one model'):
            sonyfw.find_model(models, 'xq-tt')

    def test_version_order(self):
        versions = ['70.2.A.4.203', '70.1.A.3.263', '70.2.A.4.22', '70.2.A.4.3']
        self.assertEqual(
            sorted(versions, key=sonyfw.version_key),
            ['70.1.A.3.263', '70.2.A.4.3', '70.2.A.4.22', '70.2.A.4.203'],
        )
        self.assertLess(
            sonyfw.version_key('52.1.A.3.49-R3C'),
            sonyfw.version_key('52.1.A.3.137-R9C'),
        )

    def test_code_kinds(self):
        self.assertEqual(sonyfw.code_param('43041459'), 'SonyProductCode')
        self.assertEqual(sonyfw.code_param('1319-2606'), 'CDFId')
        for value in (
            '4304145',
            '430414590',
            '43041459\n',
            '1319-26061',
            'tw',
            '',
        ):
            with self.assertRaises(sonyfw.Error):
                sonyfw.code_param(value)

    def test_services(self):
        model = self.model('XQ-TT54')
        problem, services = sonyfw.fetch_services(model, '43049002')

        self.assertEqual(problem, sonyfw.PROBLEM_NONE)
        self.assertEqual(
            [(s.version, s.logic_type) for s in services],
            [
                ('99.1.A.2.50', sonyfw.DEFAULT_LOGIC_TYPE),
                ('99.1.A.2.203', 'CR_SOFTWARE_UPDATE'),
                ('99.1.A.2.203', sonyfw.DEFAULT_LOGIC_TYPE),
            ],
        )
        self.assertEqual(services[-1].codes, ['43049001', '43049002'])

        latest = sonyfw.latest_service(services)
        assert latest is not None
        self.assertEqual(latest.version, '99.1.A.2.203')
        self.assertEqual(latest.logic_type, sonyfw.DEFAULT_LOGIC_TYPE)

        older = sonyfw.latest_service(services, version='99.1.A.2.50')
        assert older is not None
        self.assertEqual(older.android_version, '15')
        self.assertIsNone(sonyfw.latest_service(services, version='1.2.3'))

        other = sonyfw.latest_service(services, 'CR_SOFTWARE_UPDATE')
        assert other is not None
        self.assertEqual(other.logic_type, 'CR_SOFTWARE_UPDATE')
        self.assertIsNone(sonyfw.latest_service(services, 'NO_SUCH_TYPE'))

    def test_cdf_services(self):
        problem, services = sonyfw.fetch_services(
            self.model('T1234'), '1399-0001'
        )

        self.assertEqual(problem, sonyfw.PROBLEM_NONE)
        self.assertEqual(services[0].customer, 'Customized_XX')
        self.assertEqual(services[0].codes, ['1399-0001'])

    def test_wrong_codes(self):
        model = self.model('XQ-TT54')

        with self.assertRaisesRegex(
            sonyfw.Error, 'another model of PDX-999, not XQ-TT54'
        ):
            sonyfw.fetch_model_services(model, '43049010')
        with self.assertRaisesRegex(sonyfw.Error, 'not known'):
            sonyfw.fetch_model_services(model, '43049999')

    def test_resolve_code(self):
        model = self.model('XQ-TT54')

        self.assertEqual(sonyfw.resolve_code(model, '43049999'), '43049999')
        self.assertEqual(sonyfw.resolve_code(model, '1399-0001'), '1399-0001')
        self.assertEqual(sonyfw.resolve_code(model, 'tw'), '43049004')
        # An exact name wins over the names it is a part of
        self.assertEqual(
            sonyfw.resolve_code(model, 'xq-tt54_customized_eu'), '43049001'
        )
        self.assertEqual(sonyfw.resolve_code(model, 'eu_uk'), '43049003')

        with self.assertRaisesRegex(sonyfw.Error, 'more than one'):
            sonyfw.resolve_code(model, 'customized')
        with self.assertRaisesRegex(sonyfw.Error, 'No customization'):
            sonyfw.resolve_code(model, 'jp')

    def test_user_devices(self):
        model = self.model('XQ-TT54')

        sonyfw.save_customizations(
            [
                sonyfw.Customization(
                    'XQ-TT54', 'XQ-TT54_Customized_JP', ['43049020']
                ),
                sonyfw.Customization(
                    'XQ-TT54', 'XQ-TT54_Customized_TW', ['43049004', '43049005']
                ),
            ]
        )
        sonyfw.save_customizations(
            [
                sonyfw.Customization(
                    'XQ-TT72', 'XQ-TT72_Customized_HK', ['43049010']
                )
            ]
        )

        found = {c.name: c.codes for c in sonyfw.model_customizations(model)}
        self.assertEqual(found['XQ-TT54_Customized_JP'], ['43049020'])
        # What was found later replaces the built-in entry
        self.assertEqual(
            found['XQ-TT54_Customized_TW'], ['43049004', '43049005']
        )
        self.assertEqual(
            found['XQ-TT54_Customized_EU'], ['43049001', '43049002']
        )
        self.assertEqual(len(found), 4)
        self.assertEqual(
            len(sonyfw.model_customizations(self.model('XQ-TT72'))), 1
        )

    def test_built_in_devices(self):
        with mock.patch.object(sonyfw, 'DEVICES', sonyfw_devices):
            customizations = sonyfw.parse_devices(sonyfw_devices)

        self.assertGreater(len(customizations), 200)
        seen = set()
        for c in customizations:
            self.assertTrue(c.model and c.name and c.codes, c.name)
            for code in c.codes:
                sonyfw.code_param(code)
                # A code belongs to one customization of one model
                self.assertNotIn(code, seen)
                seen.add(code)

    #
    # Downloads
    #

    def test_download(self):
        file = self.app_sw()
        file_path = self.download(file)

        assert file_path is not None
        with open(file_path, 'rb') as f:
            self.assertEqual(f.read(), APP_SW)
        self.assertEqual(os.listdir('out'), ['APP-SW_TEST.zip'])

        # More than one chunk, each asked for once and from its start
        requests = self.service.chunk_requests()
        self.assertGreater(len(requests), 1)
        self.assertEqual(len(requests), len(set(requests)))
        self.assertTrue(all(offset == 0 for _, offset in requests))

    def test_download_again(self):
        file = self.app_sw()
        self.download(file)
        self.service.requests.clear()

        self.download(file)
        self.assertEqual(self.service.chunk_requests(), [])

    def test_resume(self):
        file = self.app_sw()
        os.makedirs('out')
        # Two chunks and a part of the third one are there already
        with open('out/APP-SW_TEST.zip.part', 'wb') as f:
            f.write(APP_SW[:2300])

        file_path = self.download(file)

        assert file_path is not None
        with open(file_path, 'rb') as f:
            self.assertEqual(f.read(), APP_SW)

        requests = self.service.chunk_requests()
        self.assertFalse([u for u, _ in requests if u.endswith(('/0', '/1'))])
        self.assertEqual([o for u, o in requests if u.endswith('/2')], [300])

    def test_resume_damaged_part(self):
        file = self.app_sw()
        os.makedirs('out')
        damaged = bytearray(APP_SW[:2300])
        damaged[2100] ^= 0xFF
        with open('out/APP-SW_TEST.zip.part', 'wb') as f:
            f.write(damaged)

        file_path = self.download(file)

        assert file_path is not None
        with open(file_path, 'rb') as f:
            self.assertEqual(f.read(), APP_SW)
        # The rest was fetched, did not add up, and the chunk was started over
        self.assertEqual(
            [o for u, o in self.service.chunk_requests() if u.endswith('/2')],
            [300, 0],
        )

    def test_part_too_big(self):
        file = self.app_sw()
        os.makedirs('out')
        with open('out/APP-SW_TEST.zip.part', 'wb') as f:
            f.write(b'x' * (len(APP_SW) + 10))

        file_path = self.download(file)

        assert file_path is not None
        with open(file_path, 'rb') as f:
            self.assertEqual(f.read(), APP_SW)

    def chunk_url(self, number: int) -> str:
        return f'{STORAGE_URL}XQ-TT54/99.1.A.2.203/APP-SW_TEST.zip/{number}'

    def test_retries(self):
        for number, faults in enumerate(
            (
                ['unreachable', 'unreachable'],
                [500],
                ['cut'],
                ['corrupt'],
                ['cut', 'unreachable', 'corrupt', 503],
            )
        ):
            with self.subTest(faults=faults):
                self.service.faults[self.chunk_url(1)] = list(faults)
                self.service.requests.clear()

                file_path = self.download(self.app_sw(), f'out{number}')

                assert file_path is not None
                with open(file_path, 'rb') as f:
                    self.assertEqual(f.read(), APP_SW)
                self.assertEqual(
                    len(
                        [
                            u
                            for u, _ in self.service.chunk_requests()
                            if u == self.chunk_url(1)
                        ]
                    ),
                    len(faults) + 1,
                )

    def test_cut_is_resumed(self):
        self.service.faults[self.chunk_url(1)] = ['cut']
        self.download(self.app_sw())

        self.assertEqual(
            [
                o
                for u, o in self.service.chunk_requests()
                if u == self.chunk_url(1)
            ],
            [0, 500],
        )

    def test_gives_up(self):
        self.service.faults[self.chunk_url(1)] = ['unreachable'] * 20

        with self.assertRaisesRegex(sonyfw.Error, 'Failed to download'):
            self.download(self.app_sw())
        # What was downloaded is kept for the next run
        self.assertEqual(path.getsize('out/APP-SW_TEST.zip.part'), 1000)
        self.assertEqual(os.listdir('out'), ['APP-SW_TEST.zip.part'])

    def test_refused(self):
        self.service.faults[self.chunk_url(0)] = [403]

        with self.assertRaisesRegex(sonyfw.Error, 'refused the download'):
            self.download(self.app_sw())
        # No point in asking again
        self.assertEqual(len(self.service.chunk_requests()), 1)

    def test_no_ranges(self):
        self.service.ranges = False
        file = self.app_sw()
        os.makedirs('out')
        with open('out/APP-SW_TEST.zip.part', 'wb') as f:
            f.write(APP_SW[:2300])

        file_path = self.download(file)

        assert file_path is not None
        with open(file_path, 'rb') as f:
            self.assertEqual(f.read(), APP_SW)

    def test_no_etag(self):
        self.service.faults[self.chunk_url(0)] = ['no etag']

        file_path = self.download(self.app_sw())

        assert file_path is not None
        with open(file_path, 'rb') as f:
            self.assertEqual(f.read(), APP_SW)

    def test_gzipped(self):
        services = sonyfw.fetch_model_services(
            self.model('XQ-TT54'), '43049001'
        )
        service = sonyfw.latest_service(services)
        assert service is not None
        file = next(
            f for f in sonyfw.fetch_file_resources(service) if f.key == 'NOTES'
        )
        self.assertTrue(file.gzipped)

        file_path = self.download(file)

        assert file_path is not None
        with open(file_path, 'rb') as f:
            self.assertEqual(f.read(), NOTES)

    def test_locked(self):
        file = self.app_sw()
        os.makedirs('out')

        with open('out/APP-SW_TEST.zip.part', 'wb') as f:
            fcntl.flock(f, fcntl.LOCK_EX)
            with self.assertRaisesRegex(sonyfw.Error, 'another sonyfw'):
                self.download(file)

        self.assertEqual(self.service.chunk_requests(), [])

    def test_wrong_size(self):
        file = self.app_sw()
        file.size += 1

        with self.assertRaisesRegex(sonyfw.Error, 'expected'):
            self.download(file)

    def test_not_https(self):
        with mock.patch.object(sonyfw, 'open_url', real_open_url):
            with self.assertRaisesRegex(sonyfw.Error, 'not an https link'):
                sonyfw.fetch('http://example.com/file')

    def test_hash_chunk_part(self):
        data = pattern(900, 3)

        for chunk_offset, size, expected in (
            (0, 900, 900),
            (0, 2000, 900),
            # The file goes on after the chunk
            (0, 500, 500),
            (100, 300, 300),
            (400, 500, 500),
            (400, 2000, 500),
            (900, 100, 0),
            (5000, 100, 0),
        ):
            with self.subTest(chunk_offset=chunk_offset, size=size):
                done, md5 = sonyfw.hash_chunk_part(
                    io.BytesIO(data), chunk_offset, size
                )
                self.assertEqual(done, expected)
                self.assertEqual(
                    md5.hexdigest(),
                    hashlib.md5(
                        data[chunk_offset : chunk_offset + expected]
                    ).hexdigest(),
                )

    def test_chunk_complete(self):
        f = io.BytesIO(APP_SW[:2000])
        progress = sonyfw.Progress('name', 2000, 2000)

        sonyfw.download_chunk(self.chunk_url(1), 1000, f, 1000, progress)

        self.assertEqual(self.service.requests, [])
        self.assertEqual(f.getvalue(), APP_SW[:2000])

    def test_chunk_keeps_what_is_before_it(self):
        f = io.BytesIO(APP_SW[:1000] + b'junk')
        progress = sonyfw.Progress('name', 2000, 1004)
        self.service.faults[self.chunk_url(1)] = ['corrupt', 'cut']

        with contextlib.redirect_stdout(io.StringIO()):
            sonyfw.download_chunk(self.chunk_url(1), 1000, f, 1000, progress)

        self.assertEqual(f.getvalue(), APP_SW[:2000])
        self.assertEqual(progress.done, 2000)

    def test_stale_file(self):
        file = self.app_sw()
        os.makedirs('out')
        with open('out/APP-SW_TEST.zip', 'wb') as f:
            f.write(b'from another firmware')

        file_path = self.download(file)

        assert file_path is not None
        with open(file_path, 'rb') as f:
            self.assertEqual(f.read(), APP_SW)

    def test_service_answers(self):
        self.service.faults[sonyfw.PRODUCT_LIST_URL] = [500, 'unreachable']
        self.assertEqual(len(sonyfw.fetch_models()), 3)

        self.service.faults[sonyfw.PRODUCT_LIST_URL] = [400]
        with self.assertRaisesRegex(
            sonyfw.Error, r'refused the request \(400\)'
        ):
            sonyfw.fetch_models()
        self.assertEqual(self.service.faults[sonyfw.PRODUCT_LIST_URL], [])

        self.service.pages[sonyfw.PRODUCT_LIST_URL] = b'<html>Maintenance'
        with self.assertRaisesRegex(sonyfw.Error, 'Unexpected answer'):
            sonyfw.fetch_models()

    def test_incomplete_lists(self):
        service = sonyfw.fetch_services(self.model('XQ-TT54'), '43049004')[1][0]
        file = sonyfw.fetch_file_resources(service)[0]

        self.service.pages[file.url] = b'<file-chunks/>'
        with self.assertRaisesRegex(sonyfw.Error, 'Unexpected chunk list'):
            sonyfw.fetch_chunks(file)

        self.service.pages[service.url] = (
            b'<software-device-service><file-resources><file-resource>'
            b'<file-key>APP_SW</file-key></file-resource></file-resources>'
            b'</software-device-service>'
        )
        with self.assertRaisesRegex(sonyfw.Error, 'Unexpected file list'):
            sonyfw.fetch_file_resources(service)

    def test_parse_devices(self):
        customizations = sonyfw.parse_devices(
            '# comment\n\nXQ-AA11|Name_A|43040001, 43040002\n'
            'not a device line\n XQ-AA11 | Name_B | 1300-0001 \n'
        )

        self.assertEqual(
            [(c.model, c.name, c.codes) for c in customizations],
            [
                ('XQ-AA11', 'Name_A', ['43040001', '43040002']),
                ('XQ-AA11', 'Name_B', ['1300-0001']),
            ],
        )

    def test_verify(self):
        file_path = self.download(self.app_sw())
        assert file_path is not None

        with contextlib.redirect_stdout(io.StringIO()):
            sonyfw.verify_files([file_path])

            with open(file_path, 'r+b') as f:
                # Inside the data of the first member
                f.seek(120)
                byte = f.read(1)
                f.seek(120)
                f.write(bytes([byte[0] ^ 0xFF]))

            with self.assertRaisesRegex(sonyfw.Error, 'damaged'):
                sonyfw.verify_files([file_path])

        self.assertFalse(path.exists(file_path))

    def test_unpack(self):
        file = self.app_sw()
        file_path = self.download(file)
        assert file_path is not None

        with contextlib.redirect_stdout(io.StringIO()):
            sonyfw.unpack_files([file_path], 'out')

        self.assertEqual(
            sorted(os.listdir('out')),
            [
                '.sonyfw-unpacked',
                'boot',
                'boot_X-FLASH-ALL-0000.sin',
                'partition.zip',
                'super_X-FLASH-ALL-0000.sin',
                'update.xml',
            ],
        )
        self.assertEqual(os.listdir('out/boot'), ['bootloader_X-FLASH-ALL.sin'])
        with open('out/super_X-FLASH-ALL-0000.sin', 'rb') as f:
            self.assertEqual(
                f.read(), APP_SW_FILES['super_X-FLASH-ALL-0000.sin']
            )

        # Not downloaded again
        self.service.requests.clear()
        self.assertIsNone(self.download(file))
        self.assertEqual(self.service.chunk_requests(), [])

    #
    # Commands
    #

    def test_cmd_models(self):
        status, out, _ = self.run_main('models', 'pdx999')

        self.assertEqual(status, 0)
        lines = out.splitlines()
        self.assertEqual(len(lines), 3)
        self.assertEqual(
            lines[1].split(), ['XQ-TT54', 'PDX-999', 'TESTLAKE', '3']
        )
        self.assertEqual(
            lines[2].split(), ['XQ-TT72', 'PDX-999', 'TESTLAKE', '0']
        )

    def test_cmd_list(self):
        status, out, _ = self.run_main('list', 'xq-tt54')

        self.assertEqual(status, 0)
        self.assertIn('XQ-TT54 (PDX-999, TESTLAKE)', out)
        rows = [line.split() for line in out.splitlines() if line[:1].isdigit()]
        self.assertEqual(
            rows,
            [
                [
                    '1',
                    'XQ-TT54_Customized_EU',
                    '99.1.A.2.203',
                    '16',
                    '43049001',
                    '43049002',
                ],
                [
                    '2',
                    'XQ-TT54_Customized_EU_UK',
                    '(not',
                    'offered)',
                    '43049003',
                ],
                [
                    '3',
                    'XQ-TT54_Customized_TW',
                    '99.1.A.2.203',
                    '16',
                    '43049004',
                ],
            ],
        )

    def test_cmd_list_offline(self):
        self.service.requests.clear()
        status, out, _ = self.run_main('list', 'XQ-TT54', '--offline')

        self.assertEqual(status, 0)
        self.assertIn('XQ-TT54_Customized_TW', out)
        self.assertNotIn('99.1.A.2.203', out)
        self.assertEqual(
            [u for u, _ in self.service.requests], [sonyfw.PRODUCT_LIST_URL]
        )

    def test_cmd_list_unknown(self):
        status, out, _ = self.run_main('list', 'XQ-TT72')

        self.assertEqual(status, 0)
        self.assertIn('No customization of XQ-TT72 is known', out)

    def test_cmd_info(self):
        status, out, _ = self.run_main(
            'info', 'XQ-TT54', 'xq-tt54_customized_eu'
        )

        self.assertEqual(status, 0)
        self.assertIn('Files of 99.1.A.2.203:', out)
        self.assertRegex(out, r'APP_SW +\d+\.\d KiB +APP-SW_TEST\.zip')
        self.assertIn('99.1.A.2.50', out)
        self.assertIn('Codes of this customization: 43049001 43049002', out)

    def test_cmd_get(self):
        status, out, err = self.run_main('get', 'XQ-TT54', '43049002')

        self.assertEqual((status, err), (0, ''))
        output_dir = 'XQ-TT54_Customized_EU_99.1.A.2.203'
        self.assertIn(f'Firmware is at {output_dir}', out)
        self.assertEqual(
            sorted(os.listdir(output_dir)),
            ['APP-SW_TEST.zip', 'CustomerID_test.zip', 'notes.txt'],
        )
        self.assertIn('Verifying APP-SW_TEST.zip', out)

    def test_cmd_get_options(self):
        status, out, _ = self.run_main(
            'get', 'XQ-TT54', '43049001',
            '-v', '99.1.A.2.50', '-o', 'old', '--no-verify',
        )  # fmt: skip
        self.assertEqual(status, 0)
        self.assertEqual(os.listdir('old'), ['APP-SW_OLD.zip'])
        self.assertNotIn('Verifying', out)

        status, _, _ = self.run_main(
            'get', 'XQ-TT54', '43049001',
            '--only', 'customer_id', '--only', 'NOTES', '-o', 'some',
        )  # fmt: skip
        self.assertEqual(status, 0)
        self.assertEqual(
            sorted(os.listdir('some')), ['CustomerID_test.zip', 'notes.txt']
        )

        status, _, _ = self.run_main(
            'get', 'XQ-TT54', '43049001', '-o', 'folder', '--unpack'
        )
        self.assertEqual(status, 0)
        self.assertIn('boot', os.listdir('folder'))
        self.assertIn('CustomerID_test.ta', os.listdir('folder'))
        self.assertFalse(
            [n for n in os.listdir('folder') if n.startswith('APP')]
        )

    def test_cmd_get_cdf(self):
        status, out, _ = self.run_main('get', 'T1234', 'customized_xx')

        self.assertEqual(status, 0)
        self.assertEqual(
            os.listdir('T1234_Customized_XX_50.2.A.3.77-R1B'), ['FSP_test.zip']
        )
        self.assertIn('T1234 Customized_XX 50.2.A.3.77-R1B', out)

    def test_cmd_errors(self):
        for argv, message in (
            (['get', 'XQ-TT54', 'jp'], 'No customization of XQ-TT54'),
            (['get', 'XQ-TT54', '43049001', '-v', '1.2.3'], 'No such firmware'),
            (['get', 'XQ-TT54', '43049001', '--only', 'X'], 'No files'),
            (
                ['info', 'XQ-TT54', '43049001', '-v', '1.2.3'],
                'No such firmware',
            ),
            (['scan', 'XQ-TT54', '43049001', '--step', '0'], 'at least 1'),
            (['get', 'XQ-TT54', '43049010'], 'another model'),
            (['info', 'nothing', '43049001'], 'Unknown model'),
            (['scan', 'XQ-TT54', 'abc'], 'neither'),
            (['scan', 'XQ-TT54', '43049001', '1399-0001'], 'same kind'),
            (['scan', 'XQ-TT54', '43049002', '43049001'], 'before the first'),
            (['scan', 'XQ-TT54', '43040000', '43049999'], 'more than'),
        ):
            with self.subTest(argv=argv):
                status, _, err = self.run_main(*argv)
                self.assertEqual(status, 1)
                self.assertIn(message, err)
                self.assertTrue(err.startswith('Error: '))

    def test_cmd_scan(self):
        status, out, _ = self.run_main(
            'scan', 'XQ-TT54', '43049000', '43049012'
        )

        self.assertEqual(status, 0)
        self.assertIn('Checking 13 codes against XQ-TT54', out)
        self.assertIn(
            '43049001  XQ-TT54_Customized_EU  (latest 99.1.A.2.203)', out
        )
        self.assertIn('Codes of other models of PDX-999: 43049010', out)

        with open(sonyfw.user_devices_path(), encoding='utf-8') as f:
            saved = f.read().splitlines()[1:]
        self.assertEqual(
            saved,
            [
                'XQ-TT54|XQ-TT54_Customized_EU|43049001,43049002',
                'XQ-TT54|XQ-TT54_Customized_TW|43049004',
            ],
        )

    def test_cmd_scan_cdf(self):
        status, out, _ = self.run_main(
            'scan', 'T1234', '1398-9998', '1399-0002', '--step', '1'
        )

        self.assertEqual(status, 0)
        self.assertIn('Checking 5 codes', out)
        self.assertIn('1399-0001  Customized_XX', out)
        self.assertEqual(
            sonyfw.scan_codes('1398-9999', '1399-0001', 1),
            ['1398-9999', '1399-0000', '1399-0001'],
        )
        self.assertEqual(
            sonyfw.scan_codes('43049000', '43049009', 4),
            ['43049000', '43049004', '43049008'],
        )

    def test_cmd_scan_nothing(self):
        status, out, _ = self.run_main(
            'scan', 'XQ-TT54', '43049100', '43049103'
        )

        self.assertEqual(status, 0)
        self.assertIn('No code in this range belongs to XQ-TT54', out)
        self.assertFalse(path.exists(sonyfw.user_devices_path()))

    def test_interrupted(self):
        with mock.patch.object(
            sonyfw, 'download_chunk', side_effect=KeyboardInterrupt
        ):
            status, out, _ = self.run_main('get', 'XQ-TT54', '43049001')

        self.assertEqual(status, 130)
        self.assertIn('run the same command again to resume', out)

    def test_no_command(self):
        status, out, _ = self.run_main()

        self.assertEqual(status, 2)
        self.assertIn('usage: sonyfw', out)

    def test_interactive(self):
        status, out, _ = self.run_main(
            tty=True, answers=['pdx999', '0', '1', 'x', '3', 'y']
        )

        self.assertEqual(status, 0)
        self.assertIn('XQ-TT54 (PDX-999, TESTLAKE)', out)
        self.assertEqual(
            os.listdir('XQ-TT54_Customized_TW_99.1.A.2.203'),
            ['CustomerID_tw.zip'],
        )

    def test_interactive_declined(self):
        status, _, _ = self.run_main(
            tty=True, answers=['', 'no', 'xqtt54', '1', 'n']
        )

        self.assertEqual(status, 0)
        self.assertEqual(os.listdir('.'), [])

    def test_interactive_unknown_model(self):
        status, out, _ = self.run_main(
            tty=True, answers=['xqtt72', '43049010', '']
        )

        self.assertEqual(status, 0)
        self.assertIn('No customization of XQ-TT72 is known', out)
        self.assertEqual(
            os.listdir('XQ-TT72_Customized_HK_99.1.A.2.203'),
            ['CustomerID_hk.zip'],
        )

    def test_interactive_no_more_input(self):
        status, _, err = self.run_main(tty=True, answers=['pdx999'])

        self.assertEqual(status, 1)
        self.assertIn('Error', err)

    def test_service_down(self):
        self.service.faults[sonyfw.PRODUCT_LIST_URL] = ['unreachable'] * 20

        status, _, err = self.run_main('models')

        self.assertEqual(status, 1)
        self.assertIn('Failed to reach the update service', err)

    def test_default_output_dir(self):
        model = self.model('XQ-TT54')
        services = sonyfw.fetch_services(model, '43049001')[1]
        self.assertEqual(
            sonyfw.default_output_dir(model, services[-1]),
            'XQ-TT54_Customized_EU_99.1.A.2.203',
        )

        old_model = self.model('T1234')
        services = sonyfw.fetch_services(old_model, '1399-0001')[1]
        self.assertEqual(
            sonyfw.default_output_dir(old_model, services[-1]),
            'T1234_Customized_XX_50.2.A.3.77-R1B',
        )

    def test_format_size(self):
        self.assertEqual(sonyfw.format_size(414), '414 B')
        self.assertEqual(sonyfw.format_size(1949500), '1.9 MiB')
        self.assertEqual(sonyfw.format_size(4391560132), '4.09 GiB')


real_open_url = sonyfw.open_url
sonyfw_devices = sonyfw.DEVICES

if __name__ == '__main__':
    unittest.main()

