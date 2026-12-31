"""Offline tests for the daily deposit check. Run with unittest discovery."""
from io import BytesIO
import json
import unittest
from unittest.mock import patch

import check_zenodo as check


class ArchiveChecks(unittest.TestCase):
    tag = "daily-2026-12-30"

    def record(self):
        return {
            "conceptrecid": check.CONCEPT, "id": 123,
            "metadata": {
                "version": self.tag,
                "related_identifiers": [
                    {"identifier": f"https://github.com/{check.REPO}/tree/{self.tag}"}],
            },
            "files": [{"key": f"{check.REPO}-{self.tag}.zip", "size": 1800000000}],
        }

    def lookup(self, row, header=b"PK\x03\x04"):
        response = BytesIO(json.dumps({"hits": {"hits": [row]}}).encode())
        with patch.object(check, "urlopen", side_effect=[response, BytesIO(header)]) as http:
            result = check.find_archive(self.tag)
            if result:
                self.assertEqual(http.call_args.args[0].get_header("Range"), "bytes=0-3")
            return result

    def test_matching_zip(self):
        self.assertIn("/records/123 ", self.lookup(self.record()))

    def test_wrong_project_or_version(self):
        row = self.record()
        row["conceptrecid"] = "999"
        self.assertIsNone(self.lookup(row))
        row = self.record()
        row["metadata"]["version"] += "-r2"
        self.assertIsNone(self.lookup(row))

    def test_wrong_source(self):
        row = self.record()
        row["metadata"]["related_identifiers"] = []
        with self.assertRaisesRegex(ValueError, "matching GitHub source"):
            self.lookup(row)

    def test_error_page_and_missing_zip(self):
        row = self.record()
        row["files"][0]["size"] = 313
        for files in (row["files"], []):
            with self.assertRaisesRegex(ValueError, "undersized ZIP"):
                self.lookup({**row, "files": files})
        with self.assertRaisesRegex(ValueError, "signature"):
            self.lookup(self.record(), b"429:")

    @patch.object(check.time, "sleep")
    def test_retries_and_exhaustion(self, sleep):
        with patch.object(check, "find_archive", side_effect=[None, TimeoutError(), "found"]):
            check.wait_for_archive(self.tag, 3)
            self.assertEqual(sleep.call_count, 2)
        with patch.object(check, "find_archive", return_value=None):
            with self.assertRaises(SystemExit):
                check.wait_for_archive(self.tag, 1)
