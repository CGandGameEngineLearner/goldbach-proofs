"""Online model catalogue validation and offline fallback, without live HTTP."""

import contextlib
import gzip
import io
import json
import sys
import unittest
import urllib.error
from unittest.mock import Mock, patch

from tools import goldbach


def catalog():
    return {
        "models": [{"id": "model-remote", "provider": "Example"}],
        "observed": [{"id": "model-used", "provider": "Example", "accepted": 2, "points": 1.5}],
        "providers": [{"name": "Example", "orgs": ["example"]}],
        "offset": 0, "limit": 30, "has_more": False,
    }


class Response(io.BytesIO):
    def __init__(self, body, headers=None):
        super().__init__(body)
        self.headers = headers or {}


class ModelCatalogFallbackTests(unittest.TestCase):
    def setUp(self):
        self.opener = Mock()
        self.enterContext(patch.object(goldbach.urllib.request, "build_opener", return_value=self.opener))
        self.local_payload = {"models": [{"id": "model-local", "provider": "Example"}]}
        self.local = self.enterContext(patch.object(goldbach, "local_model_catalog", return_value=self.local_payload))
        self.errors = io.StringIO()

    def response(self, payload):
        self.opener.open.return_value = Response(json.dumps(payload).encode())

    def fetch(self, **kwargs):
        with contextlib.redirect_stderr(self.errors):
            return goldbach.fetch_models(**kwargs)

    def test_error_object_falls_back_and_preserves_query(self):
        self.response({"error": "temporarily unavailable"})
        result, source = self.fetch(query="needle", provider="Example", offset=60, limit=15)
        self.assertEqual((result, source), (self.local_payload, "local"))
        self.local.assert_called_once_with(query="needle", provider="Example", offset=60, limit=15)
        self.assertIn("using local catalog", self.errors.getvalue())

    def test_invalid_catalog_sections_fall_back(self):
        invalid = [None, [], {}, {"models": {}}, {"models": [None]},
                   {"models": [{"id": "x"}]}, {"models": [{"id": 4, "provider": "Example"}]},
                   dict(catalog(), observed=None),
                   dict(catalog(), observed=[{"id": "x", "provider": "Example"}]),
                   dict(catalog(), providers=[{"name": "Example", "orgs": "not-a-list"}]),
                   dict(catalog(), providers=[{"name": "Example", "orgs": [None]}])]
        for payload in invalid:
            with self.subTest(payload=payload):
                self.response(payload)
                self.assertEqual(self.fetch(), (self.local_payload, "local"))

    def test_invalid_pagination_falls_back(self):
        for changes in ({"has_more": "yes"}, {"offset": "0"}, {"offset": -1},
                        {"limit": 0}, {"limit": True}):
            with self.subTest(changes=changes):
                self.response(dict(catalog(), **changes))
                self.assertEqual(self.fetch(), (self.local_payload, "local"))

    def test_valid_remote_catalog_is_preserved(self):
        payload = dict(catalog(), future_extension={"value": 1})
        self.response(payload)
        self.assertEqual(self.fetch(), (payload, "remote"))
        self.local.assert_not_called()
        self.assertEqual(self.errors.getvalue(), "")

    def test_empty_and_older_minimal_catalogs_are_valid(self):
        for payload in ({"models": []}, {"models": [{"id": "x", "provider": "Example"}]},
                        dict(catalog(), models=[], observed=[], providers=[])):
            with self.subTest(payload=payload):
                self.response(payload)
                self.assertEqual(self.fetch(), (payload, "remote"))
        self.local.assert_not_called()

    def test_gzip_remote_response_is_validated_after_decoding(self):
        payload = catalog()
        self.opener.open.return_value = Response(gzip.compress(json.dumps(payload).encode()),
                                                {"Content-Encoding": "GZIP"})
        self.assertEqual(self.fetch(), (payload, "remote"))
        self.local.assert_not_called()

    def test_network_failure_keeps_the_existing_fallback(self):
        self.opener.open.side_effect = urllib.error.URLError("offline")
        self.assertEqual(self.fetch(query="x", provider="Example", offset=1, limit=5),
                         (self.local_payload, "local"))
        self.local.assert_called_once_with(query="x", provider="Example", offset=1, limit=5)

    def test_explicit_offline_never_opens_the_network(self):
        self.assertEqual(self.fetch(offline=True, query="x"), (self.local_payload, "local"))
        self.opener.open.assert_not_called()

    def test_json_cli_fallback_keeps_stdout_machine_readable(self):
        self.response({"error": "unavailable"})
        output = io.StringIO()
        with patch.object(sys, "argv", ["goldbach.py", "models", "--json", "--search", "x"]), \
                contextlib.redirect_stdout(output), contextlib.redirect_stderr(self.errors):
            goldbach.main()
        self.assertEqual(json.loads(output.getvalue()), self.local_payload)
        self.assertIn("using local catalog", self.errors.getvalue())

    def test_both_sources_failing_reports_both_causes(self):
        self.opener.open.side_effect = urllib.error.URLError("remote unavailable")
        self.local.side_effect = OSError("local catalog missing")
        with self.assertRaises(SystemExit) as caught:
            self.fetch()
        self.assertIn("remote unavailable", str(caught.exception))
        self.assertIn("local catalog missing", str(caught.exception))


if __name__ == "__main__":
    unittest.main()
