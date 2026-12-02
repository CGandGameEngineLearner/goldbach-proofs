import gzip
import hashlib
import json
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import MagicMock, patch

from tools import goldbach


class TaskListingTests(unittest.TestCase):
    def test_downloads_only_the_requested_count_from_the_tasks_api(self):
        payload = {"problem": "twin-primes", "available": 10, "tasks": [{"id": "one"}]}
        opener = MagicMock()
        response = opener.open.return_value.__enter__.return_value
        response.headers = {"Content-Encoding": "gzip"}
        response.read.return_value = gzip.compress(json.dumps(payload).encode())
        with patch.object(goldbach.urllib.request, "build_opener", return_value=opener):
            self.assertEqual(goldbach.list_tasks("twin-primes", 1), payload)
        self.assertTrue(opener.open.call_args.args[0].full_url.endswith("/problems/twin-primes/api/tasks?limit=1"))
        self.assertEqual(opener.open.call_count, 1)

    def test_large_requests_use_bounded_pages(self):
        def response(items):
            reply = MagicMock()
            reply.__enter__.return_value.headers = {"Content-Encoding": "gzip"}
            reply.__enter__.return_value.read.return_value = gzip.compress(json.dumps({
                "problem": "twin-primes", "available": 101, "tasks": items,
            }).encode())
            return reply
        opener = MagicMock()
        opener.open.side_effect = [response([{"id": str(i)} for i in range(100)]), response([{"id": "100"}])]
        with patch.object(goldbach.urllib.request, "build_opener", return_value=opener):
            self.assertEqual(len(goldbach.list_tasks("twin-primes", 101)["tasks"]), 101)
        self.assertTrue(opener.open.call_args.args[0].full_url.endswith("/api/tasks?limit=1&offset=100"))


class ClaimReceiptTests(unittest.TestCase):
    def test_generated_task_with_legacy_import_reports_reason_and_releases_lease(self):
        statement = "True"
        key = hashlib.sha256(b"goldbach\nTrue").hexdigest()[:24]
        task_id = f"L-goldbach-cut-{key}"
        module = f"Conjectures.Cuts.Task{key}"
        gap = {
            "id": task_id,
            "statement": statement,
            "module": module,
            "file": f"lean/Conjectures/Cuts/Task{key}.lean",
            "imports": ["PEqualNP.Outside.LegacyLemma"],
        }
        receipt = {"gap": gap, "lease": {"token": "example-lease"}}
        with TemporaryDirectory() as directory, patch.dict(
            goldbach.os.environ, {"XDG_STATE_HOME": directory}
        ), patch.object(goldbach, "command", side_effect=["", "local-base", '{"gaps": []}']), patch.object(
            goldbach, "authenticated_login", return_value="example"
        ), patch.object(goldbach, "desk", side_effect=[receipt, {}]) as desk:
            state = Path(directory) / "goldbach-lease.json"
            with self.assertRaisesRegex(SystemExit, "generated task has invalid Lean imports"):
                goldbach.claim(state, task_id, "goldbach")
            self.assertFalse(state.exists())
            self.assertFalse(goldbach.pending_claim_path(state).exists())
            desk.assert_called_with("release", {"reason": "superseded"}, "example-lease", problem="goldbach")
