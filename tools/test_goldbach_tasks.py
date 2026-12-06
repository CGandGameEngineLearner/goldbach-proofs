"""Task-list CLI failure handling; HTTP responses are always local fixtures."""

import contextlib
import io
import json
import sys
import unittest
import urllib.error
from unittest.mock import Mock, patch

from tools import goldbach


class Response(io.BytesIO):
    headers = {}


class TaskListErrorTests(unittest.TestCase):
    def setUp(self):
        self.opener = Mock()
        self.enterContext(patch.object(goldbach.urllib.request, "build_opener", return_value=self.opener))

    def main(self, *args):
        output = io.StringIO()
        with patch.object(sys, "argv", ["goldbach.py", "tasks", *args]), contextlib.redirect_stdout(output):
            goldbach.main()
        return json.loads(output.getvalue())

    def assert_task_error(self, detail, *args):
        errors = io.StringIO()
        with contextlib.redirect_stderr(errors), self.assertRaises(SystemExit) as caught:
            self.main(*args)
        self.assertEqual(caught.exception.code, 1)
        self.assertIn("Could not read the goldbach task desk:", errors.getvalue())
        self.assertIn(detail, errors.getvalue())
        self.assertNotIn("Traceback", errors.getvalue())

    def test_invalid_json_is_reported(self):
        self.opener.open.return_value = Response(b"<html>upstream unavailable</html>")
        self.assert_task_error("Expecting value")

    def test_read_timeout_is_reported(self):
        self.opener.open.side_effect = TimeoutError("timed out")
        self.assert_task_error("timed out")

    def test_connection_error_is_still_reported(self):
        self.opener.open.side_effect = urllib.error.URLError("network unavailable")
        self.assert_task_error("network unavailable")

    def test_second_page_invalid_json_is_reported(self):
        first = {"available": 101, "tasks": [{"id": str(i)} for i in range(100)]}
        self.opener.open.side_effect = [Response(json.dumps(first).encode()), Response(b"not json")]
        self.assert_task_error("Expecting value", "--limit", "101")
        self.assertEqual(self.opener.open.call_count, 2)

    def test_valid_pagination_and_problem_selection_are_unchanged(self):
        first = {"available": 101, "tasks": [{"id": str(i)} for i in range(100)]}
        second = {"available": 101, "tasks": [{"id": "100"}]}
        self.opener.open.side_effect = [Response(json.dumps(first).encode()), Response(json.dumps(second).encode())]
        result = self.main("--problem", "square-packing", "--limit", "101")
        self.assertEqual(result, {"available": 101, "tasks": [{"id": str(i)} for i in range(101)]})
        urls = [call.args[0].full_url for call in self.opener.open.call_args_list]
        self.assertEqual(urls, [
            goldbach.SITE + "/problems/square-packing/api/tasks?limit=100",
            goldbach.SITE + "/problems/square-packing/api/tasks?limit=1&offset=100",
        ])


if __name__ == "__main__":
    unittest.main()
