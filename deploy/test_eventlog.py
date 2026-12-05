"""Run with python -m unittest deploy.test_eventlog -v (Python 3.11+ and OpenSSL)."""

import calendar
import json
import os
import subprocess
import sys
import tempfile
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from http.client import HTTPSConnection
from pathlib import Path

from deploy import log_summary
from deploy.eventlog import EventLog
from deploy.test_desk_scale import DeskServerTestCase


class EventLogUnitTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.folder = Path(temporary.name)

    def records(self, directory):
        return [json.loads(line) for path in sorted(Path(directory).glob("events-*.jsonl"))
                for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]

    def test_write_creates_jsonl_with_expected_fields(self):
        directory = self.folder / "logs"
        log = EventLog(directory)
        log.write("error", "storage unavailable", status=503, method="GET", path="/api/tasks?token=secret",
                  error=ValueError("boom"))
        log.close()
        rows = self.records(directory)
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0]["kind"], "error")
        self.assertEqual(rows[0]["message"], "storage unavailable")
        self.assertEqual(rows[0]["status"], 503)
        self.assertEqual(rows[0]["method"], "GET")
        # Query strings can carry tokens, so only the route is kept.
        self.assertEqual(rows[0]["path"], "/api/tasks")
        self.assertEqual(rows[0]["error"], "boom")
        self.assertIn("ValueError", rows[0]["traceback"])
        self.assertIsInstance(rows[0]["at"], float)

    def test_optional_fields_are_omitted(self):
        directory = self.folder / "logs"
        log = EventLog(directory)
        log.write("connection", "ConnectionResetError")
        log.close()
        row = self.records(directory)[0]
        self.assertNotIn("status", row)
        self.assertNotIn("path", row)
        self.assertNotIn("traceback", row)

    def test_hour_rollover_switches_file(self):
        directory = self.folder / "logs"
        log = EventLog(directory)
        base = calendar.timegm(time.strptime("2026-12-03 10:30:00", "%Y-%m-%d %H:%M:%S"))
        log.write("error", "first hour", when=base)
        log.write("error", "second hour", when=base + 3600)
        log.close()
        names = sorted(path.name for path in directory.glob("events-*.jsonl"))
        self.assertEqual(names, ["events-20261203-10.jsonl", "events-20261203-11.jsonl"])
        self.assertEqual([row["message"] for row in self.records(directory)], ["first hour", "second hour"])

    def test_long_values_are_clipped(self):
        directory = self.folder / "logs"
        log = EventLog(directory)
        log.write("error", "x" * 5000, error="y" * 5000)
        log.close()
        row = self.records(directory)[0]
        self.assertLess(len(row["message"]), 2100)
        self.assertIn("more]", row["message"])
        self.assertLess(len(row["traceback"]), 8100)

    def test_unserialisable_values_do_not_raise(self):
        directory = self.folder / "logs"
        log = EventLog(directory)
        log.write("error", object(), error=object())
        log.close()
        self.assertEqual(len(self.records(directory)), 1)

    def test_reopen_failure_retries_on_next_write(self):
        directory = self.folder / "logs"
        log = EventLog(directory)
        log.write("error", "before failure")
        # Simulate a transient failure at the hour boundary: the writer must not be stuck
        # with a stale hour and silently drop the rest of the hour.
        real_open = os.open
        calls = {"n": 0}

        def flaky_open(*args, **kwargs):
            calls["n"] += 1
            if calls["n"] == 1:
                raise OSError("disk full")
            return real_open(*args, **kwargs)

        os.open = flaky_open
        try:
            log.write("error", "first attempt fails")
            log.write("error", "second attempt succeeds")
        finally:
            os.open = real_open
        log.close()
        messages = [row["message"] for row in self.records(directory)]
        self.assertIn("before failure", messages)
        self.assertIn("second attempt succeeds", messages)

    def test_write_failure_is_counted_and_retried(self):
        directory = self.folder / "logs"
        log = EventLog(directory)
        log.write("error", "initial")
        real_flush = log._handle.flush
        failures = {"remaining": 1}

        def flaky_flush():
            if failures["remaining"]:
                failures["remaining"] -= 1
                raise OSError("disk full")
            return real_flush()

        log._handle.flush = flaky_flush
        log.write("error", "write fails")
        self.assertEqual(log.failures, 1)
        log.write("error", "retry succeeds")
        log.close()
        messages = [row["message"] for row in self.records(directory)]
        self.assertIn("retry succeeds", messages)

    def test_connection_events_omit_traceback(self):
        directory = self.folder / "logs"
        log = EventLog(directory)
        log.write("connection", "ConnectionResetError", error=ConnectionResetError("reset"),
                  traceback_text=False)
        log.close()
        row = self.records(directory)[0]
        self.assertNotIn("traceback", row)
        self.assertEqual(row["error"], "reset")

    @unittest.skipIf(os.name != "posix", "POSIX permission bits only")
    def test_log_files_are_owner_only(self):
        directory = self.folder / "logs"
        log = EventLog(directory)
        log.write("error", "secret-ish")
        log.close()
        mode = next(directory.glob("events-*.jsonl")).stat().st_mode & 0o777
        self.assertEqual(mode & 0o077, 0, oct(mode))

    def test_concurrent_writes_do_not_lose_lines(self):
        directory = self.folder / "logs"
        log = EventLog(directory)
        def hammer(_):
            for index in range(500):
                log.write("error", f"n{index}")
        with ThreadPoolExecutor(max_workers=8) as pool:
            list(pool.map(hammer, range(8)))
        log.close()
        rows = self.records(directory)
        self.assertEqual(len(rows), 4000)
        self.assertEqual(len({row["message"] for row in rows}), 500)


class LogSummaryTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.folder = Path(temporary.name)

    def write(self, name, rows):
        (self.folder / name).write_text(
            "".join(json.dumps(row) + "\n" for row in rows), encoding="utf-8")

    def test_summary_counts_kinds_statuses_and_top_errors(self):
        now = time.time()
        self.write("events-20261203-10.jsonl", [
            {"at": now - 100, "kind": "error", "message": "storage unavailable", "status": 503, "error": "disk full"},
            {"at": now - 90, "kind": "error", "message": "storage unavailable", "status": 503, "error": "disk full"},
            {"at": now - 80, "kind": "exception", "message": "unhandled", "error": "KeyError: x"},
            {"at": now - 70, "kind": "response", "message": "HTTP 404", "status": 404, "path": "/nope"},
            {"at": now - 60, "kind": "connection", "message": "ConnectionResetError"},
        ])
        summary = log_summary.summarise(log_summary.read_events(self.folder), 5)
        self.assertEqual(summary["total"], 5)
        self.assertEqual(summary["by_kind"], {"error": 2, "exception": 1, "response": 1, "connection": 1})
        self.assertEqual(summary["by_status"], {"503": 2, "404": 1})
        self.assertEqual(summary["top_errors"], {"disk full": 2, "KeyError: x": 1})
        self.assertEqual(summary["top_paths"], {"/nope": 1})
        self.assertAlmostEqual(summary["first_at"], now - 100, places=3)

    def test_since_filter_drops_older_events(self):
        now = time.time()
        self.write("events-20261203-10.jsonl", [
            {"at": now - 7200, "kind": "error", "message": "old"},
            {"at": now - 60, "kind": "error", "message": "new"},
        ])
        rows = list(log_summary.read_events(self.folder, since=now - 3600))
        self.assertEqual([row["message"] for row in rows], ["new"])

    def test_unparsable_lines_are_reported_not_fatal(self):
        (self.folder / "events-20261203-10.jsonl").write_text('{"at": 1, "kind": "error"}\nnot json\n\n',
                                                              encoding="utf-8")
        rows = list(log_summary.read_events(self.folder))
        self.assertEqual([row["kind"] for row in rows], ["error", "unparsable"])

    def test_render_handles_empty_directory(self):
        summary = log_summary.summarise(log_summary.read_events(self.folder), 5)
        self.assertEqual(summary["total"], 0)
        text = log_summary.render(summary, self.folder)
        self.assertIn("no events", text)

    def test_main_reports_missing_directory(self):
        self.assertEqual(log_summary.main([str(self.folder / "absent")]), 2)

    def test_main_reads_directory_and_emits_json(self):
        self.write("events-20261203-10.jsonl", [{"at": time.time(), "kind": "error", "message": "x", "status": 500}])
        self.assertEqual(log_summary.main([str(self.folder), "--json"]), 0)


# The inherited launcher overrides log_request, which would bypass both the counters and
# the event log. Silencing log_message instead keeps the hooks intact.
LAUNCHER = """
from server import Server, Handler

class FixtureHandler(Handler):
    def log_message(self, *args):
        pass

with Server(('127.0.0.1', 0), FixtureHandler) as server:
    print(server.server_port, flush=True)
    server.serve_forever()
"""


class EventLogEndpointTest(DeskServerTestCase):
    def setUp(self):
        super().setUp()
        self.restart_server()

    def restart_server(self):
        self.stop_server()
        self.server = subprocess.Popen(
            [sys.executable, "-B", "-c", LAUNCHER], cwd=self.folder,
            env={**os.environ, "CREDENTIALS_DIRECTORY": str(self.folder), "STATE_DIRECTORY": str(self.folder)},
            stdout=subprocess.PIPE, text=True,
        )
        self.port = int(self.server.stdout.readline())

    def raw(self, method, path, payload=None):
        with closing(HTTPSConnection("127.0.0.1", self.port, timeout=45, context=self.context)) as conn:
            conn.request(method, path, body=payload, headers={"Content-Type": "application/json"})
            response = conn.getresponse()
            return response.status, response.read()

    def events(self):
        directory = Path(self.folder) / "logs"
        if not directory.is_dir():
            return []
        return [json.loads(line) for path in sorted(directory.glob("events-*.jsonl"))
                for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]

    def test_error_responses_are_written_to_the_event_log(self):
        self.assertEqual(self.raw("GET", "/no-such-path")[0], 404)
        rows = self.events()
        self.assertTrue(rows, "a 404 should produce an event log entry")
        matched = [row for row in rows if row.get("status") == 404]
        self.assertTrue(matched)
        self.assertEqual(matched[0]["path"], "/no-such-path")
        self.assertEqual(matched[0]["method"], "GET")
        self.assertEqual(matched[0]["kind"], "response")

    def test_successful_requests_are_not_logged(self):
        self.assertEqual(self.raw("GET", "/health")[0], 200)
        # Closing the client socket can surface server-side as a dropped connection, which
        # handle_error records. Give that write a moment, then allow only that kind.
        time.sleep(0.5)
        rows = self.events()
        self.assertEqual([row["kind"] for row in rows if row["kind"] != "connection"], [], rows)

    def test_unsupported_method_is_logged(self):
        self.assertEqual(self.raw("PUT", "/health")[0], 501)
        rows = self.events()
        # The standard library answers 501 through send_error, which reaches log_error
        # rather than log_request, so the record carries the message instead of a status.
        self.assertTrue(any(row.get("status") == 501 or "501" in row.get("message", "") for row in rows), rows)
        self.assertTrue(any(row.get("path") == "/health" for row in rows), rows)


if __name__ == "__main__":
    unittest.main()
