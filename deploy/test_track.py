"""Run with python -m unittest deploy.test_track -v (Python 3.11+ and OpenSSL)."""

import json
import os
import sqlite3
import subprocess
import sys
import unittest
from contextlib import closing
from datetime import datetime, timedelta, timezone
from http.client import HTTPSConnection

from deploy.test_desk_scale import DeskServerTestCase


class LinkClickTrackingTest(DeskServerTestCase):
    def raw(self, method, path, payload=None):
        with closing(HTTPSConnection("127.0.0.1", self.port, timeout=45, context=self.context)) as conn:
            conn.request(method, path, body=payload, headers={"Content-Type": "application/json"})
            response = conn.getresponse()
            body = response.read()
            return response.status, dict(response.getheaders()), body

    def clicks(self):
        return self.request("/api/track")["clicks"]

    def restart_server(self):
        self.stop_server()
        launcher = """
from server import Server, Handler

class FixtureHandler(Handler):
    def log_request(self, *args):
        pass

with Server(('127.0.0.1', 0), FixtureHandler) as server:
    print(server.server_port, flush=True)
    server.serve_forever()
"""
        self.server = subprocess.Popen(
            [sys.executable, "-B", "-c", launcher], cwd=self.folder,
            env={**os.environ, "CREDENTIALS_DIRECTORY": str(self.folder), "STATE_DIRECTORY": str(self.folder)},
            stdout=subprocess.PIPE, text=True,
        )
        self.port = int(self.server.stdout.readline())

    def test_initial_counts_are_zero_and_never_cached(self):
        status, headers, body = self.raw("GET", "/api/track")
        self.assertEqual(status, 200)
        self.assertEqual(headers.get("Cache-Control"), "no-store")
        clicks = json.loads(body)["clicks"]
        self.assertIn("zhihu-question", clicks)
        self.assertEqual(set(clicks.values()), {0})

    def test_valid_key_accumulates(self):
        self.assertEqual(self.request("/api/track", {"key": "zhihu-question"}), {"ok": True})
        self.assertEqual(self.clicks()["zhihu-question"], 1)
        for _ in range(2):
            self.assertEqual(self.request("/api/track", {"key": "zhihu-question"}), {"ok": True})
        self.assertEqual(self.clicks()["zhihu-question"], 3)

    def test_week_of_daily_behavior_and_existing_lifetime_counts(self):
        keys = {"zhihu-question", "verification-link", "task-dialog-open", "ranking-dimension-change",
                "hero-prompt-copy", "ranking-prompt-copy", "participation-prompt-copy",
                "task-prompt-copy", "github-auth-command-copy"}
        today = datetime.now(timezone(timedelta(hours=8))).date()
        yesterday = (today - timedelta(days=1)).isoformat()
        with closing(sqlite3.connect(self.folder / "link-clicks.sqlite3")) as conn, conn:
            conn.execute("INSERT INTO link_clicks VALUES ('zhihu-question', 12)")
            conn.execute("INSERT INTO daily_clicks VALUES (?, 'zhihu-question', 2)", (yesterday,))
        for key in keys:
            self.request("/api/track", {"key": key})
        daily = self.request("/api/track?view=daily")
        self.assertEqual(daily["timezone"], "UTC+08:00")
        self.assertEqual(list(daily["days"]), [(today - timedelta(days=i)).isoformat() for i in range(6, -1, -1)])
        self.assertEqual(daily["days"][today.isoformat()], dict.fromkeys(keys, 1))
        self.assertEqual(daily["days"][yesterday], {**dict.fromkeys(keys, 0), "zhihu-question": 2})
        self.assertEqual(self.clicks(), {**dict.fromkeys(keys, 1), "zhihu-question": 13})

    def test_unknown_or_malformed_keys_are_rejected(self):
        before = self.clicks()
        for body in ({"key": "other"}, {}, {"key": 5}, {"key": ["zhihu-question"]}, {"key": None}):
            self.request("/api/track", body, expected=400)
        self.assertEqual(self.clicks(), before)

    def test_non_json_body_is_rejected(self):
        before = self.clicks()
        for payload in (b"", b"not json", b'["zhihu-question"]', b'"zhihu-question"', b"null", b"7"):
            status, _, _ = self.raw("POST", "/api/track", payload)
            self.assertEqual(status, 400, payload)
        self.assertEqual(self.clicks(), before)

    def test_oversized_body_is_rejected(self):
        before = self.clicks()
        payload = json.dumps({"key": "zhihu-question", "pad": "x" * 1100}).encode()
        self.assertGreater(len(payload), 1024)
        status, _, _ = self.raw("POST", "/api/track", payload)
        self.assertEqual(status, 413)
        self.assertEqual(self.clicks(), before)

    def test_counts_survive_a_restart(self):
        for _ in range(3):
            self.request("/api/track", {"key": "zhihu-question"})
        self.assertEqual(self.clicks()["zhihu-question"], 3)
        self.restart_server()
        self.assertEqual(self.clicks()["zhihu-question"], 3)
        with closing(sqlite3.connect(self.folder / "link-clicks.sqlite3")) as conn:
            self.assertEqual([row[1] for row in conn.execute("PRAGMA table_info(link_clicks)")], ["key", "total"])
            self.assertEqual(conn.execute("SELECT key, total FROM link_clicks").fetchall(), [("zhihu-question", 3)])
            self.assertEqual(conn.execute("PRAGMA journal_mode").fetchone()[0], "wal")


if __name__ == "__main__":
    unittest.main()
