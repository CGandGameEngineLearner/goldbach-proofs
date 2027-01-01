"""Offline contract checks for the published snapshot and its exports."""
import csv
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import atlas


class AtlasTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = atlas.load_snapshot()

    def test_snapshot_and_plans(self):
        report = atlas.verify(self.data)
        self.assertEqual(report["plans"], 27)
        self.assertEqual(report["strict_roots"], 250)
        with (atlas.SNAPSHOT.parent / "replay-compat.csv").open(encoding="utf8") as stream:
            rows = list(csv.DictReader(stream))
        self.assertEqual(len({r["mid"] for r in rows}), 65)
        self.assertEqual(sum(int(r["replay_bytes"]) for r in rows), 32024192)
        for row in rows:
            module = dict(zip(self.data["fields"], self.data["mods"][int(row["mid"])]))
            self.assertIsNone(module["wire"])
            self.assertEqual(module["module"], row["module"])
            self.assertEqual(module["replay"], int(row["replay_bytes"]))

    def test_failure_before_writing(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "incorrect.csv"
            path.write_text(",".join(atlas.RANK_HEADER) + "\n", encoding="utf8")
            output = Path(tmp) / "result"
            with self.assertRaisesRegex(ValueError, "differs"):
                atlas.export(self.data, output, path)
            self.assertFalse(output.exists())
            with patch.object(atlas, "SNAPSHOT", path):
                with self.assertRaisesRegex(ValueError, "SHA-256"):
                    atlas.render(output)
            self.assertFalse(output.exists())

    def test_preserve_existing_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(FileExistsError):
                atlas.export(self.data, Path(tmp))
            path = Path(tmp) / "page.html"
            path.write_bytes(b"existing")
            with self.assertRaises(FileExistsError):
                atlas.render(path)
            self.assertEqual(path.read_bytes(), b"existing")

    def test_csv_for_spreadsheet(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "quoted.csv"
            atlas.write_csv(path, ["text", "bytes"], [[" =1+1", 0], ["@name", None]])
            with path.open(encoding="utf-8-sig", newline="") as stream:
                self.assertEqual(list(csv.reader(stream))[1:], [["' =1+1", "0"], ["'@name", ""]])

    def test_direct_and_shared_prerequisites(self):
        modules = [None, [[2, 3]], [[3]], [[]]]
        self.assertEqual(atlas.closure(modules, 1), {1, 2, 3})
        self.assertEqual(atlas.closure(modules, 3), {3})


if __name__ == "__main__":
    unittest.main()
