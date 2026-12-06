"""Tests for tools/duplicate_scan.py (offline cross-module proof duplication)."""

from __future__ import annotations

import json
import os
import shutil
import sys
import unittest
import uuid
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

import duplicate_scan  # noqa: E402

# ``tempfile.mkdtemp`` creates its root with mode 0o700; on Windows the sandbox
# then refuses to create anything below it (WinError 5).  ``scratch/`` is
# gitignored by the repository, so fixtures live there and are cleaned up.
SCRATCH = ROOT / "scratch"


def scratch_directory(test: unittest.TestCase) -> Path:
    os.makedirs(SCRATCH, mode=0o777, exist_ok=True)
    path = SCRATCH / ("duplicate-scan-" + uuid.uuid4().hex[:8])
    os.makedirs(path, mode=0o777)
    test.addCleanup(shutil.rmtree, path, True)
    return path


def write_module(repo: Path, name: str, bodies: list[str]) -> None:
    """Write a Lean file whose declarations are ``lemma <name>_<i> : True := by <body>``."""
    target = repo / "lean" / "Conjectures" / f"{name}.lean"
    target.parent.mkdir(parents=True, exist_ok=True)
    chunks = ["import Mathlib", ""]
    for index, body in enumerate(bodies):
        chunks.append(f"lemma {name.lower()}_{index} : True := by")
        chunks.append(f"  {body}")
        chunks.append("")
    target.write_text("\n".join(chunks), encoding="utf-8")


class DuplicateScanTest(unittest.TestCase):
    def setUp(self):
        self.repo = scratch_directory(self)

    def test_detects_copied_development(self):
        shared = ["trivial", "exact True.intro", "constructor"]
        write_module(self.repo, "Parent", shared)
        write_module(self.repo, "Copy", shared + ["rfl"])
        write_module(self.repo, "Other", ["rfl", "simp", "omega"])

        modules = duplicate_scan.collect(self.repo, min_bytes=0)
        self.assertEqual(len(modules), 3)
        rows = duplicate_scan.shared_pairs(modules, min_shared=3)
        self.assertEqual(len(rows), 1)
        row = rows[0]
        self.assertEqual(row["shared"], 3)
        self.assertEqual(row["smaller"], "lean/Conjectures/Parent.lean")
        self.assertEqual(row["larger"], "lean/Conjectures/Copy.lean")
        self.assertAlmostEqual(row["containment"], 1.0)

    def test_ignores_distinct_modules(self):
        write_module(self.repo, "First", ["trivial", "exact True.intro", "constructor"])
        write_module(self.repo, "Second", ["rfl", "simp", "omega"])
        modules = duplicate_scan.collect(self.repo, min_bytes=0)
        self.assertEqual(duplicate_scan.shared_pairs(modules, min_shared=1), [])

    def test_min_bytes_filters_small_modules(self):
        write_module(self.repo, "Tiny", ["trivial"])
        modules = duplicate_scan.collect(self.repo, min_bytes=10 * 1024 * 1024)
        self.assertEqual(modules, {})

    def test_cli_writes_json(self):
        write_module(self.repo, "Parent", ["trivial", "exact True.intro", "constructor"])
        write_module(self.repo, "Copy", ["trivial", "exact True.intro", "constructor"])
        report = self.repo / "duplicates.json"
        exit_code = duplicate_scan.main([
            "--root", str(self.repo),
            "--min-kb", "0",
            "--min-shared", "3",
            "--json", str(report),
        ])
        self.assertEqual(exit_code, 0)
        payload = json.loads(report.read_text(encoding="utf-8"))
        self.assertEqual(payload["modules"], 2)
        self.assertEqual(len(payload["pairs"]), 1)
        self.assertEqual(payload["pairs"][0]["shared"], 3)

    def test_whitespace_only_edits_still_match(self):
        target = self.repo / "lean" / "Conjectures" / "Spaced.lean"
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(
            "import Mathlib\n\nlemma one : True := by\n  trivial\n\nlemma two : True := by\n  trivial\n",
            encoding="utf-8",
        )
        digests = duplicate_scan.declaration_digests(target)
        self.assertEqual(len(set(digests.values())), 1)

    def test_missing_source_reports_error(self):
        exit_code = duplicate_scan.main(["--root", str(self.repo)])
        self.assertEqual(exit_code, 2)


if __name__ == "__main__":
    unittest.main()
