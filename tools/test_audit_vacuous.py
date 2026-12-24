"""Tests for tools/audit_vacuous.py."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

import audit_vacuous  # noqa: E402


class AuditVacuousTest(unittest.TestCase):
    def write(self, name: str, body: str) -> Path:
        path = ROOT / "scratch" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(body, encoding="utf-8")
        self.addCleanup(path.unlink, missing_ok=True)
        return path

    def test_flags_threshold_above_cap(self):
        path = self.write(
            "Task" + "a" * 24 + ".lean",
            """import Mathlib

theorem Conjectures.Cuts.Taskaaaaaaaaaaaaaaaaaaaaaaaa :
    ∃ (x : ℕ), ∀ n ≥ x, n ≤ (10 : ℕ) ^ (12 : ℕ) → True := by
  refine ⟨(10 : ℕ) ^ (12 : ℕ) + 1, ?_⟩
  intro n hn hle
  omega
""",
        )
        findings = audit_vacuous.scan_file(path)
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0]["exponent"], "12")
        self.assertIn("refine", findings[0]["line"])

    def test_ignores_plain_threshold(self):
        path = self.write(
            "Task" + "b" * 24 + ".lean",
            """import Mathlib

theorem Conjectures.Cuts.Taskbbbbbbbbbbbbbbbbbbbbbbbb :
    ∃ (x : ℕ), ∀ n ≥ x, n ≤ 100 → True := by
  refine ⟨1, ?_⟩
  intro n hn hle
  trivial
""",
        )
        self.assertEqual(audit_vacuous.scan_file(path), [])

    def test_ignores_cap_without_matching_threshold(self):
        path = self.write(
            "Task" + "c" * 24 + ".lean",
            """import Mathlib

theorem Conjectures.Cuts.Taskcccccccccccccccccccccccc :
    ∃ (x : ℕ), ∀ n ≥ x, n ≤ (10 : ℕ) ^ (12 : ℕ) → True := by
  refine ⟨1, ?_⟩
  intro n hn hle
  trivial
""",
        )
        self.assertEqual(audit_vacuous.scan_file(path), [])


if __name__ == "__main__":
    unittest.main()
