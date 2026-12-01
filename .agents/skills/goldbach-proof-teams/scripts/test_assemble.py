import contextlib
import io
import json
import pathlib
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

from assemble import assemble, main, obligations, read_blocks  # noqa: E402
from validate_proof import (  # noqa: E402
    MAX_COMMUNITY_DEPS, ROOT, check_header, community_closure, load_guard, parse_axioms, restatement,
)

MODULE = "Conjectures.Cuts.Task0123456789abcdef01234567"
STATEMENT = "∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → x1 + x1 ≤ x1 * x1"
HEADER = f"theorem {MODULE} : ({STATEMENT}) := by"
IFACE = """-- BEGIN first
theorem first : True := by
  sorry
-- END first
-- BEGIN second
theorem second : True := by
  sorry
-- END second
"""


def quiet(func, *args):
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
        return func(*args)


class AssembleTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.work = pathlib.Path(self.tmp.name)
        (self.work / "dev").mkdir()
        (self.work / "parts").mkdir()
        (self.work / "project.json").write_text(json.dumps({
            "module": MODULE, "imports": ["Mathlib", "Main"], "statement_file": "statement.txt",
            "prelude": ["dev/P0.lean"], "interface": "dev/P1.lean", "main": ["dev/P2.lean"],
            "final": "dev/P3.lean"}), encoding="utf-8")
        (self.work / "statement.txt").write_text(STATEMENT + "\n", encoding="utf-8")
        (self.work / "dev/P0.lean").write_text("def base : Nat := 0\n", encoding="utf-8")
        (self.work / "dev/P1.lean").write_text(IFACE, encoding="utf-8")
        (self.work / "dev/P2.lean").write_text("theorem glue : True := trivial\n", encoding="utf-8")
        (self.work / "dev/P3.lean").write_text("  exact fun n hn => Nat.le_refl _\n", encoding="utf-8")

    def tearDown(self):
        self.tmp.cleanup()

    def part(self, name, text):
        (self.work / f"parts/{name}.part.lean").write_text(text, encoding="utf-8")

    def test_skeleton_keeps_placeholders_and_builds_the_frozen_header(self):
        text, stubs, stale = assemble(self.work, {})
        self.assertEqual((stubs, stale), (["first", "second"], []))
        self.assertTrue(text.startswith("import Mathlib\nimport Main\n\ndef base"))
        self.assertIn("\n" + HEADER + "\n  exact fun n hn => Nat.le_refl _\n", text)
        self.assertNotIn("-- BEGIN", text)
        self.assertLess(text.index("theorem first"), text.index("theorem second"))
        self.assertLess(text.index("theorem second"), text.index("theorem glue"))

    def test_command_line_part_wins_over_integrated_part(self):
        self.part("first", "theorem first : True := trivial\n")
        mine = self.work / "mine.lean"
        mine.write_text("theorem first : True := by trivial\n", encoding="utf-8")
        text, stubs, stale = assemble(self.work, {})
        self.assertEqual((stubs, stale), (["second"], []))
        self.assertIn("theorem first : True := trivial\n", text)
        text, stubs, stale = assemble(self.work, {"first": str(mine)})
        self.assertIn("theorem first : True := by trivial\n", text)
        self.assertEqual(stale, [])

    def test_upto_stops_before_main_and_final(self):
        text, stubs, _ = assemble(self.work, {}, upto="first")
        self.assertEqual(stubs, ["first"])
        self.assertNotIn("theorem second", text)
        self.assertNotIn("theorem glue", text)
        self.assertNotIn(MODULE, text)

    def test_axioms_line_and_header_file(self):
        (self.work / "header.txt").write_text(f"theorem {MODULE} :\n    {STATEMENT} := by\n", encoding="utf-8")
        cfg = json.loads((self.work / "project.json").read_text(encoding="utf-8"))
        cfg["header_file"] = "header.txt"
        (self.work / "project.json").write_text(json.dumps(cfg), encoding="utf-8")
        text, _, _ = assemble(self.work, {}, axioms=True)
        self.assertIn(f"theorem {MODULE} :\n    {STATEMENT} := by\n  exact", text)
        self.assertTrue(text.endswith(f"#print axioms {MODULE}\n"))

    def test_strict_fails_until_every_block_is_proved(self):
        out = str(self.work / "Out.lean")
        self.assertEqual(quiet(main, ["--project", str(self.work), out, "--strict"]), 1)
        for name in ("first", "second"):
            self.part(name, f"theorem {name} : True := trivial\n")
        self.assertEqual(quiet(main, ["--project", str(self.work), out, "--strict"]), 0)

    def test_strict_cannot_be_combined_with_upto(self):
        out = str(self.work / "Out.lean")
        with self.assertRaises(SystemExit):
            quiet(main, ["--project", str(self.work), out, "--strict", "--upto", "first"])

    def test_old_part_is_reported_after_the_interface_changes(self):
        for name in ("first", "second"):
            self.part(name, f"theorem {name} : True := trivial\n")
        out = str(self.work / "Out.lean")
        self.assertEqual(quiet(main, ["--project", str(self.work), out, "--strict"]), 0)
        iface = (self.work / "dev/P1.lean").read_text(encoding="utf-8")
        (self.work / "dev/P1.lean").write_text(iface.replace("first : True", "first : 0 = 0"), encoding="utf-8")
        _, stubs, stale = assemble(self.work, {})
        self.assertEqual((stubs, stale), ([], ["first:first"]))
        self.assertEqual(quiet(main, ["--project", str(self.work), out, "--strict"]), 1)
        self.part("first", "theorem first :\n    0 = 0 := rfl\n")
        self.assertEqual(quiet(main, ["--project", str(self.work), out, "--strict"]), 0)

    def test_obligations_are_the_placeholder_theorems_only(self):
        block = ("namespace N\n"
                 "theorem done : True := by\n  have h := trivial\n  exact h\n"
                 "private theorem open_one (n : ℕ) :\n    n = n := by\n  sorry\n"
                 "lemma open_two : 1 = 1 := sorry\n"
                 "end N\n")
        self.assertEqual(obligations(block), [
            ("open_one", "private theorem open_one (n : ℕ) : n = n :="),
            ("open_two", "lemma open_two : 1 = 1 :="),
        ])

    def test_unknown_and_malformed_blocks_are_refused(self):
        with self.assertRaises(SystemExit):
            assemble(self.work, {"third": "x.lean"})
        with self.assertRaises(SystemExit):
            read_blocks("-- BEGIN a\ntheorem a : True := trivial\n")
        with self.assertRaises(SystemExit):
            read_blocks(IFACE + IFACE)


class HeaderTests(unittest.TestCase):
    def check(self, text):
        return quiet(check_header, text, MODULE, HEADER)

    def test_exact_header_once(self):
        self.assertTrue(self.check(f"import Mathlib\n\n{HEADER}\n  intro n hn\n  omega\n"))

    def test_changed_statement_or_second_declaration_fails(self):
        weaker = HEADER.replace("(2 : ℕ)", "(3 : ℕ)")
        self.assertFalse(self.check(f"import Mathlib\n\n{weaker}\n  omega\n"))
        self.assertFalse(self.check(f"{HEADER}\n  omega\ntheorem {MODULE} : True := trivial\n"))
        self.assertFalse(self.check(f"{HEADER}\n  omega\n{HEADER}\n  omega\n"))

    def test_longer_names_are_other_declarations(self):
        text = f"theorem {MODULE}_aux : True := trivial\n{HEADER}\n  omega\n"
        self.assertTrue(self.check(text))

    def test_restatement_closes_the_frozen_type_with_the_theorem(self):
        self.assertEqual(restatement(HEADER, MODULE), f"example : ({STATEMENT}) := {MODULE}")
        self.assertIsNone(restatement(f"lemma {MODULE} : True := by", MODULE))


class AxiomTests(unittest.TestCase):
    def test_reports_with_and_without_axioms(self):
        with_axioms = f"'{MODULE}' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n"
        self.assertEqual(parse_axioms(with_axioms, MODULE), {"propext", "Classical.choice", "Quot.sound"})
        self.assertEqual(parse_axioms(f"'{MODULE}' does not depend on any axioms\n", MODULE), set())

    def test_a_report_for_another_declaration_does_not_count(self):
        self.assertIsNone(parse_axioms("'Other' does not depend on any axioms\n", MODULE))
        self.assertIsNone(parse_axioms("", MODULE))


class ClosureTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.lean = pathlib.Path(self.tmp.name)
        (self.lean / "Conjectures" / "Goldbach").mkdir(parents=True)

    def tearDown(self):
        self.tmp.cleanup()

    def module(self, index, imports):
        text = "".join(f"import {m}\n" for m in imports) + "\ntheorem t : True := trivial\n"
        (self.lean / "Conjectures" / "Goldbach" / f"M{index}.lean").write_text(text, encoding="utf-8")
        return f"Conjectures.Goldbach.M{index}"

    def chain(self, length):
        names = []
        for index in range(length):
            names.append(self.module(index, ["Mathlib"] + names[-1:]))
        return names

    def proof(self, imports):
        path = self.lean / "Proof.lean"
        path.write_text("".join(f"import {m}\n" for m in imports) + "\ntheorem p : True := trivial\n",
                        encoding="utf-8")
        return path

    def test_chain_at_and_over_the_limit(self):
        names = self.chain(MAX_COMMUNITY_DEPS + 1)
        seen, missing = community_closure(self.proof(["Mathlib", "Main", names[MAX_COMMUNITY_DEPS - 1]]), self.lean)
        self.assertEqual((len(seen), missing), (MAX_COMMUNITY_DEPS, set()))
        seen, _ = community_closure(self.proof([names[MAX_COMMUNITY_DEPS]]), self.lean)
        self.assertEqual(len(seen), MAX_COMMUNITY_DEPS + 1)

    def test_shared_dependencies_count_once_and_other_packages_do_not_count(self):
        base = self.module(0, ["Mathlib"])
        left = self.module(1, [base, "Main"])
        right = self.module(2, [base, "Lib.Speed"])
        seen, _ = community_closure(self.proof(["Mathlib", left, right]), self.lean)
        self.assertEqual(seen, {base, left, right})

    def test_module_without_source_is_counted_and_reported(self):
        known = self.module(0, ["Conjectures.Goldbach.Absent"])
        seen, missing = community_closure(self.proof([known]), self.lean)
        self.assertEqual(seen, {known, "Conjectures.Goldbach.Absent"})
        self.assertEqual(missing, {"Conjectures.Goldbach.Absent"})

    def test_header_ends_at_the_first_other_line(self):
        late = self.module(0, ["Mathlib"])
        path = self.lean / "Proof.lean"
        path.write_text(f"import Mathlib\n\n-- a comment ends the header\nimport {late}\n", encoding="utf-8")
        self.assertEqual(community_closure(path, self.lean), (set(), set()))


class GuardTests(unittest.TestCase):
    def test_guard_refuses_the_axioms_line_and_task_imports_can_be_allowed(self):
        guard = load_guard()
        gap = {"imports": [], "module": MODULE}
        plain = "import Mathlib\n\ntheorem t : True := trivial\n"
        guard.local_check_proof(plain.encode(), gap, ROOT)
        with self.assertRaises(SystemExit):
            guard.local_check_proof((plain + f"\n#print axioms {MODULE}\n").encode(), gap, ROOT)
        extra = "import Mathlib\nimport ResearchSupport.GRH\n\ntheorem t : True := trivial\n"
        with self.assertRaises(SystemExit):
            guard.local_check_proof(extra.encode(), gap, ROOT)
        guard.local_check_proof(extra.encode(), {**gap, "imports": ["ResearchSupport.GRH"]}, ROOT)


if __name__ == "__main__":
    unittest.main()
