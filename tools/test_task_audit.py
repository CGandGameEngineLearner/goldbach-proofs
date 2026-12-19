"""Tests for tools/task_audit.py (offline statement recovery and cut audit)."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import unittest
import unittest.mock
import uuid
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

import task_audit  # noqa: E402

# ``tempfile.mkdtemp`` creates its root with mode 0o700; on Windows the sandbox
# then refuses to create anything below it (WinError 5), which the skill
# fixtures already work around with os.makedirs(mode=0o777).  ``scratch/`` is
# gitignored by the repository, so fixtures live there and are cleaned up.
SCRATCH = ROOT / "scratch"


def scratch_directory(test: unittest.TestCase) -> Path:
    os.makedirs(SCRATCH, mode=0o777, exist_ok=True)
    path = SCRATCH / ("task-audit-" + uuid.uuid4().hex[:8])
    os.makedirs(path, mode=0o777)
    test.addCleanup(shutil.rmtree, path, True)
    return path


# Pinned regression: the desk hashes ``problem + "\\n" + statement`` and the
# merged cut files let us rebuild exactly that string.
PINNED_STATEMENT = "∀ (n : ℕ), 0 < n → n ≤ n + 1"
PINNED_ID = "L-goldbach-cut-b179a0efc64b3a9263c0d3ec"

PARENT = "∀ (x : ℝ), 0 < x → x ≤ 1 → x < x + 1"


class Fixture:
    """A temporary checkout with a ``lean/Conjectures/Cuts`` directory."""

    def __init__(self, test: unittest.TestCase):
        self.repo = scratch_directory(test)
        self.cuts = self.repo / "lean" / "Conjectures" / "Cuts"
        self.cuts.mkdir(parents=True)

    def write(self, name: str, body: str):
        (self.cuts / name).write_text(body, encoding="utf-8")

    def cut(self, key: str, hypotheses, conclusion: str, name: str = "cut_test"):
        """Write a cut file with ``(h₁ : …) … : (conclusion) := by exact h₁``."""
        binders = " ".join(f"(h{i} : {text})" for i, text in enumerate(hypotheses, 1))
        self.write(f"Cut{key}.lean",
                   f"theorem {name} {binders} : ({conclusion}) := by\n  exact h1\n")


class TaskIdTest(unittest.TestCase):
    def test_matches_desk_formula(self):
        self.assertEqual(task_audit.task_id("goldbach", PINNED_STATEMENT), PINNED_ID)

    def test_problem_slug_changes_the_id(self):
        self.assertNotEqual(task_audit.task_id("goldbach", PINNED_STATEMENT),
                            task_audit.task_id("square-packing", PINNED_STATEMENT))


class StatementRecoveryTest(unittest.TestCase):
    def test_recovers_registered_task_between_helpers(self):
        fixture = Fixture(self)
        stem = "Task" + PINNED_ID.rsplit("-", 1)[1]
        name = f"Conjectures.Cuts.{stem}"
        fixture.write(f"{stem}.lean",
                      f"theorem {name}_helper (n : ℕ) : n ≤ n + 1 := by omega\n"
                      f"theorem {name} : ({PINNED_STATEMENT}) :=\n"
                      f"  fun n _ => {name}_helper n\n"
                      "theorem trailing : True := by trivial\n")
        index = task_audit.build_index(fixture.repo)
        self.assertEqual(set(index), {PINNED_ID})
        self.assertEqual(index[PINNED_ID]["theorem"], name)
        self.assertEqual(index[PINNED_ID]["statement"], PINNED_STATEMENT)

    def test_recovers_short_task_name_with_local_definition(self):
        fixture = Fixture(self)
        statement = "let n : ℕ := (let k : ℕ := 1; k); n = n"
        ident = task_audit.task_id("goldbach", statement)
        stem = "Task" + ident.rsplit("-", 1)[1]
        fixture.write(f"{stem}.lean",
                      "theorem helper : True := by trivial\n"
                      "namespace Conjectures.Cuts\n"
                      f"theorem {stem} : {statement} := rfl\n"
                      "end Conjectures.Cuts\n")
        index = task_audit.build_index(fixture.repo)
        self.assertEqual(set(index), {ident})
        self.assertEqual(index[ident]["theorem"], stem)
        self.assertEqual(index[ident]["statement"], statement)

    def test_unwrapped_let_instance_conclusion(self):
        statement = "letI := Classical.propDecidable\n    let n : Nat := 1\n    n = n"
        text = f"theorem cut_test :\n    {statement} := by rfl\n"
        self.assertEqual(task_audit.parse_theorem(text, "CutTest"), ("cut_test", [], statement))

    def test_keyword_like_identifiers_preserve_registered_statements(self):
        fixture = Fixture(self)
        cases = (
            ("Support.have → Support.have", "def Support.have : Prop := True\n", "fun h => h"),
            ("∀ have' : Prop, have' → have'", "", "fun _ h => h"),
            ("∀ letI' : Prop, letI' → letI'", "", "fun _ h => h"),
            ("∀ letI! have? have₁ : Prop, letI! → have? → have₁ → have₁", "",
             "fun _ _ _ _ _ h => h"),
            ("∀ «x := ) have» : Prop, «x := ) have» → «x := ) have»", "", "fun _ h => h"),
        )
        for statement, prelude, proof in cases:
            ident = task_audit.task_id("goldbach", statement)
            stem = "Task" + ident.rsplit("-", 1)[1]
            fixture.write(f"{stem}.lean",
                          f"{prelude}theorem Conjectures.Cuts.{stem} : {statement} := {proof}\n")
        index = task_audit.build_index(fixture.repo)
        for statement, _, _ in cases:
            with self.subTest(statement=statement):
                ident = task_audit.task_id("goldbach", statement)
                self.assertIn(ident, index)
                self.assertEqual(index[ident]["statement"], statement)
                self.assertEqual(index[ident]["label"], "raw")

    def test_escaped_names_preserve_their_source_spelling(self):
        prop = "«P ) /- have»"
        name = "«example cut»"
        text = f"def {prop} : Prop := True\ntheorem {name} (h : {prop}) : ({prop}) := h\n"
        self.assertEqual(task_audit.parse_theorem(text, "CutTest"), (name, [f"h : {prop}"], prop))

    def test_quoted_namespace_components_keep_their_identity(self):
        for namespace, name, expected in [
            ("«Aux»", "Conjectures.Cuts.TaskTest", None),
            ("«Conjectures.Cuts»", "TaskTest", None),
            ("«Conjectures».Cuts", "«TaskTest»", ("«TaskTest»", [], "True")),
        ]:
            with self.subTest(namespace=namespace):
                text = f"namespace {namespace}\ntheorem {name} : True := True.intro\nend {namespace}\n"
                self.assertEqual(task_audit.parse_theorem(text, "TaskTest"), expected)

    def test_unwrapped_local_bindings_with_named_and_function_forms(self):
        statement = ("have n : Nat := 0\n"
                     "    let f (x : Nat) := x + n\n"
                     "    letI inst : Inhabited Nat := ⟨f 1⟩\n"
                     "    haveI := inst\n"
                     "    haveI : Inhabited Nat := ⟨0⟩; True")
        text = f"theorem cut_test :\n    {statement} := True.intro\n"
        self.assertEqual(task_audit.parse_theorem(text, "CutTest"), ("cut_test", [], statement))

    def test_mutual_end_keeps_the_enclosing_namespace(self):
        text = ("namespace Conjectures.Cuts\nmutual\n  def marker : Nat := 0\nend\n"
                "theorem TaskTest : True := by trivial\nend Conjectures.Cuts\n")
        self.assertEqual(task_audit.parse_theorem(text, "TaskTest"), ("TaskTest", [], "True"))

    def test_character_literal_before_handwritten_cut(self):
        text = ("def quoteChar : Char := '\"'\n"
                "theorem cut_test (h1 : True) (h2 : True) : True := by exact h1\n"
                "-- A double quote is \".\n")
        self.assertEqual(task_audit.parse_theorem(text, "CutTest"),
                         ("cut_test", ["h1 : True", "h2 : True"], "True"))

    def test_task_name_resolves_in_its_namespace(self):
        stem = "Task" + PINNED_ID.rsplit("-", 1)[1]
        full = f"Conjectures.Cuts.{stem}"
        decoy = f"namespace Aux\ntheorem {full} : True := by trivial\nend Aux\n"
        cases = [
            ("namespace Conjectures.Cuts\nsection Demo\nend Demo\n"
             "section Nested.Demo\nend Nested.Demo\nend Cuts\n",
             f"Cuts.{stem}", "end Conjectures\n"),
            ("namespace Conjectures.Cuts\n", stem, "end Conjectures.Cuts\n" + decoy),
            ("namespace Aux\n", f"_root_.{full}", "end Aux\n"),
        ]
        for before, name, after in cases:
            with self.subTest(name=name):
                text = before + f"theorem {name} : {PINNED_STATEMENT} := by omega\n" + after
                self.assertEqual(task_audit.parse_theorem(text, stem), (name, [], PINNED_STATEMENT))

    def test_commented_declaration_preserves_registered_statement(self):
        name = "Conjectures.Cuts.TaskTest"
        statement = "1 /- frozen text: := ) -/ = 1"
        text = ("def marker := \"/-\" -- /-\n"
                f"theorem {name} : ({statement}) := by rfl\n"
                f"/- /- nested -/\ntheorem {name} : False := by trivial\n-/\n")
        self.assertEqual(task_audit.parse_theorem(text, "TaskTest"), (name, [], statement))

    def test_namespace_path_on_next_line(self):
        fixture = Fixture(self)
        stem = "Task" + PINNED_ID.rsplit("-", 1)[1]
        for before, after in [("section\n", "end\n"), ("section\nend\n", ""), ("mutual\n", "end\n")]:
            with self.subTest(before=before):
                fixture.write(f"{stem}.lean", "namespace -- the name follows\n  Conjectures.Cuts\n"
                              f"{before}theorem {stem} : {PINNED_STATEMENT} := by omega\n"
                              f"{after}end Conjectures.Cuts\n")
                index = task_audit.build_index(fixture.repo)
                self.assertIn(PINNED_ID, index)
                self.assertEqual(index[PINNED_ID]["statement"], PINNED_STATEMENT)
                self.assertEqual(index[PINNED_ID]["theorem"], stem)

    def test_local_equations_preserve_cut_premises_and_conclusion(self):
        fixture = Fixture(self)
        child = "∀ (x1 x2 : ℕ), x1 ≤ x2 → x1 ≤ x2"
        child_id = "L-goldbach-cut-9ffeffe79e822b28904c78d9"
        conclusion = ("let n : match true with | true => Nat | false => Nat := 0\n"
                      "    let pow2 : Nat → Nat\n"
                      "      | 0 => 1\n"
                      "      | k + 1 => 2 ^ (k + 1)\n"
                      "    pow2 n = 1")
        fixture.write("CutTest.lean", f"theorem cut_test (hMain : True) (hLe : {child}) :\n"
                      f"    {conclusion} := rfl\n")
        index = task_audit.build_index(fixture.repo)
        self.assertIn(child_id, index)
        self.assertEqual(index[child_id]["statement"], child)
        parent_id = task_audit.task_id("goldbach", conclusion)
        self.assertIn(parent_id, index)
        self.assertEqual(index[parent_id]["statement"], conclusion)

    def test_assigned_local_binding_with_bars_in_its_type(self):
        statement = "let n : |Nat| := 0; n = 0"
        text = ('local notation:max "|" x "|" => x\n'
                f"theorem withBars : {statement} := rfl\n")
        self.assertEqual(task_audit.parse_theorem(text), ("withBars", [], statement))

    def test_multiline_end_closes_only_the_named_scopes(self):
        text = ("namespace\n  Outer.Inner\nend\n  Outer.Inner\n"
                "namespace Conjectures.Cuts\nsection Demo\n  section\n  end\n"
                "    theorem TaskTest : True := True.intro\n"
                "end Demo\nend Conjectures.Cuts\n")
        self.assertEqual(task_audit.parse_theorem(text, "TaskTest"), ("TaskTest", [], "True"))
        nested = ("namespace Conjectures.Cuts.Inner\nend\n  Inner\n"
                  "section\n  Demo.Inner\nend\n  Demo.Inner\n"
                  "theorem TaskTest : True := True.intro\nend Conjectures.Cuts\n")
        self.assertEqual(task_audit.parse_theorem(nested, "TaskTest"), ("TaskTest", [], "True"))

    def test_do_binding_preserves_cut_premises_and_conclusion(self):
        fixture = Fixture(self)
        statement = ("let n : Nat := by exact 0\n"
                     "    let add (k : Nat) := Id.run do\n"
                     "      let b : Nat ← pure 2\n"
                     "      pure (b + k)\n"
                     "    add n = 2")
        for binding in (" ← pure 2", " <- pure 2", "<-(pure 2)", "<-pure 2"):
            with self.subTest(binding=binding):
                conclusion = statement.replace(" ← pure 2", binding)
                fixture.write("CutTest.lean", f"theorem cut_test (h : {PINNED_STATEMENT}) :\n    {conclusion} := rfl\n")
                index = task_audit.build_index(fixture.repo)
                ident = task_audit.task_id("goldbach", conclusion)
                self.assertTrue({PINNED_ID, ident} <= index.keys())
                self.assertEqual(index[PINNED_ID]["statement"], PINNED_STATEMENT)
                self.assertEqual(index[ident]["statement"], conclusion)

    def test_keeps_explicit_premises_when_proof_separator_is_unrecognized(self):
        fixture = Fixture(self)
        stem = "CutTest"
        for helper in ("def unrelated : Bool := true", "private theorem unrelated : True := True.intro"):
            with self.subTest(helper=helper):
                text = (f"theorem Conjectures.Cuts.{stem} (h : {PINNED_STATEMENT}) : Bool → True\n"
                        "  | true => True.intro\n  | false => True.intro\n"
                        f"{helper}\nnamespace Alternate\n"
                        f"theorem Conjectures.Cuts.{stem} : True := True.intro\nend Alternate\n")
                fixture.write(f"{stem}.lean", text)
                findings, index = task_audit.analyze_cuts(fixture.repo)
                self.assertEqual(findings, [])
                self.assertEqual(set(index), {PINNED_ID})
                self.assertEqual(index[PINNED_ID]["theorem"], f"Conjectures.Cuts.{stem}")
                self.assertIsNone(task_audit.parse_theorem(text, stem))

    def test_task_without_its_registered_declaration_is_skipped(self):
        fixture = Fixture(self)
        stem = "Task" + PINNED_ID.rsplit("-", 1)[1]
        fixture.write(f"{stem}.lean",
                      f"theorem Other.{stem} : ({PINNED_STATEMENT}) := by omega\n")
        self.assertEqual(task_audit.build_index(fixture.repo), {})

    def test_recovers_premise_from_cut_hypothesis(self):
        fixture = Fixture(self)
        fixture.cut(PINNED_ID[len("L-goldbach-cut-"):], [PINNED_STATEMENT], PARENT)
        index = task_audit.build_index(fixture.repo)
        self.assertIn(PINNED_ID, index)
        self.assertEqual(index[PINNED_ID]["kind"], "premise")
        self.assertEqual(index[PINNED_ID]["file"], "Cutb179a0efc64b3a9263c0d3ec.lean")

    def test_recovers_parent_from_cut_conclusion(self):
        fixture = Fixture(self)
        key = task_audit.task_id("goldbach", PARENT)[len("L-goldbach-cut-"):]
        fixture.cut(key, [PINNED_STATEMENT], PARENT)
        index = task_audit.build_index(fixture.repo)
        self.assertIn(task_audit.task_id("goldbach", PARENT), index)
        self.assertEqual(index[task_audit.task_id("goldbach", PARENT)]["kind"], "cut")

    def test_recovers_across_line_breaks_and_indentation(self):
        fixture = Fixture(self)
        key = "a" * 24
        fixture.write(f"Cut{key}.lean",
                      "theorem t (h₁ : ∀ (n : ℕ),\n    0 < n →\n    n ≤ n + 1) : "
                      f"({PARENT}) := by\n  exact h₁\n")
        index = task_audit.build_index(fixture.repo)
        self.assertIn(PINNED_ID, index, "collapsed whitespace must match the desk statement")

    def test_reads_desk_tasks_json_and_plain_lines(self):
        directory = scratch_directory(self)
        payload = directory / "pool.json"
        payload.write_text(json.dumps({"tasks": [{"id": PINNED_ID}, {"id": "L-x"}]}),
                           encoding="utf-8")
        self.assertEqual(task_audit._read_ids(payload), [PINNED_ID, "L-x"])
        lines = directory / "ids.txt"
        lines.write_text(f"{PINNED_ID}\n\n  L-y  \n", encoding="utf-8")
        self.assertEqual(task_audit._read_ids(lines), [PINNED_ID, "L-y"])


class TelescopeTest(unittest.TestCase):
    def test_guards_and_body(self):
        guards, body = task_audit.telescope(PARENT)
        self.assertEqual(body, "x < x + 1")
        self.assertEqual(guards, ["∀ (x : ℝ)", "0 < x", "x ≤ 1"])

    def test_nested_arrow_stays_inside_guard(self):
        guards, body = task_audit.telescope("∀ (x : ℝ), (0 < x → x < 1) → x < 2")
        self.assertEqual(body, "x < 2")
        self.assertEqual(guards, ["∀ (x : ℝ)", "(0 < x → x < 1)"])


class DegenerateCutTest(unittest.TestCase):
    def findings(self, hypotheses, conclusion=PARENT):
        fixture = Fixture(self)
        fixture.cut("b" * 24, hypotheses, conclusion)
        findings, _ = task_audit.analyze_cuts(fixture.repo)
        return findings

    def test_cut_with_helpers_uses_registered_premises(self):
        fixture = Fixture(self)
        stem = "Cut" + "a" * 24
        name = f"Conjectures.Cuts.{stem}"
        fixture.write(f"{stem}.lean",
                      "theorem helper : True := by trivial\n"
                      f"theorem {name} (h : {PARENT}) : ({PARENT}) := h\n")
        findings, index = task_audit.analyze_cuts(fixture.repo)
        self.assertEqual([(item["kind"], item["theorem"]) for item in findings],
                         [(task_audit.RESTATES, name)])
        self.assertEqual(index[task_audit.task_id("goldbach", PARENT)]["theorem"], name)

    def test_commented_example_in_handwritten_cut(self):
        fixture = Fixture(self)
        fixture.write("CutTest.lean", f"theorem cut_test (h1 : {PARENT}) (h2 : {PARENT}) : "
                      f"({PARENT}) := by exact h1\n/-\ntheorem example : True := by trivial\n-/\n")
        findings, _ = task_audit.analyze_cuts(fixture.repo)
        self.assertEqual([item["kind"] for item in findings],
                         [task_audit.RESTATES, task_audit.RESTATES, task_audit.DUPLICATE])
        self.assertEqual(findings[-1]["positions"], [1, 2])

    def test_restated_parent_is_flagged(self):
        findings = self.findings([PARENT])
        self.assertEqual([item["kind"] for item in findings], [task_audit.RESTATES])

    def test_dropped_guard_is_flagged_as_implies_parent(self):
        weaker = "∀ (x : ℝ), 0 < x → x < x + 1"
        findings = self.findings([weaker, "∀ (x : ℝ), 0 < x → x ≤ 1 → 2 < x"])
        self.assertIn(task_audit.IMPLIES, [item["kind"] for item in findings])

    def test_extra_guard_is_not_flagged(self):
        stronger = "∀ (x : ℝ), 0 < x → x ≤ 1 → x ≤ 2 → x < x + 1"
        findings = self.findings([stronger])
        self.assertEqual(findings, [])

    def test_numeric_variant_of_parent_is_flagged(self):
        parent = "∀ (n : ℕ), 0 < n → n ≤ 30"
        variant = "∀ (n : ℕ), 0 < n → n ≤ 40"
        fixture = Fixture(self)
        fixture.cut("c" * 24, [variant], parent)
        findings, _ = task_audit.analyze_cuts(fixture.repo)
        self.assertIn(task_audit.NUMERIC, [item["kind"] for item in findings])

    def test_numeric_instance_series_is_flagged(self):
        parent = "∀ (n : ℕ), 0 < n → n ≤ 30"
        fixture = Fixture(self)
        fixture.cut("d" * 24, ["∀ (n : ℕ), 0 < n → n ≤ 10", "∀ (n : ℕ), 0 < n → n ≤ 20"], parent)
        findings, _ = task_audit.analyze_cuts(fixture.repo)
        self.assertIn(task_audit.SERIES, [item["kind"] for item in findings])

    def test_genuine_split_is_not_flagged(self):
        parent = "∀ (n : ℕ), P n ∧ Q n"
        fixture = Fixture(self)
        fixture.cut("e" * 24, ["∀ (n : ℕ), P n", "∀ (n : ℕ), Q n"], parent)
        findings, _ = task_audit.analyze_cuts(fixture.repo)
        self.assertEqual(findings, [])

    def test_child_ids_are_reported(self):
        fixture = Fixture(self)
        fixture.cut("f" * 24, [PARENT], PARENT)
        findings, index = task_audit.analyze_cuts(fixture.repo)
        self.assertEqual(len(findings), 1)
        self.assertIn(task_audit.task_id("goldbach", PARENT), index)
        # The premise is the parent itself, so its id is the parent id.
        self.assertEqual(findings[0]["child_ids"], [task_audit.task_id("goldbach", PARENT)])


class CliTest(unittest.TestCase):
    def test_ascii_iff_keeps_cut_records_and_duplicate_diagnostics(self):
        fixture = Fixture(self)
        filename = "CutIff.lean"
        name = "Conjectures.Cuts.CutIff"
        child = "∀ (x1 x2 : Nat), x1 ≤ x2 → x1 ≤ x2"
        other = "∃ n : Nat, n = n"
        signature = "let leIff (x1 x2 : Nat) : x2 ≤ x1<->True → x2 ≤ x1"
        conclusion = signature + " := ⟨fun h _ => h, fun h => h True.intro⟩\n    True"
        fixture.write(filename, f"theorem {name} (hMain : {other}) (hLe : {child}) :\n"
                      f"    {conclusion} := by trivial\n")
        expected_rows = [
            (child, "premise", "raw"),
            (other, "premise", "raw"),
            (conclusion, "cut", "raw"),
            (" ".join(conclusion.split()), "cut", "collapse"),
        ]
        expected = {
            task_audit.task_id("goldbach", statement): {
                "kind": kind, "file": filename, "theorem": name, "statement": statement, "label": label,
            }
            for statement, kind, label in expected_rows
        }
        truncated_id = task_audit.task_id("goldbach", signature)
        ids = fixture.repo / "ids.txt"
        ids.write_text("\n".join([*expected, truncated_id]), encoding="utf-8")
        args = [sys.executable, "-E", "-X", "utf8", "-B", str(ROOT / "tools" / "task_audit.py"),
                "--repo", str(fixture.repo)]
        out = fixture.repo / "statements.json"
        with self.subTest(action="statements"):
            result = subprocess.run([*args, "statements", "--ids", str(ids), "--json", str(out)],
                                    capture_output=True, timeout=30)
            self.assertEqual(result.returncode, 0, result.stderr)
            records = json.loads(out.read_bytes())
            self.assertNotIn(truncated_id, records)
            self.assertEqual(records, expected)
        out = fixture.repo / "duplicates.json"
        with self.subTest(action="duplicates"):
            result = subprocess.run([*args, "duplicates", "--limit", "0", "--json", str(out)],
                                    capture_output=True, timeout=30)
            self.assertEqual(json.loads(out.read_bytes()), [])
            self.assertEqual(result.returncode, 0, result.stderr)
        with self.subTest(action="positive duplicate control"):
            fixture.write(filename, f"theorem {name} (hLe : {child}) : {child} := hLe\n")
            result = subprocess.run([*args, "duplicates", "--limit", "0", "--json", str(out)],
                                    capture_output=True, timeout=30)
            self.assertEqual(result.returncode, 1, result.stderr)
            findings = json.loads(out.read_bytes())
            self.assertEqual([(r["kind"], r["position"], r["child_ids"]) for r in findings],
                             [(task_audit.RESTATES, 1, [task_audit.task_id("goldbach", child)])])

    def test_statements_writes_json_and_reports_coverage(self):
        fixture = Fixture(self)
        fixture.cut(PINNED_ID[len("L-goldbach-cut-"):], [PINNED_STATEMENT], PARENT)
        pool = fixture.repo / "pool.json"
        pool.write_text(json.dumps({"tasks": [{"id": PINNED_ID}, {"id": "L-goldbach-cut-" + "0" * 24}]}),
                        encoding="utf-8")
        out = fixture.repo / "recovered.json"
        arguments = ["task_audit.py", "--repo", str(fixture.repo), "statements",
                     "--ids", str(pool), "--json", str(out), "--stats"]
        with unittest.mock.patch.object(sys, "argv", arguments):
            self.assertEqual(task_audit.main(), 0)
        recovered = json.loads(out.read_text(encoding="utf-8"))
        self.assertEqual(list(recovered), [PINNED_ID])

    def test_duplicates_exit_code(self):
        fixture = Fixture(self)
        fixture.cut("f" * 24, [PARENT], PARENT)
        arguments = ["task_audit.py", "--repo", str(fixture.repo), "duplicates"]
        with unittest.mock.patch.object(sys, "argv", arguments):
            self.assertEqual(task_audit.main(), 1)


if __name__ == "__main__":
    unittest.main()
