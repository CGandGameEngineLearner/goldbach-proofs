"""Offline tests with synthetic source trees. No Lean toolchain is required."""
from __future__ import annotations

import contextlib
import csv
import gzip
import hashlib
import io
import json
import shutil
import sys
import tempfile
import unittest
import uuid
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import symbols  # noqa: E402


def rows(path):
    opener, encoding = (gzip.open, "utf-8") if path.suffix == ".gz" else (open, "utf-8-sig")
    with opener(path, "rt", encoding=encoding, newline="") as fp:
        return list(csv.DictReader(fp))


class SymbolsTest(unittest.TestCase):
    def setUp(self):
        # Inherit the parent's ACL on Windows, including sandboxed test runs.
        root = Path(tempfile.gettempdir()) / ("symbols-" + uuid.uuid4().hex)
        root.mkdir()
        self.addCleanup(shutil.rmtree, root)
        self.repo, self.alt, self.out = root / "repo", root / "alt", root / "out"

    def source(self, module, code, *, alt=False):
        path = (self.alt if alt else self.repo) / symbols.filename(module)
        path.parent.mkdir(parents=True, exist_ok=True)
        data = code.encode("utf-8")
        path.write_bytes(data)
        return hashlib.sha256(data).hexdigest()

    def test_mask_and_scope(self):
        code = '''module
/- /- note -/
theorem hidden : True := by trivial -/
public section
namespace Foo.Bar
section A.B
mutual
def «x--y» := r##"text /- " quote"##
end
end A.B
@[simp] lemma 例₁' : True := by trivial -- comment
end Foo.Bar
end
theorem invisible : True := by trivial
'''
        cleaned = symbols.mask(code)
        self.assertEqual(len(cleaned), len(code))
        self.assertEqual(cleaned.count("\n"), code.count("\n"))
        self.assertEqual([(d.name, d.line, d.private) for d in symbols.scan("M", cleaned)], [
            ("Foo.Bar.«x--y»", 8, False), ("Foo.Bar.例₁'", 11, False), ("invisible", 14, True),
        ])

    def test_build_and_find(self):
        origin = "Conjectures.Goldbach.Signal"
        bridge = "Conjectures.Goldbach.Bridge"
        caller = "Conjectures.Goldbach.Caller"
        lower = "Conjectures.Goldbach.signal"
        source_hash = self.source(origin, """namespace Conjectures.Goldbach
theorem Signal : True := by trivial
end Conjectures.Goldbach
namespace A
lemma foo₁' : True := by trivial
protected theorem guarded : True := by trivial
private theorem hidden : True := by trivial
end A
theorem free : True := by trivial
""")
        self.source(lower, "theorem lowercase : True := by trivial\r\n", alt=True)
        bridge_hash = self.source(bridge, """public import all
  /- wrapped -/ Conjectures.Goldbach.Signal
namespace A
lemma mid : True := by exact foo₁'
end A
""")
        self.source(caller, """import Conjectures.Goldbach.Bridge
import Conjectures.Goldbach.signal
open A
private theorem consume : True := by
  have a := foo₁'
  have b := A.foo₁'
  have c := _root_.A.foo₁'
  have d := A.guarded
  have e := lowercase
  have f := free
  exact Conjectures.Goldbach.Signal
def wrapper : True := foo₁'
""")
        index = self.repo / "verified-imports.json"
        index.write_text(json.dumps({origin: source_hash, bridge: bridge_hash, caller: "0" * 64}),
                         encoding="utf-8")
        research = self.repo / "research"
        research.mkdir()
        task = {"id": "test", "file": symbols.filename(origin), "module": origin, "statement": "∀ n, n = n"}
        (research / "gaps.json").write_text(json.dumps({"gaps": [task]}), encoding="utf-8")
        args = ["--repo", str(self.repo), "--out", str(self.out),
                "--altcase", str(self.alt), "--verified", str(index)]
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(symbols.main(args), 0)
        stats = {r["metric"]: r["value"] for r in rows(self.out / "stats.csv")}
        for metric, expected in {
            "files": 4, "public": 6, "extra_case_variants": 1, "local_imports": 3, "private": 2,
            "file_match": 2, "file_mismatch": 1, "file_absent": 1, "entry_with_task": 1,
            "direct_hits": 2, "transitive_hits": 7, "hits": 9, "gold_internal_hits": 9,
        }.items():
            self.assertEqual(int(stats[metric]), expected, metric)
        declarations = rows(self.out / "declarations.csv.gz")
        self.assertEqual(len(declarations), 6)
        self.assertEqual(next(d for d in declarations if d["symbol"] == "A.guarded")["protected"], "1")
        self.assertEqual(next(d for d in declarations if d["module"] == lower)["source_status"], "absent")
        entry, = rows(self.out / "entries.csv")
        self.assertEqual((entry["symbol"], entry["task"], entry["desk"]), (origin, "test", "goldbach"))
        self.assertEqual(entry["statement_sha256"], hashlib.sha256(task["statement"].encode()).hexdigest())
        top = rows(self.out / "ranking.csv")[0]
        self.assertEqual((top["symbol"], top["origin"], top["line"], top["task"]), ("A.foo₁'", origin, "5", ""))
        expected = {"modules": 2, "callers": 3, "tokens": 5, "direct_modules": 1, "full": 2, "ns": 1,
                    "open": 2, "global": 0, "full_modules": 1, "matched_modules": 1, "gold_tokens": 5}
        self.assertEqual({k: int(top[k]) for k in expected}, expected)
        hits = rows(self.out / "hits.csv.gz")
        self.assertEqual(len(hits), 9)
        self.assertEqual([h["resolution"] for h in hits if h["symbol"] == "A.foo₁'"],
                         ["ns", "open", "full", "root", "open"])
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            self.assertEqual(symbols.main(["--out", str(self.out), "--find", "A.foo₁'",
                                            "--origin", origin, "--limit", "1"]), 0)
        self.assertEqual(len(output.getvalue().splitlines()), 2)
        self.assertIn("Signal.lean:5", output.getvalue())
        self.assertIn("Bridge.lean:4", output.getvalue())
        first = {p.name: p.read_bytes() for p in self.out.iterdir()}
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(symbols.main(args), 0)
        self.assertEqual(first, {p.name: p.read_bytes() for p in self.out.iterdir()})

    def test_filtering_and_ambiguity(self):
        self.source("Conjectures.A", """namespace X
theorem repeated : True := by trivial
protected theorem guarded : True := by trivial
private theorem hidden : True := by trivial
end X
""")
        self.source("Conjectures.B", "theorem X.repeated : True := by trivial")
        self.source("Conjectures.Both", """import Conjectures.A
import Conjectures.B
import Conjectures.Missing
lemma ambiguous : True := X.repeated
""")
        self.source("Conjectures.One", r'''import Conjectures.A
open X
theorem q : (by let h := X.repeated; exact True) := by
  -- X.repeated
  have s := "X.repeated \" X.repeated"
  have repeated := True.intro
  exact repeated
theorem use : True := X.repeated
#check X.repeated
theorem skipped : True := guarded
theorem alsoSkipped : True := X.hidden
theorem localUse : True := q
''')
        stats = symbols.analyze(self.repo, self.out)
        self.assertEqual(stats["missing_local_imports"], 1)
        self.assertEqual(stats["duplicate_public_symbols"], 1)
        self.assertEqual(stats["multiple"], 1)
        self.assertEqual(stats["file_unread"], 4)
        hit, = rows(self.out / "hits.csv.gz")
        self.assertEqual((hit["origin"], hit["caller"], hit["use_line"]), ("Conjectures.A", "use", "8"))
        self.assertEqual(rows(self.out / "entries.csv"), [])
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(symbols.find(self.out, "X.hidden", None, 0), 1)

    def test_invalid_inputs(self):
        self.source("Conjectures.A", "import Conjectures.B")
        self.source("Conjectures.B", "import Conjectures.A")
        self.source("Conjectures.A", "lemma other : True := by trivial", alt=True)
        with self.assertRaisesRegex(ValueError, "Duplicate source"):
            symbols.source_files(self.repo, self.alt)
        with self.assertRaisesRegex(ValueError, "Import cycle"):
            symbols.analyze(self.repo, self.out)
        index = self.repo / "verified-imports.json"
        index.write_text('{"Conjectures.A": "bad"}', encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            symbols.analyze(self.repo, self.out, verified=index)

    def test_verified_names_are_unique_and_case_sensitive(self):
        path = self.repo.parent / "verified.json"
        for digest in ("0" * 64, "1" * 64):
            raw = '{"Conjectures.A":"%s","Conjectures.A":"%s"}' % ("0" * 64, digest)
            path.write_text(raw, encoding="utf-8")
            with self.subTest(digest=digest), self.assertRaisesRegex(ValueError, "Duplicate"):
                symbols.read_verified(path, {})

        expected = {"Conjectures.A": "0" * 64, "Conjectures.a": "1" * 64}
        raw = json.dumps(expected, indent=2).encode()
        path.write_bytes(raw)
        stats = {}
        self.assertEqual(symbols.read_verified(path, stats), expected)
        self.assertEqual(stats["index_sha256"], hashlib.sha256(raw).hexdigest())
        self.assertEqual(stats["index_modules"], 2)

    def test_zero_hits_and_registry_conflicts(self):
        tasks = []
        for name, task_id in (("Valid", "ok"), ("First", "dup"), ("Second", "dup"), ("Other", "bad")):
            mod = "Conjectures.Example." + name
            self.source(mod, f"theorem {mod} : True := by trivial\n")
            tasks.append({"id": task_id, "module": mod, "file": symbols.filename(mod), "statement": "True"})
        tasks[-1]["file"] = "lean/Conjectures/Example/Wrong.lean"
        research = self.repo / "research"
        research.mkdir()
        (research / "problems.json").write_text(json.dumps({"example": {"gaps": tasks}}), encoding="utf-8")
        stats = symbols.analyze(self.repo, self.out)
        self.assertEqual(stats["registry_conflicts"], 3)
        self.assertEqual(stats["hits"], 0)
        self.assertEqual(rows(self.out / "ranking.csv"), [])
        entry, = rows(self.out / "entries.csv")
        self.assertEqual((entry["desk"], entry["task"], entry["modules"]), ("example", "ok", "0"))
        with contextlib.redirect_stdout(io.StringIO()) as output:
            self.assertEqual(symbols.find(self.out, tasks[0]["module"], None, 0), 0)
        self.assertIn("Valid.lean:1", output.getvalue())


if __name__ == "__main__":
    unittest.main()
