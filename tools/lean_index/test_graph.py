"""Synthetic tests for the graph, query and candidate-key CLIs. No Lean or network."""
from __future__ import annotations

import csv
import gzip
import hashlib
import json
import random
import runpy
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
GRAPH = runpy.run_path(str(HERE / "02-graph.py"))
BASE = "Conjectures.Demo.Base"
LEFT = "Conjectures.Demo.Left"
RIGHT = "Conjectures.Demo.Right"
ROOT = "Conjectures.Other.Root"
SOURCES = {
    BASE: b"import Mathlib\r\ndef base := 0\r\n",
    LEFT: (b"module\n/- a /- import Wrong -/ -/\npublic meta import all Conjectures.Demo.Base\n"
           b"import Conjectures.Demo.Base\n"),
    RIGHT: b"import\nConjectures.Demo.Base\ndef right := 0\n",
    ROOT: b"import Conjectures.Demo.Left\nimport Conjectures.Demo.Right\ndef root := 0\n",
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def source_path(module):
    return "lean/" + module.replace(".", "/") + ".lean"


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


class GraphAlgorithms(unittest.TestCase):
    def test_header(self):
        header = GRAPH["header"]
        text = ("module\nprelude\n/- a /- b -/ -/ public meta import all A.B"
                " -- import wrong\nimport C\n/- import wrong -/\ndef x")
        self.assertEqual(header(text), (["A.B", "C"], "def"))
        self.assertEqual(header("import A.«123».B -- hello"), (["A.«123».B"], ""))
        with self.assertRaises(ValueError):
            header("/- unfinished")
        with self.assertRaises(ValueError):
            header("import")

    def test_batched_closures_against_queue_traversal(self):
        rng = random.Random(7)
        for n in (1, 5, 46):
            edges = [[j for j in range(i + 1, n) if rng.random() < 0.23] for i in range(n)]
            rev = GRAPH["rev_edges"](edges)
            order = GRAPH["topo"](edges)
            blocked = [rng.choice([True, False]) for _ in edges]
            for stop in (None, blocked):
                seeds = [i for i in range(n) if stop is None or not stop[i]]
                reference = [len(GRAPH["reached"](rev, i, stop)) for i in range(n)]
                for width in (1, 3, 128):
                    self.assertEqual(GRAPH["propagate"](edges, order, seeds, stop, width), reference)


class CliTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.tmp = Path(folder.name)
        self.repo = self.tmp / "public"
        self.out = self.tmp / "graph"
        self.index = self.tmp / "index.json"
        for name, raw in SOURCES.items():
            write(self.repo / source_path(name), raw)
        verified = {BASE: sha(SOURCES[BASE]), LEFT: "0" * 64, ROOT: sha(SOURCES[ROOT]),
                    "Conjectures.Missing": "1" * 64}
        self.index.write_text(json.dumps(verified), encoding="utf-8")

    def cli(self, script, *args, ok=True):
        result = subprocess.run(
            [sys.executable, "-B", "-X", "utf8", str(HERE / f"{script}.py"), *map(str, args)],
            cwd=self.tmp, text=True, encoding="utf-8", capture_output=True, timeout=30,
        )
        if ok:
            self.assertEqual(result.returncode, 0, result.stderr)
        else:
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertNotIn("Traceback", result.stderr)
        return result.stdout if ok else result.stderr

    def graph(self, *args, ok=True):
        return self.cli("02-graph", "--repo", self.repo, "--out", self.out, *args, ok=ok)

    def keys(self, module, *args, ok=True):
        return self.cli("08-keys", "--repo", self.repo, module, *args, ok=ok)

    def query(self, *args, ok=True):
        return self.cli("02-query", "--out", self.out, *args, ok=ok)

    def table(self, name):
        with (self.out / f"02-{name}.csv").open(encoding="utf-8-sig", newline="") as stream:
            return list(csv.DictReader(stream))

    def summary(self):
        return {r["metric"]: int(r["value"]) for r in self.table("summary")}

    def metadata(self):
        return json.loads((self.out / "02-inputs.json").read_bytes())

    def test_graph_verified_and_reproducible(self):
        self.graph("--verified", self.index)
        summary = self.summary()
        for field, value in {
            "conjectures_files": 4, "internal_edges": 4, "duplicates": 1, "reverse_pairs": 5,
            "nonempty_import_only_files": 1, "header_vs_regex_differences": 1,
            "cross_domain_direct_edges": 2, "trust_match": 2, "trust_different": 1,
            "trust_absent": 1, "trust_only": 1, "trust_closure_all_match": 1,
        }.items():
            self.assertEqual(summary[field], value, field)
        self.assertNotIn("other_lean_files", summary)
        self.assertFalse((self.out / "02-packages.csv").exists())
        modules = {r["module"]: r for r in self.table("modules")}
        self.assertEqual(modules[BASE]["direct"], "2")
        self.assertEqual(modules[BASE]["reverse"], "3")
        self.assertEqual(modules[BASE]["no_pure"], "2")
        self.assertEqual(modules[ROOT]["deps"], "3")
        self.assertEqual(modules[ROOT]["depth"], "2")
        self.assertEqual(modules[RIGHT]["trust"], "absent")
        self.assertEqual(self.table("headers")[0]["parser_only"], BASE)
        manifest = "".join(f"{sha(SOURCES[n])}  {source_path(n)}\n" for n in sorted(SOURCES))
        self.assertEqual(self.metadata()["source_manifest_sha256"], sha(manifest.encode()))
        self.assertEqual(self.metadata()["index_sha256"], sha(self.index.read_bytes()))
        expected = {f.name: f.read_bytes() for f in self.out.iterdir()}
        self.graph("--verified", self.index)
        self.assertEqual(expected, {f.name: f.read_bytes() for f in self.out.iterdir()})
        for data in expected.values():
            self.assertNotIn(str(self.tmp).encode(), data)

    def test_query_paths_union_filters_and_gzip(self):
        self.graph()
        self.assertEqual(self.summary()["trust_unread"], 4)
        self.assertIn(f"{ROOT} -> {LEFT} -> {BASE}", self.query(source_path(ROOT), "--to", BASE))
        self.assertIn(f"{BASE} <- {LEFT} <- {ROOT}", self.query("Demo.Base", "--reverse", "--to", ROOT))
        self.assertIn("指定方向不可达", self.query(BASE, "--to", ROOT))
        self.assertIn("并集 3  去重前合计 4", self.query(LEFT, RIGHT, LEFT))
        self.assertIn("符合显示条件的文件 2", self.query(BASE, "--reverse", "--direct", "--domain", "Demo"))
        self.assertIn("未提供受信索引", self.query(ROOT, "--limit", 0))
        self.assertIn("找不到精确模块", self.query("Demo.base", ok=False))
        self.assertIn("非负整数", self.query(ROOT, "--limit", -1, ok=False))
        compressed = self.tmp / "compressed"
        for name in ("02-links.csv", "02-modules.csv"):
            write(compressed / (name + ".gz"), gzip.compress((self.out / name).read_bytes()))
        write(compressed / "02-inputs.json", (self.out / "02-inputs.json").read_bytes())
        self.assertEqual(self.cli("02-query", "--out", compressed, ROOT), self.query(ROOT))
        with (self.out / "02-links.csv").open("ab") as stream:
            stream.write(b"\n")
        self.assertIn("摘要不符", self.query(ROOT, ok=False))

    def test_case_sensitive_supplement_and_exact_duplicate_rejection(self):
        alt = self.repo / "scratch" / "altcase"
        variant = "Conjectures.Demo.base"
        write(alt / source_path(variant), b"def x := 0\n")
        write(self.repo / source_path(ROOT), f"import {BASE}\nimport {variant}\n".encode())
        self.graph()
        self.assertEqual(self.summary()["unresolved_conjectures_edges"], 1)
        self.assertIn(variant, self.query(ROOT))
        self.assertIn("Expected one exact", self.keys(ROOT, ok=False))
        self.graph("--altcase", alt, "--include-other")
        self.assertEqual(self.summary()["conjectures_files"], 5)
        self.assertEqual(self.summary()["other_lean_files"], 0)
        self.assertEqual(self.metadata()["extra_case_variants"], 1)
        self.assertEqual(self.summary()["unresolved_conjectures_edges"], 0)
        self.assertEqual(json.loads(self.keys(ROOT, "--altcase", alt))["source_count_including_target"], 3)
        write(alt / source_path(LEFT), SOURCES[LEFT])
        self.assertIn("unique regular source", self.graph("--altcase", alt, ok=False))
        self.assertIn("found 2", self.keys(LEFT, "--altcase", alt, ok=False))

    def test_other_packages_are_opt_in(self):
        write(self.repo / "demo/lakefile.toml", b'name = "demo"\nsrcDir = "src"\n')
        write(self.repo / "demo/src/X.lean", b"import Conjectures.Demo.Base\n")
        write(self.repo / "demo/src/Y.lean", b"import X\n")
        write(self.repo / ".lake/packages/dependency/Skip.lean", b"import X\n")
        write(self.repo / "node_modules/dependency/Skip.lean", b"import X\n")
        self.graph("--include-other")
        self.assertEqual(self.summary()["other_lean_files"], 2)
        self.assertEqual(self.summary()["other_local_edges"], 1)
        self.assertEqual(self.summary()["other_using_community"], 1)
        self.assertEqual(self.table("packages")[0]["package"], "demo")
        self.assertEqual(self.table("other")[0]["direct"], "1")

    def test_only_exact_vendored_package_directory_is_included(self):
        public = "lean/Migrated/abc/.lean-packages"
        write(self.repo / public / "Demo/lakefile.toml", b'name = "Demo"\n')
        write(self.repo / public / "Demo/Base.lean", b"def base := 0\n")
        write(self.repo / public / "Demo/Root.lean", b"import Base\n")
        for private in (".lean-packages", "lean/Migrated/other/.lean-packages",
                        f"other/{public}", f".hidden/{public}", f"{public}/Demo/.hidden",
                        f"{public}/Demo/.lean-packages", f"{public}/Demo/.lake"):
            write(self.repo / private / "Skip.lean", b"import Base\n")
        write(self.repo / public / "Demo/.Skip.lean", b"import Base\n")
        self.graph("--include-other")
        self.assertEqual(self.summary()["other_lean_files"], 2)
        self.assertEqual(self.summary()["other_local_edges"], 1)
        self.assertEqual([item["path"] for item in self.table("other")],
                         [f"{public}/Demo/Base.lean", f"{public}/Demo/Root.lean"])

    def test_vendored_package_path_keeps_link_checks(self):
        public = self.repo / "lean/Migrated/abc/.lean-packages"
        source = public / "Demo/Base.lean"
        write(source, b"def base := 0\n")
        # Simulate each position, also on Windows hosts without symlink privileges.
        is_link = Path.is_symlink
        for target in (public.parent, public, source.parent, source):
            with self.subTest(target=target), patch.object(
                    Path, "is_symlink", lambda path: path == target or is_link(path)):
                with self.assertRaisesRegex(ValueError, "symlink or junction"):
                    list(GRAPH["sources"](self.repo, None, self.out, True))

    def test_source_only_and_worker_vectors(self):
        report = json.loads(self.keys(ROOT, "--verified", self.index))
        self.assertEqual(report["mode"], "source_only")
        self.assertEqual(report["online_status"], "not_queried")
        self.assertEqual([r["module"] for r in report["dependency_first"]], [BASE, LEFT, RIGHT, ROOT])
        self.assertEqual([r["trust"] for r in report["dependency_first"]], ["match", "different", "absent", "match"])
        for row in report["dependency_first"]:
            self.assertNotIn("candidate_key", row)
        self.keys(ROOT, "--static-base", "--out", self.out)
        rows = json.loads((self.out / "08-keys.json").read_bytes())["dependency_first"]
        self.assertEqual(rows[1]["direct_community_imports"], [BASE, BASE])
        self.assertEqual(rows[1]["duplicate_community_imports"], 1)
        # Fixed vectors generated from SOURCES using the CI main graph parser
        # and goldbach_ci.shared.hashing.compute_cache_key with Lean 4.36.0.
        self.assertEqual([r["candidate_key"] for r in rows], [
            "20d7871ffe50eb995cf13a043218ff1f922333ae8825f96edc236910e49b0fa3",
            "dc69db608d6256c04765e28c9f7859ea6448850948120c224c45cd654ac4329a",
            "646c4b74f4704ff1cb0a6f9b5c1ba50f45ded7d0c46f02c66a1af4adfa71c2f4",
            "aa715db4fd7d42eff01b17892efa01f0d672b956d5500408e4357dc082312969",
        ])
        alternate = self.keys(ROOT, "--base-snapshot-id", "example", "--without-mathlib-baseline", "demo")
        self.assertNotIn("example", alternate)
        self.assertEqual(json.loads(alternate)["dependency_first"][-1]["candidate_key"],
                         "f14c5ec2dfb45476379225b0f67456dcc8ca1781de097b3cd9d271f2db362eae")

    def test_failures_before_reporting_a_key(self):
        self.index.write_text('{"bad": 1}', encoding="utf-8")
        self.assertIn("SHA-256", self.graph("--verified", self.index, ok=False))
        self.assertIn("SHA-256", self.keys(ROOT, "--verified", self.index, ok=False))
        self.assertIn("ASCII", self.keys("Conjectures../Other", ok=False))
        self.assertIn("explicit", self.keys(ROOT, "--without-mathlib-baseline", "demo", ok=False))
        write(self.repo / source_path(BASE), f"import {ROOT}\n".encode())
        self.assertIn("cycle", self.graph(ok=False))
        self.assertIn("cycle", self.keys(ROOT, "--static-base", ok=False))

    def test_conflicting_verified_imports_never_report_a_match(self):
        # The last value alone matches BASE. Escaped spellings are the same JSON key.
        self.index.write_text(
            '{"Conjectures.Demo.Base":"%s","Conjectures.Demo.\\u0042ase":"%s"}'
            % ("0" * 64, sha(SOURCES[BASE])), encoding="utf-8")
        for script, args in (("02-graph", ("--out", self.out)), ("symbols", ("--out", self.out)),
                             ("08-keys", (BASE, "--static-base"))):
            with self.subTest(script=script):
                error = self.cli(script, "--repo", self.repo, "--verified", self.index, *args, ok=False)
                self.assertIn("Duplicate", error)
                self.assertIn(BASE, error)
        self.assertFalse(self.out.exists())


if __name__ == "__main__":
    unittest.main()
