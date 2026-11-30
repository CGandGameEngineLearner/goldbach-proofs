"""Verify the source manifest, or rebuild and kernel-check a target from source."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2] / "lean"
ROOT = "PackedEndpoint"
EXTERNAL = {"Init", "Std", "Mathlib"}
IMPORT = re.compile(r"^(?:public )?import (?:all )?([\w.]+)\s*$", re.MULTILINE)


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def verify_sources(receipt, lake):
    modules = receipt["modules"]
    require({p.stem for p in HERE.glob("*.lean")} == set(modules), "Source inventory differs")
    for name, item in modules.items():
        source = (HERE / (name + ".lean")).read_bytes()
        require(sha256(source).hexdigest() == item["source_sha256"], f"Source hash differs: {name}")
        imports = IMPORT.findall(source.decode("utf-8"))
        require(imports == item["imports"], f"Imports differ: {name}")
        require(all(d in modules or d in EXTERNAL for d in imports), f"Unresolved import in {name}")
    for name, expected in receipt["lock_sha256_lf"].items():
        content = (lake / name).read_bytes().replace(b"\r\n", b"\n")
        require(sha256(content).hexdigest() == expected, f"Project pin differs: {name}")


def build_order(modules, target):
    seen, active, order = set(), set(), []

    def visit(name):
        if name in seen or name in EXTERNAL:
            return
        require(name not in active, f"Cyclic import: {name}")
        active.add(name)
        for dependency in modules[name]["imports"]:
            visit(dependency)
        active.remove(name)
        seen.add(name)
        order.append(name)

    visit(target)
    return order


def replay(lake, receipt, target, order, output):
    env = dict(os.environ, LEAN_PATH=str(output))

    def run(*args, input_text=None, capture=False):
        proc = subprocess.run(["lake", "env", *args], cwd=lake, env=env,
                              input=input_text, text=True, encoding="utf-8",
                              stdout=subprocess.PIPE if capture else None,
                              check=True)
        return proc.stdout

    expected_commit = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
    version = run("lean", "--version", capture=True)
    require("version 4.36.0," in version and expected_commit in version, version)
    rev = subprocess.check_output(["git", "-C", str(lake / ".lake/packages/mathlib"),
                                   "rev-parse", "HEAD"], text=True).strip()
    require(rev == receipt["mathlib"], f"Unexpected Mathlib checkout: {rev}")
    for i, name in enumerate(order, 1):
        print(f"[{i}/{len(order)}] {name}", flush=True)
        run("lean", "-j2", "-M", "6500", "-DmaxRecDepth=8192", "--root=" + str(HERE),
            "-o", str(output / (name + ".olean")), str(HERE / (name + ".lean")))
        result = run("leanchecker", "--verbose", name, capture=True)
        require("replaying " + name in result.splitlines(), f"Missing kernel receipt: {name}")
    if target == ROOT:
        expected = receipt["axioms"]
        query = f"import {ROOT}\n" + "".join(f"#print axioms {n}\n" for n in expected)
        result = run("lean", "--stdin", input_text=query, capture=True)
        actual = {n: set(v.split(", ")) for n,v in
                  re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result)}
        require(actual == {n: set(v) for n,v in expected.items()}, result)
        print(result.strip())
    print(f"Kernel replay passed for {len(order)} modules rooted at {target}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="verify hashes, pins and imports only")
    parser.add_argument("--target", default=ROOT, help="root of the dependency graph to replay")
    parser.add_argument("--lake-dir", type=Path, default=PROJECT,
                        help="use another cached lean/ project with the same pins")
    args = parser.parse_args()
    receipt = json.loads((HERE / "verification.json").read_bytes())
    lake = args.lake_dir.resolve()
    verify_sources(receipt, lake)
    modules = receipt["modules"]
    require(len(build_order(modules, ROOT)) == len(modules) == receipt["module_count"] == 921,
            "Certificate graph is incomplete")
    require(args.target in modules, f"Unknown module: {args.target}")
    print(f"Verified {len(modules)} source hashes, imports and project pins.", flush=True)
    if not args.sources_only:
        with tempfile.TemporaryDirectory(prefix="buthe-replay-") as scratch:
            replay(lake, receipt, args.target, build_order(modules, args.target), Path(scratch))


if __name__ == "__main__":
    main()
