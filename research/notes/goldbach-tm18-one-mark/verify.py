"""Offline replay of the note. Use Python 3.10+, Elan and the pinned Lake dependencies."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from textwrap import dedent

HERE = Path(__file__).resolve().parent
PARENT = "cc7582eb931341ebb0646ff4eae47217e23c850d330dc96aa3d97f8628ad215c"
SKETCHES = ("PrefixBlank", "ControllerBlank")
NOTES = ("Desk", "Bridge", "Applications", "Relaxed", "Templates",
         "Shifted", "Assembly", "Five", "Goals", "Exceptions", "OrbitInputs", "Audit")
EXPECTED = {"propext", "Classical.choice", "Quot.sound"}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def source(path):
    return path.read_text(encoding="utf-8")


def declarations():
    goals = source(HERE / "Goals.lean")

    def statement(name):
        return goals.split(f"def {name} : Prop := (", 1)[1].split(")\n\n", 1)[0]

    wrapped = statement("Parent")
    intro = "by\n  classical\n  exact\n"
    check(wrapped.startswith(intro), "unexpected parent wrapper")
    raw = dedent(wrapped[len(intro):]).encode("utf-8")
    check(hashlib.sha256(raw).hexdigest() == PARENT, "frozen challenge drift")
    batch = json.loads(source(HERE / "proposals.json"))
    check(batch["desk"] == "goldbach" and len(batch["tasks"]) == 2, "expected two drafts")
    for name, item in zip(SKETCHES, batch["tasks"], strict=True):
        check(statement(name) == item["statement"], f"statement drift in {name}")
        check(item["route_id"] == "tm-halting" and item["challenge_only"], "draft mismatch")
        print(item["id"], hashlib.sha256(item["statement"].encode("utf-8")).hexdigest())
    print("Frozen challenge and both drafts match.", flush=True)


def inputs(lean, mark):
    modules = {}
    for line in source(HERE / "inputs.sha256").splitlines():
        digest, label = line.split("  ")
        domain, path = label.split("/", 1)
        root = {"lean": lean, "mark": mark}[domain]
        data = (root / path).read_bytes().replace(b"\r\n", b"\n")
        check(hashlib.sha256(data).hexdigest() == digest, "input drift: " + label)
        if path.endswith(".lean"):
            modules[path[:-5].replace("/", ".")] = (root, path)
    for name in NOTES:
        modules[name] = (HERE, name + ".lean")
    return modules


def dependencies(lean, packages):
    manifest = json.loads(source(lean / "lake-manifest.json"))
    stacks = []
    for pkg in manifest["packages"]:
        repo = packages / pkg["name"]
        rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
        check(rev == pkg["rev"], f"dependency drift in {repo}")
        lib = repo / ".lake" / "build" / "lib" / "lean"
        if pkg["name"] == "mathlib":
            check((lib / "Mathlib.olean").is_file(), "populate the locked Mathlib cache first")
        stacks.append(str(lib))
    return stacks


def audit(log):
    lines = source(HERE / "Audit.lean").splitlines()
    names = {s.split()[-1] for s in lines if s.startswith("#print axioms ")}
    found = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
    closed = re.findall(r"'([^']+)' does not depend on any axioms", log)
    check({n for n, _ in found} | set(closed) == names and names, "missing axiom report")
    for name, axioms in found:
        check({a.strip() for a in axioms.split(",")} <= EXPECTED, "extra axiom in " + name)
    print(f"Checked {len(names)} axiom reports.")


def replay(args, out):
    lean = args.lean_root.resolve()
    mark = args.mark_repo.resolve()
    packages = (args.packages or lean / ".lake" / "packages").resolve()
    modules = inputs(lean, mark)
    subprocess.run([sys.executable, "-B", HERE / "one_edit.py", mark], check=True)
    subprocess.run([sys.executable, "-B", HERE / "ports.py"], check=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(out)] + dependencies(lean, packages))
    env["NO_COLOR"] = "1"
    tool = ["lean", "+" + source(lean / "lean-toolchain").strip()]
    subprocess.run(tool + ["--version"], check=True, env=env)
    done = set()

    def build(name):
        if name in done:
            return
        root, path = modules[name]
        for dep in re.findall(r"(?m)^import ([A-Za-z0-9_.]+)", source(root / path)):
            if dep in modules:
                build(dep)
        target = out / (name.replace(".", "/") + ".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        flags = ["-DautoImplicit=false", "-DwarningAsError=true"] if name in NOTES else []
        print("Checking", name, flush=True)
        proc = subprocess.run(tool + flags + ["-o", target, path], cwd=root, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding="utf-8", errors="replace")
        if proc.returncode or name == "Audit":
            print(proc.stdout, flush=True)
        proc.check_returncode()
        if name == "Audit":
            audit(proc.stdout)
        done.add(name)

    build("Audit")
    check(done == set(modules), "not all source inputs used: " + str(set(modules)-done))
    print(f"OK. Compiled {len(done)} modules in a clean temporary directory.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mark-repo", type=Path, help="pinned goldbach-18-one-mark checkout")
    parser.add_argument("--lean-root", type=Path, default=HERE.parents[2] / "lean",
                        help="lean/ directory of the pinned desk checkout")
    parser.add_argument("--packages", type=Path, help="optional existing .lake/packages directory")
    parser.add_argument("--statements-only", action="store_true", help="only check statement texts")
    opts = parser.parse_args()
    declarations()
    if not opts.statements_only:
        if not opts.mark_repo:
            parser.error("--mark-repo is required for a full replay")
        with tempfile.TemporaryDirectory(prefix="tm18-") as tmp:
            replay(opts, Path(tmp))
