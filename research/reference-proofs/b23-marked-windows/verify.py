"""Rebuild the finite B23 reference modules in a pinned Mathlib environment."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory


PACKAGE = Path(__file__).resolve().parent
TOOLCHAIN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ORDER = ("Signed", "Records", "Enumeration", "Candidates", "Rectangle", "Geometry", "Pairing", "Assembly")
MODULES = [f"B23Shoulder{name}" for name in ORDER]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "--tstack=131072"]


def run(command, **kwargs):
    process = subprocess.run(command, capture_output=True, text=True, encoding="utf-8", **kwargs)
    if process.returncode:
        raise SystemExit(f"{command[0]} exited {process.returncode}\n{process.stdout}{process.stderr}")
    return process.stdout


def audit_targets(lean, build, env):
    names = (PACKAGE / "axiom-targets.txt").read_text(encoding="utf-8").splitlines()
    audit = [*(f"import {module}" for module in MODULES), ""]
    audit.extend(f"#print axioms {name}" for name in names)
    (build / "Audit.lean").write_text("\n".join(audit) + "\n", encoding="utf-8")
    output = run([lean, *FLAGS, "Audit.lean"], cwd=build, env=env)
    matches = re.findall(
        r"^'([\w.]+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)$",
        output,
        re.M,
    )
    if [name for name, _ in matches] != names:
        raise SystemExit("Unexpected audit output\n" + output)
    for name, raw_axioms in matches:
        axioms = {axiom.strip() for axiom in raw_axioms.split(",") if axiom.strip()}
        if axioms - ALLOWED_AXIOMS:
            raise SystemExit(f"Disallowed axioms in {name}: {sorted(axioms - ALLOWED_AXIOMS)}")
    print(output, end="")
    print(f"PASS: {len(matches)} declaration audits.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_root", type=Path, help="goldbach-proofs/lean with the pinned Lake cache")
    parser.add_argument("--lean-bin", type=Path, help="Pinned Lean toolchain bin directory")
    parser.add_argument("--init-overlay", type=Path, help="Optional same-toolchain Windows Init overlay")
    args = parser.parse_args()
    root = args.lean_root.resolve()
    suffix = ".exe" if os.name == "nt" else ""
    bin_dir = args.lean_bin
    if bin_dir is None:
        bin_dir = Path(run(["lean", "--print-prefix"], cwd=root).strip()) / "bin"
    lean = bin_dir.resolve() / f"lean{suffix}"
    leanchecker = lean.with_name(f"leanchecker{suffix}")
    version = run([lean, "--version"]).strip()
    if TOOLCHAIN not in version:
        raise SystemExit(f"Unexpected compiler: {version}")
    print(version, flush=True)
    packages = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    if not any(p["name"] == "mathlib" and p["rev"] == MATHLIB for p in packages["packages"]):
        raise SystemExit("Unexpected Mathlib pin")
    libraries = []
    for package in packages["packages"]:
        checkout = root / packages["packagesDir"] / package["name"]
        revision = run(["git", "rev-parse", "HEAD"], cwd=checkout).strip()
        if revision != package["rev"]:
            raise SystemExit(f"Unexpected {package['name']} revision: {revision}")
        library = checkout / ".lake" / "build" / "lib" / "lean"
        if library.is_dir():
            libraries.append(library)
    if not any((library / "Mathlib.olean").is_file() for library in libraries):
        raise SystemExit("Restore the pinned Mathlib cache before replay")
    print(f"Mathlib {MATHLIB}; manifest package revisions verified.", flush=True)

    with TemporaryDirectory(prefix="b23-marked-windows-") as temp:
        build = Path(temp)
        paths = [build, *libraries]
        if args.init_overlay:
            paths.insert(0, args.init_overlay.resolve())
        env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, paths))}
        with ThreadPoolExecutor(max_workers=1) as pool:
            kernels = []
            for module in MODULES:
                source = PACKAGE / "src" / f"{module}.lean"
                shutil.copyfile(source, build / source.name)
                result = run([lean, *FLAGS, "-o", f"{module}.olean", source.name], cwd=build, env=env)
                print(result, end="")
                print(f"PASS compiled {module} SHA-256 {hashlib.sha256(source.read_bytes()).hexdigest()}", flush=True)
                kernels.append((module, pool.submit(run, [leanchecker, module], cwd=build, env=env)))
            audit_targets(lean, build, env)
            for module, result in kernels:
                print(result.result(), end="")
                print(f"PASS leanchecker {module}", flush=True)


if __name__ == "__main__":
    main()
