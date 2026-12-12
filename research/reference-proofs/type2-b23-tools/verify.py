"""Compile and audit the Type-II research reference proofs in a pinned checkout."""

import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

PACKAGE = Path(__file__).resolve().parent
REPO = PACKAGE.parents[2]
PROOFS = PACKAGE / "Conjectures" / "Goldbach"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

sys.path.insert(0, str(REPO / "tools"))
from goldbach import local_check_proof  # noqa: E402


def run(command, cwd):
    result = subprocess.run(command, cwd=cwd, capture_output=True, text=True, encoding="utf-8")
    if result.returncode:
        raise SystemExit(result.stdout + result.stderr)
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root", type=Path, default=REPO / "lean")
    parser.add_argument("modules", nargs="*", help="Optional Lean source stems to check")
    args = parser.parse_args()
    lean = args.lean_root.resolve()
    version = run(["lake", "env", "lean", "--version"], lean)
    if "version 4.36.0" not in version or "611c117b" not in version:
        raise SystemExit(f"Unexpected Lean toolchain: {version.strip()}")
    mathlib = run(["git", "rev-parse", "HEAD"], lean / ".lake" / "packages" / "mathlib").strip()
    if mathlib != "fc4f59e577feb1a4956671bc04ac18aaaf8cd842":
        raise SystemExit(f"Unexpected Mathlib checkout: {mathlib}")

    sources = {path.stem: path for path in sorted(PROOFS.glob("*.lean"))}
    for name in args.modules or sources:
        if name not in sources:
            parser.error(f"Unknown source: {name}")
        source = sources[name].read_bytes()
        module = f"Conjectures.Goldbach.{name}"
        local_check_proof(source, {"module": module, "imports": []}, lean.parent)
        with tempfile.TemporaryDirectory() as directory:
            audit = Path(directory) / f"{name}.lean"
            audit.write_bytes(source + f"\nset_option pp.fullNames true in\n#print axioms {module}\n".encode())
            output = run(["lake", "env", "lean", str(audit)], lean)
        match = re.search(rf"'{re.escape(module)}' depends on axioms: \[([^]]*)\]", output)
        if match:
            axioms = {item.strip() for item in match[1].split(",") if item.strip()}
        elif f"'{module}' does not depend on any axioms" in output:
            axioms = set()
        else:
            raise SystemExit(f"No audit result for {module}\n{output}")
        if axioms - ALLOWED_AXIOMS:
            raise SystemExit(f"Unexpected axioms for {module}: {sorted(axioms)}")
        print(f"PASS {name}: {', '.join(sorted(axioms)) or 'no axioms'}", flush=True)


if __name__ == "__main__":
    main()
