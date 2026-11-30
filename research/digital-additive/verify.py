"""Build the local examples from source against the workspace's pinned Mathlib."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

PACKAGE = Path(__file__).resolve().parent
WORKSPACE = PACKAGE.parents[1]
SHARED = PACKAGE
MODULES = ("Combinatorics.PairedDigitLoss", "NumberTheory.RationalResonance")
DECLARATIONS = (
    "DigitalCentralArchive.PairedDigitLoss.lostAtDigit_iff",
    "DigitalCentralArchive.PairedDigitLoss.paired_level_exact",
    "DigitalCentralArchive.RationalResonance.missing_class_peak",
    "DigitalAdditiveExamples.firstDigitLoss",
    "DigitalAdditiveExamples.modThreePeak",
)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def verify(project, lake, build):
    env = dict(os.environ, PYTHONUTF8="1", LEAN_PATH="")
    probe = "import json,os,shutil; print(json.dumps([shutil.which('lean'),os.environ['LEAN_PATH']]))"
    result = subprocess.check_output(
        [lake, "env", sys.executable, "-c", probe], cwd=project, env=env, text=True,
    )
    lean, search_path = json.loads(result)
    env["LEAN_PATH"] = str(build) + os.pathsep + search_path
    def run(*args, capture=False):
        return subprocess.run([lean, *args], cwd=project, env=env, check=True,
                              text=True, encoding="utf-8", stdout=subprocess.PIPE if capture else None)

    version = run("--version", capture=True).stdout.strip()
    print(version, flush=True)
    if not re.search(r"\bversion 4\.36\.0,", version):
        raise SystemExit("Expected Lean 4.36.0")
    for module, root in [*((name, SHARED) for name in MODULES), ("Examples", PACKAGE)]:
        relative = Path(*module.split("."))
        output = (build / relative).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        print(f"Building {module}", flush=True)
        run("-DwarningAsError=true", "-R", root, "-o", output, (root / relative).with_suffix(".lean"))

    audit = build / "Audit.lean"
    audit.write_text("import Examples\n" + "".join(f"#print axioms {name}\n" for name in DECLARATIONS),
                     encoding="utf-8")
    report = run("-R", build, audit, capture=True).stdout
    print(report, end="")
    for name in DECLARATIONS:
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", report)
        if not match or not {s.strip() for s in match[1].split(",")} <= STANDARD_AXIOMS:
            raise SystemExit(f"Unexpected or missing axiom report for {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=WORKSPACE / "lean")
    parser.add_argument("--lake", help="path to the pinned lake executable")
    args = parser.parse_args()
    lake = args.lake or shutil.which("lake")
    if not lake:
        parser.error("Pass --lake or add lake to PATH")
    with TemporaryDirectory(dir=PACKAGE, prefix=".build-") as tmp:
        verify(args.project.resolve(), lake, Path(tmp))


if __name__ == "__main__":
    main()
