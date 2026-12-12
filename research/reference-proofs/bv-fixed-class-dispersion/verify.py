#!/usr/bin/env python3
"""Standalone verifier for the Factorable-Modulus Fixed-Residue-Class BV Dispersion bundle.

Checks:
  1. Strict LF line endings and exact SHA-256 digests on all Lean sources.
  2. Upstream `tools/goldbach.py::local_check_proof` static guard compliance on both modules.
  3. Clean zero-warning compilation into an isolated temporary directory against pinned
     Lean 4.36.0 + Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
  4. `#print axioms` audit on all 14 public declarations (strictly standard axioms only:
     `propext`, `Classical.choice`, `Quot.sound`).

Usage (from goldbach-proofs repository root after `(cd lean && lake exe cache get)`):
  python3 research/reference-proofs/bv-fixed-class-dispersion/verify.py

Or pointing `--project` to an existing built `lean/` directory:
  python3 research/reference-proofs/bv-fixed-class-dispersion/verify.py --project /path/to/lean
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

MODULES: list[tuple[str, str, str, list[str]]] = [
    (
        "Conjectures.Goldbach.FactorableProgressionDispersionSuite",
        "Conjectures/Goldbach/FactorableProgressionDispersionSuite.lean",
        "009309d39108a78cb431f0b7a81a644135d95ba1ed4dc01d31299db6b968a55e",
        [],
    ),
    (
        "Conjectures.Goldbach.FactorableThreeFifthsBridge",
        "Conjectures/Goldbach/FactorableThreeFifthsBridge.lean",
        "fa41106e3d067b176055d70b8f8c3daaade7bd3192fe53b327c36d21a0602951",
        ["Conjectures.Goldbach.FactorableProgressionDispersionSuite"],
    ),
]

AUDIT_DECLS: list[str] = [
    "Conjectures.Goldbach.FactorableProgressionDispersionSuite",
    "DispersionFixedClass.factorable_progression_telescope",
    "DispersionFixedClass.sDispersion_sq_le_dispersionEnergy",
    "DispersionFixedClass.dispersionEnergy_eq_linnik_triple",
    "DispersionFixedClass.fixed_class_crt_unique_fiber",
    "DispersionFixedClass.pairKernel_offdiag_cancellation",
    "DispersionFixedClass.l1_fixed_class_dispersion_master_bound",
    "DispersionFixedClass.rBase_moebius_uncoupling_and_transfer",
    "DispersionFixedClass.pairKernel_general_and_diagonal_bound",
    "DispersionFixedClass.sawRem_fourier_kloosterman_expansion",
    "DispersionFixedClass.unified_fixed_class_factorable_bv_bound",
    "DispersionFixedClass.wHat_crt_kloosterman_factorization",
    "DispersionFixedClass.sawRem_fourier_l1_envelope",
    "DispersionFixedClass.two_fifths_short_modulus_power_saving",
]


def find_exe(name: str, explicit: Path | None, elan_home: Path | None) -> str:
    if explicit:
        return str(explicit)
    candidates: list[Path] = []
    if elan_home:
        candidates.append(elan_home / "bin")
    candidates.append(Path.home() / ".elan" / "bin")
    ext = ".exe" if os.name == "nt" else ""
    for bin_dir in candidates:
        cand = bin_dir / f"{name}{ext}"
        if cand.exists():
            return str(cand)
    return name


def load_local_check_proof(repo_root: Path):
    guard_py = repo_root / "tools" / "goldbach.py"
    if not guard_py.is_file():
        return None
    spec = importlib.util.spec_from_file_location("goldbach_cli", guard_py)
    if spec is None or spec.loader is None:
        return None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.local_check_proof


def main() -> int:
    here = Path(__file__).resolve().parent
    repo_root = here.parents[2]
    default_project = repo_root / "lean"

    ap = argparse.ArgumentParser(
        description="Verify the bv-fixed-class-dispersion Lean reference bundle."
    )
    ap.add_argument(
        "--project",
        type=Path,
        default=default_project,
        help="Lean project directory containing lean-toolchain and .lake Mathlib cache",
    )
    ap.add_argument("--lake", type=Path, default=None, help="Explicit path to lake executable")
    ap.add_argument("--lean", type=Path, default=None, help="Explicit path to lean executable")
    ap.add_argument(
        "--elan-home",
        type=Path,
        default=Path(os.environ["ELAN_HOME"]) if "ELAN_HOME" in os.environ else None,
    )
    args = ap.parse_args()

    project_dir = args.project.resolve()
    if not (project_dir / "lean-toolchain").is_file():
        print(
            f"ERROR: lean-toolchain not found in {project_dir}. Pass --project <path/to/lean>.",
            file=sys.stderr,
        )
        return 2
    if not (project_dir / ".lake").is_dir():
        print(
            f"ERROR: .lake cache not found in {project_dir}. Run `(cd {project_dir} && lake exe cache get)` first.",
            file=sys.stderr,
        )
        return 2

    for check_path in [here / "README.md", here / "verify.py"]:
        if check_path.is_file() and b"\r" in check_path.read_bytes():
            print(f"ERROR: CRLF found in {check_path}", file=sys.stderr)
            return 2

    local_check_proof = load_local_check_proof(repo_root)
    for mod_name, rel_path, expected_sha256, allowed_imps in MODULES:
        src = here / rel_path
        if not src.is_file():
            print(f"ERROR: Missing source file {src}", file=sys.stderr)
            return 2
        raw = src.read_bytes()
        if b"\r" in raw:
            print(f"ERROR: CRLF found in {src}", file=sys.stderr)
            return 2
        digest = hashlib.sha256(raw).hexdigest()
        if digest != expected_sha256:
            print(
                f"ERROR: SHA-256 mismatch for {rel_path}: got {digest}, expected {expected_sha256}",
                file=sys.stderr,
            )
            return 2
        if local_check_proof is not None:
            local_check_proof(raw, {"imports": allowed_imps, "module": mod_name}, here)
            print(f"[guard] PASS {rel_path} ({len(raw)} bytes, sha256={digest[:16]}...)")
        else:
            print(f"[hash]  PASS {rel_path} ({len(raw)} bytes, sha256={digest[:16]}...)")

    toolchain = (project_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    env = os.environ.copy()
    if args.elan_home:
        env["ELAN_HOME"] = str(args.elan_home)
        env["PATH"] = str(args.elan_home / "bin") + os.pathsep + env.get("PATH", "")
    else:
        default_elan_bin = Path.home() / ".elan" / "bin"
        if default_elan_bin.is_dir():
            env["PATH"] = str(default_elan_bin) + os.pathsep + env.get("PATH", "")
    env["ELAN_TOOLCHAIN"] = toolchain

    lake_exe = find_exe("lake", args.lake, args.elan_home)
    lean_exe = find_exe("lean", args.lean, args.elan_home)

    base_lean_path = subprocess.check_output(
        [lake_exe, "env", sys.executable, "-c", "import os; print(os.environ.get('LEAN_PATH', ''))"],
        cwd=project_dir,
        env=env,
        text=True,
    ).strip()

    with tempfile.TemporaryDirectory() as td:
        build_dir = Path(td)
        (build_dir / "Conjectures" / "Goldbach").mkdir(parents=True, exist_ok=True)
        env["LEAN_PATH"] = str(build_dir) + os.pathsep + base_lean_path

        for mod_name, rel_path, _, _ in MODULES:
            src = here / rel_path
            out_olean = build_dir.joinpath(*mod_name.split(".")).with_suffix(".olean")
            print(f"[build] {mod_name} ...")
            res = subprocess.run(
                [lean_exe, "-R", str(here), "-o", str(out_olean), str(src)],
                cwd=project_dir,
                env=env,
                capture_output=True,
                text=True,
            )
            if res.stdout.strip():
                print(res.stdout, end="")
            if res.stderr.strip():
                print(res.stderr, end="", file=sys.stderr)
            if res.returncode != 0 or res.stdout.strip() or res.stderr.strip():
                print(
                    f"FAILED building {mod_name} (exit={res.returncode}, zero-warning policy)",
                    file=sys.stderr,
                )
                return res.returncode or 1

        audit_src = build_dir / "_AxiomAudit.lean"
        audit_lines = (
            [f"import {mod_name}" for mod_name, _, _, _ in MODULES]
            + [""]
            + [f"#print axioms {decl}" for decl in AUDIT_DECLS]
        )
        audit_src.write_bytes(("\n".join(audit_lines) + "\n").encode("utf-8"))

        print(f"[audit] Checking axioms on {len(AUDIT_DECLS)} public declarations ...")
        res = subprocess.run(
            [lean_exe, "-R", str(build_dir), str(audit_src)],
            cwd=project_dir,
            env=env,
            capture_output=True,
            text=True,
        )
        if res.stdout:
            print(res.stdout, end="")
        if res.stderr:
            print(res.stderr, end="", file=sys.stderr)
        if res.returncode != 0:
            print(f"FAILED axiom audit (exit={res.returncode})", file=sys.stderr)
            return res.returncode

        found_map: dict[str, set[str]] = {}
        for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", res.stdout, re.S):
            found_map[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
        for m0 in re.finditer(r"'([^']+)'\s+does not depend on any axioms", res.stdout):
            found_map[m0.group(1)] = set()

        for decl in AUDIT_DECLS:
            if decl not in found_map:
                print(f"ERROR: Missing axiom report for {decl}", file=sys.stderr)
                return 3
            extra = found_map[decl] - ALLOWED_AXIOMS
            if extra:
                print(f"ERROR: Disallowed axioms in {decl}: {sorted(extra)}", file=sys.stderr)
                return 4

    print(
        f"ALL CHECKS PASSED ({len(MODULES)} modules, {len(AUDIT_DECLS)} declarations; "
        f"0 warnings; standard axioms only; toolchain={toolchain})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
