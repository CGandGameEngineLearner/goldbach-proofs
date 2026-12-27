"""Replay the B12 literal recovery on the pinned Lean/Mathlib environment."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

CHECKPOINT = Path(__file__).resolve().parent
ROOT = CHECKPOINT.parents[2]
KERNEL_DIR = CHECKPOINT.parent / "circle-fixed-target"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-root", type=Path, default=ROOT / "lean",
                        help="Lake project providing the pinned Mathlib (default: repository lean/)")
    parser.add_argument("--lean-bin-dir", type=Path,
                        help="optional directory containing pinned lean and lake binaries")
    args = parser.parse_args()
    env = os.environ.copy()
    if args.lean_bin_dir:
        env["PATH"] = str(args.lean_bin_dir.resolve()) + os.pathsep + env["PATH"]
    lake = shutil.which("lake", path=env["PATH"])
    lean = shutil.which("lean", path=env["PATH"])
    if not lake or not lean:
        raise SystemExit("The pinned lean/lake toolchain is missing.")
    mathlib_root = args.mathlib_root.resolve()
    subprocess.run([lean, "--version"], check=True, env=env)
    lean_path = subprocess.check_output(
        [lake, "env", "printenv", "LEAN_PATH"], cwd=mathlib_root, env=env, text=True
    ).strip()
    with tempfile.TemporaryDirectory(prefix="b12-centered-recovery-") as directory:
        build = Path(directory)
        (build / "CircleFixedTarget").mkdir()
        env["LEAN_PATH"] = os.pathsep.join([str(build), lean_path])
        def compile_file(source_dir, filename, output):
            subprocess.run([lean, "-o", str(build / output), filename],
                           cwd=source_dir, env=env, check=True)
        compile_file(KERNEL_DIR, "CircleFixedTarget/Kernel.lean", "CircleFixedTarget/Kernel.olean")
        compile_file(CHECKPOINT, "B12Recovery.lean", "B12Recovery.olean")
        compile_file(CHECKPOINT, "CatalogueBridge.lean", "CatalogueBridge.olean")
    print("B12 literal four-premise recovery checked.")


if __name__ == "__main__":
    main()
