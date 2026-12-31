"""Rebuild the reference proof in an empty directory using the repository's Lean environment."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor, as_completed
from graphlib import TopologicalSorter


ROOT = Path(__file__).resolve().parent
LEAN = ROOT.parents[2] / "lean"
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}


def sources(work):
    manifest = json.loads((ROOT / "imports.json").read_text(encoding="utf-8"))
    paths = []
    for rel, digest in manifest["files"].items():
        raw = (LEAN / rel).read_bytes().replace(b"\r\n", b"\n")
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"Unexpected community source: {rel}")
        dst = work / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(raw)
        paths.append(dst)
    for src in ROOT.rglob("*.lean"):
        if src.name == "Replay.lean":
            continue
        dst = work / src.relative_to(ROOT)
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
        paths.append(dst)
    return {p.relative_to(work).with_suffix("").as_posix().replace("/", "."): p for p in paths}


def verify(work, jobs):
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.36.0," not in version:
        raise ValueError(version)
    print(version, flush=True)
    modules = sources(work)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(work)] + [
        str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p
    ])
    order = TopologicalSorter()
    for name, path in modules.items():
        imports = re.findall(r"(?m)^import\s+([\w.]+)", path.read_text(encoding="utf-8-sig"))
        deps = [x for x in imports if x.split(".")[0] != "Mathlib"]
        if set(deps) - modules.keys():
            raise ValueError(f"Untracked import in {name}: {set(deps) - modules.keys()}")
        order.add(name, *deps)
    order.prepare()

    def compile_module(name):
        src = modules[name].relative_to(work)
        proc = subprocess.run(["lean", "-o", src.with_suffix(".olean"), src], cwd=work,
                              env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = proc.stdout.decode("utf-8", errors="replace")
        rows = re.findall(r"depends on axioms: \[([^\]]*)\]", log)
        if (proc.returncode or "sorryAx" in log or "declaration uses 'sorry'" in log
                or any(set(s.strip() for s in row.split(",")) - ALLOWED for row in rows)
                or ("#print axioms" in modules[name].read_text(encoding="utf-8") and not rows)
                or (name == "FiberTransfer" and len(rows) != 3)):
            raise RuntimeError(f"{name}\n{log}")
        print(f"OK {name}", flush=True)
        if name in {"Core.Assembly", "Core.FromTrace", "Core.Schur", "Core.Stage", "FiberTransfer"}:
            print(log.strip(), flush=True)

    with ThreadPoolExecutor(jobs) as pool:
        active = {}
        while order.is_active():
            for name in order.get_ready():
                active[pool.submit(compile_module, name)] = name
            future = next(as_completed(active))
            future.result()
            order.done(active.pop(future))
    print(f"Compiled {len(modules)} modules.", flush=True)
    subprocess.run(["lean", "--run", ROOT / "Replay.lean", *sorted(modules)],
                   cwd=work, env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="langlands-") as tmp:
        verify(Path(tmp), args.jobs)
