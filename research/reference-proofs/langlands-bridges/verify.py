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
ASSEMBLY = LEAN / "Conjectures" / "LanglandsBridges" / "Assembly"
PREFIX = "Conjectures.LanglandsBridges.Assembly."
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}


def new_groups():
    return [(name, set((ROOT / f"{name}.txt").read_text(encoding="utf-8").splitlines()))
            for name in ("liu-v4", "liu-links")]


def sources(work, part="all"):
    manifest = json.loads((ROOT / "imports.json").read_text(encoding="utf-8"))
    dependencies = manifest["files"] | manifest["legacy_files"] | manifest["geometry_files"]
    extra = json.loads((ROOT / "liu-v4-imports.json").read_text(encoding="utf-8"))
    if any(dependencies[key] != extra[key] for key in dependencies.keys() & extra.keys()):
        raise ValueError("Conflicting community digests")
    groups = new_groups()
    current = set.union(*(entries for _, entries in groups))
    if len(current) != sum(len(entries) for _, entries in groups) or not all(entries for _, entries in groups):
        raise ValueError("Overlapping or empty import groups")
    if part == "liu":
        dependencies = extra
    elif part == "all":
        dependencies.update(extra)
    paths = []
    for rel, digest in dependencies.items():
        if not re.fullmatch(r"Conjectures/(?:\w+/)+\w+\.lean", rel):
            raise ValueError(f"Invalid source path: {rel}")
        raw = (LEAN / rel).read_bytes().replace(b"\r\n", b"\n")
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"Unexpected community source: {rel}")
        dst = work / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(raw)
        paths.append(dst)
    if not ASSEMBLY.is_dir():
        raise ValueError(f"Missing assembly: {ASSEMBLY}")
    for src in ASSEMBLY.rglob("*.lean"):
        entry = src.relative_to(LEAN).with_suffix("").as_posix().replace("/", ".")
        if (part == "liu" and entry not in current) or (part == "previous" and entry in current):
            continue
        dst = work / src.relative_to(LEAN)
        if dst.exists():
            raise ValueError(f"Duplicate source: {dst}")
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
        paths.append(dst)
    return {p.relative_to(work).with_suffix("").as_posix().replace("/", "."): p for p in paths}


def verify(work, jobs, leck=False, part="all"):
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.36.0," not in version or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in version:
        raise ValueError(version)
    rev = subprocess.check_output(["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"], text=True).strip()
    if rev != "fc4f59e577feb1a4956671bc04ac18aaaf8cd842":
        raise ValueError(f"Unexpected Mathlib: {rev}")
    print(version, flush=True)
    modules = sources(work, part)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(work)] + [
        str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p
    ])
    order = TopologicalSorter()
    graph = {}
    for name, path in modules.items():
        imports = re.findall(r"(?m)^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.]+)",
                             path.read_text(encoding="utf-8-sig"))
        deps = [x for x in imports if x.split(".")[0] not in {"Mathlib", "Lean", "Std", "Init"}]
        graph[name] = deps
        if set(deps) - modules.keys():
            raise ValueError(f"Untracked import in {name}: {set(deps) - modules.keys()}")
        order.add(name, *deps)
    order.prepare()

    def compile_module(name):
        src = modules[name].relative_to(work)
        local = name.removeprefix(PREFIX)
        proc = subprocess.run(["lean", "-o", src.with_suffix(".olean"), src], cwd=work,
                              env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = proc.stdout.decode("utf-8", errors="replace")
        rows = re.findall(r"depends on axioms: \[([^\]]*)\]", log)
        if (proc.returncode or "sorryAx" in log or "declaration uses 'sorry'" in log
                or any(set(s.strip() for s in row.split(",")) - ALLOWED for row in rows)
                or ("#print axioms" in modules[name].read_text(encoding="utf-8") and not rows)
                or (local == "FiberTransfer" and len(rows) != 3)):
            raise RuntimeError(f"{name}\n{log}")
        print(f"OK {name}", flush=True)
        if local in {"Core.Assembly", "Core.FromTrace", "Core.Schur", "Core.Stage", "FiberTransfer"}:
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
    # Rebuild shared dependencies once, then test each import group independently.
    assembly = {n for n in modules if n.startswith(PREFIX)}
    rational = {PREFIX + "Join", PREFIX + "Rational"}
    v4 = set((ROOT / "v4.txt").read_text(encoding="utf-8").splitlines())
    routes = []
    current = set()
    if part != "previous":
        routes = new_groups()
        current = set.union(*(entries for _, entries in routes))
        if not current <= assembly or current & (rational | v4):
            raise ValueError("Invalid Liu import groups")
    if part != "liu":
        if not v4 or not v4 <= assembly or v4 & rational:
            raise ValueError("Invalid v4 group")
        routes += [("main", assembly - rational - v4 - current), ("rational", rational), ("v4", v4)]
    covered = set()
    for route, entries in routes:
        batch = set()
        pending = list(entries)
        while pending:
            n = pending.pop()
            if n not in batch:
                batch.add(n)
                pending.extend(graph[n])
        covered.update(batch)
        (work / "modules.txt").write_text("\n".join(sorted(batch)), encoding="utf-8")
        subprocess.run(["lean", "--run", ROOT / "Replay.lean", "modules.txt", route],
                       cwd=work, env=env, check=True)
        consumer = work / "Consumer.lean"
        consumer.write_text("".join(f"import {n}\n" for n in sorted(entries)), encoding="utf-8")
        subprocess.run(["lean", "Consumer.lean"], cwd=work, env=env, check=True)
        print(f"Imported {len(entries)} assembly modules: {route}", flush=True)
        if leck:
            from replay_leck import replay
            replay(work, {n: modules[n] for n in batch}, env, jobs)
    if modules.keys() != covered:
        raise ValueError(f"Unreplayed modules: {modules.keys() - covered}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--leck", action="store_true", help="Also replay all compiled modules with Leck")
    parser.add_argument("--part", choices=("all", "previous", "liu"), default="all")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="langlands-") as tmp:
        verify(Path(tmp), args.jobs, args.leck, args.part)
