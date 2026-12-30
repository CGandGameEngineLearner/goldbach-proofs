"""Check the C3 reference sources against the locked proof repository."""
import argparse
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2] / "lean"
MANIFEST = json.loads((HERE / "manifest.json").read_bytes())
IMPORT = re.compile(r"^(?:public )?import\s+(\S+)", re.MULTILINE)


def sources():
    """Resolve the two disjoint input trees and check the entire import graph."""
    data, graph = {}, {}
    for group, directory in (("external", LEAN), ("sources", HERE / "src")):
        for name, digest in MANIFEST[group].items():
            if not re.fullmatch(r"[\w.]+", name) or ".." in name or name in data:
                raise ValueError(name)
            path = directory.joinpath(*name.split(".")).with_suffix(".lean")
            raw = path.read_bytes()
            if hashlib.sha256(raw).hexdigest() != digest:
                raw = raw.replace(b"\r\n", b"\n")
                if hashlib.sha256(raw).hexdigest() != digest:
                    raise ValueError(f"Changed source: {path}")
            data[name] = raw
            graph[name] = {m for m in IMPORT.findall(raw.decode("utf-8-sig"))
                           if not m.startswith(("Mathlib", "Lean."))}
    order = list(TopologicalSorter(graph).static_order())
    missing = set(order) - data.keys()
    if missing:
        raise ValueError(f"Missing dependencies: {missing}")
    todo, seen = [MANIFEST["target"]], set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(graph[name])
    if seen != data.keys():
        raise ValueError(f"Unused sources: {data.keys() - seen}")
    if (LEAN / "lean-toolchain").read_text().strip() != MANIFEST["toolchain"]:
        raise ValueError("Wrong Lean toolchain")
    print(f"Verified {len(data)} source digests and their import graph", flush=True)
    return data, order


def rebuild(data, order, work):
    path = subprocess.check_output(["lake", "env", "python", "-c",
                                    "import os; print(os.environ['LEAN_PATH'])"],
                                   cwd=LEAN, text=True).strip()
    deps = [str((LEAN / x).resolve()) for x in path.split(os.pathsep) if x]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work)] + deps),
               ELAN_TOOLCHAIN=MANIFEST["toolchain"])
    for i, name in enumerate(order, 1):
        p = Path(*name.split(".")).with_suffix(".lean")
        (work / p.parent).mkdir(parents=True, exist_ok=True)
        (work / p).write_bytes(data[name])
        print(f"[{i}/{len(order)}] {name}", flush=True)
        subprocess.run(["lean", "-j1", "-o", str(p.with_suffix(".olean")), str(p)],
                       cwd=work, env=env, check=True)
    subprocess.run(["lean", "-j2", "--run", str(HERE / "Replay.lean")],
                   cwd=work, env=env, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true", help="Recompile then replay")
    args = parser.parse_args()
    files, modules = sources()
    if args.rebuild:
        with tempfile.TemporaryDirectory(prefix="c3-") as tmp:
            rebuild(files, modules, Path(tmp).resolve())
