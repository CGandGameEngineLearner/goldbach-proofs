"""Count the static gln source imports for the elliptic modularity route.

Pass a git-archive / GitHub tar.gz of constantterm/gln at REV as argument 1,
and a goldbach-proofs Git repository as argument 2. Optional argument 3 is
its base commit or branch (default HEAD).
This reads regular files in the archive in memory, without extracting it.
The comparison is by Lean module name, never by proof equivalence.
"""
from collections import Counter
from pathlib import Path
import re
import sys
import subprocess
import tarfile

REV = "9924a353b78b2920c20fdf585ae0e302d6206451"
ROOT = "Results.Clauses.EllipticCurves.Modularity.Main"
DECL = re.compile(rb"(?:^|\n)[\t ]*(?:(?:public|private|meta)[\t ]+)*import[\t ]+([^\n]*)")
NAME = re.compile(rb"[a-zA-Z_][a-zA-Z0-9_'.]*")


def graph(path):
    edges, sizes = {}, {}
    with tarfile.open(path, "r|gz", bufsize=1024 * 256) as tar:
        for member in tar:
            if not member.isfile() or not member.name.endswith(".lean"):
                continue
            root, _, tail = member.name.partition("/")
            if not root.endswith(REV) or not tail:
                raise ValueError("Use the pinned GitHub tar.gz or git archive with --prefix=gln-$rev/")
            key = tail[:-5].replace("/", ".")
            source = tar.extractfile(member).read()
            if key in sizes:
                raise ValueError(f"duplicate module {key}")
            ns = []
            for decl in DECL.findall(source):
                line = decl.partition(b"--")[0].partition(b"/-")[0]
                for name in line.split():
                    if name != b"all" and NAME.fullmatch(name):
                        ns.append(name.decode("ascii"))
            edges[key] = ns
            sizes[key] = len(source)
    return edges, sizes


def reachable(edges, roots, skip):
    pending = list(roots)
    nodes, boundary, other = set(), set(), set()
    while pending:
        k = pending.pop()
        if k in skip:
            boundary.add(k)
        elif k not in edges:
            other.add(k)
        elif k not in nodes:
            nodes.add(k)
            pending.extend(edges[k])
    return nodes, boundary, other


def main():
    edges, sizes = graph(sys.argv[1])
    ref = sys.argv[3] if len(sys.argv) > 3 else "HEAD"
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_./-]*", ref):
        raise ValueError("Expected a Git commit or branch")
    paths = subprocess.check_output([
        "git", "-C", str(Path(sys.argv[2])), "ls-tree", "-r", "--name-only", "-z",
        ref + ":lean/Migrated/constantterm/gln",
    ]).decode("utf-8").split("\0")
    here = {p[:-5].replace("/", ".") for p in paths if p.endswith(".lean")}
    if ROOT not in edges:
        raise ValueError("Expected elliptic modularity entry point")
    whole, _, other = reachable(edges, [ROOT], set())
    outside = sorted(x for x in other if x.split(".")[0] not in {"Mathlib", "Lean", "Init"})
    if outside:
        raise ValueError(f"Unresolved non-toolchain imports: {outside[:10]}")
    cut, hit, _ = reachable(edges, [ROOT], here)
    print("upstream lean files", len(edges))
    print("static closure", len(whole), sum(sizes[k] for k in whole), "bytes")
    print("local gln module names", len(here))
    print("overlap", len(whole & here), "difference", len(whole - here))
    print("stop at local module names", len(cut), sum(sizes[k] for k in cut), "bytes")
    print("local boundary", len(hit))
    print("roots still reached", sorted(Counter(k.split(".")[0] for k in cut).items()))


if __name__ == "__main__":
    main()
