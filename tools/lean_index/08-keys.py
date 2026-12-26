"""Inspect a public module closure and optionally estimate CI v4 cache keys offline."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import stat
from pathlib import Path

MODULE = re.compile(r"Conjectures(?:\.[A-Za-z_][A-Za-z0-9_]*)+")
VERSION = "goldbach-ci-v2-cache-v1"

# Match the main-branch parser in goldbach_ci.shared.policy.parse_imports_fast.
# This deliberately differs from the broader lexical inventory in 02-graph.py.
TOKEN = re.compile(
    r"\s*(?:(?P<comment>/-)|--[^\n]*|(?:prelude|module)\b(?!\.)|"
    r"(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(?P<name>[a-zA-Z_][a-zA-Z0-9_.]*))"
)
DELIM = re.compile(r"/-|-/")


def header_imports(data):
    source = data.decode("utf-8", errors="replace")
    position = 0
    while token := TOKEN.match(source, position):
        position = token.end()
        if token["name"]:
            yield token["name"]
        if token["comment"]:
            depth = 1
            while depth:
                delimiter = DELIM.search(source, position)
                if delimiter is None:
                    return
                depth += 1 if delimiter[0] == "/-" else -1
                position = delimiter.end()


def key(snapshot, lean, name, source_hash, parent_keys):
    # Match goldbach_ci.shared.hashing.compute_cache_key. Sorted, NOT deduplicated.
    fields = [VERSION, snapshot, lean, name, source_hash, *sorted(parent_keys)]
    return hashlib.sha256(("\0".join(fields) + "\0").encode("ascii")).hexdigest()


def source_reader(repo, altcase):
    """Check every path component by spelling, including on case-insensitive disks."""
    roots = [repo.resolve(strict=True)]
    if altcase is not None:
        roots.append(altcase.resolve(strict=True))
    listing = {}

    def find(root, relative):
        current = root
        for part in relative.split("/"):
            identity = str(current)
            if identity not in listing:
                with os.scandir(current) as entries:
                    listing[identity] = {entry.name for entry in entries}
            if part not in listing[identity]:
                return None
            current /= part
            if current.is_symlink() or (os.name == "nt" and
                    current.lstat().st_file_attributes & stat.FILE_ATTRIBUTE_REPARSE_POINT):
                raise ValueError(f"Symlink or junction in source path: {relative}")
        return current

    for root in roots:
        base = find(root, "lean/Conjectures")
        if base is None or not base.is_dir():
            raise ValueError("Expected lean/Conjectures under each checkout")

    def read(relative):
        paths = [file for root in roots if (file := find(root, relative)) is not None]
        if len(paths) != 1 or not paths[0].is_file():
            raise ValueError(f"Expected one exact regular file for {relative}, found {len(paths)}")
        return paths[0].read_bytes()

    return read


def inspect(repo, target, snapshot=None, lean_version="4.36.0", altcase=None, verified=None):
    read = source_reader(repo, altcase)
    index, index_hash = None, None
    if verified is not None:
        raw = verified.read_bytes()
        index = json.loads(raw)
        if not isinstance(index, dict) or any(
                not isinstance(value, str) or not re.fullmatch("[0-9a-f]{64}", value)
                for value in index.values()):
            raise ValueError("Expected a JSON object mapping module names to lowercase SHA-256")
        index_hash = hashlib.sha256(raw).hexdigest()
    rows, finished, order, keys = {}, set(), [], {}
    pending = [(target, False)]
    while pending:
        name, done = pending.pop()
        if done:
            if snapshot is not None:
                row = rows[name]
                parents = [keys[x] for x in row["direct_community_imports"]]
                keys[name] = key(snapshot, lean_version, name, row["source_sha256"], parents)
                row["candidate_key"] = keys[name]
            order.append(name)
            finished.add(name)
            continue
        if name in rows:
            if name not in finished:
                raise ValueError("cycle in source imports: " + name)
            continue
        if not MODULE.fullmatch(name):
            raise ValueError("expected an ASCII Conjectures module name: " + name)
        path = "lean/" + name.replace(".", "/") + ".lean"
        data = read(path)
        digest = hashlib.sha256(data).hexdigest()
        imports = list(header_imports(data))
        parents = [x for x in imports if x.startswith("Conjectures.")]
        rows[name] = {
            "module": name, "source": path, "bytes": len(data),
            "source_sha256": digest,
            "trust": ("unread" if index is None else "absent" if name not in index else
                      "match" if digest == index[name] else "different"),
            "direct_community_imports": parents,
            "duplicate_community_imports": len(parents) - len(set(parents)),
            "other_imports": [x for x in imports if not x.startswith("Conjectures.")],
        }
        pending.append((name, True))
        pending.extend((p, False) for p in reversed(parents))

    return {
        "target": target, "online_status": "not_queried",
        "mode": "source_only" if snapshot is None else "conditional_ci_v4_keys",
        "cache_key_version": VERSION, "lean_version": lean_version, "index_sha256": index_hash,
        "source_count_including_target": len(rows),
        "dependency_first": [rows[name] for name in order],
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("module", help="full ASCII Conjectures module name")
    p.add_argument("--repo", type=Path, default=Path("."), help="clean public repository root (default: .)")
    p.add_argument("--altcase", type=Path, help="supplementary root containing omitted case variants")
    p.add_argument("--verified", type=Path, help="optional local verified-imports.json for digest comparison")
    p.add_argument("--out", type=Path, help="write 08-keys.json in this directory instead of stdout")
    base = p.add_mutually_exclusive_group()
    base.add_argument("--static-base", action="store_true", help="assume an empty worker base snapshot ID")
    base.add_argument("--base-snapshot-id", help="explicit worker base snapshot ID (not a source commit)")
    p.add_argument("--lean-version", default="4.36.0", help="Worker expected_lean_version string")
    p.add_argument("--without-mathlib-baseline", metavar="ID", help="use the without-mathlib verification mode")
    args = p.parse_args()
    for value in (args.base_snapshot_id, args.lean_version, args.without_mathlib_baseline):
        if value is not None and not re.fullmatch(r"[!-~]+", value):
            p.error("version and snapshot identifiers must be non-empty printable ASCII without spaces")
    snapshot = "" if args.static_base else args.base_snapshot_id
    if args.without_mathlib_baseline is not None:
        if snapshot is None or not args.without_mathlib_baseline:
            p.error("without-mathlib requires a baseline ID and explicit base snapshot option")
        snapshot += ":without-mathlib:" + args.without_mathlib_baseline
    try:
        result = inspect(args.repo, args.module, snapshot, args.lean_version, args.altcase, args.verified)
        result["base_mode"] = ("source_only" if snapshot is None else
                               "static" if args.static_base else "explicit")
        result["without_mathlib"] = args.without_mathlib_baseline is not None
        encoded = json.dumps(result, indent=2)
        if args.out is None:
            print(encoded)
        else:
            args.out.mkdir(parents=True, exist_ok=True)
            path = args.out / "08-keys.json"
            if path.is_symlink():
                raise ValueError("Output file is a symlink: 08-keys.json")
            path.write_text(encoded + "\n", encoding="utf-8", newline="\n")
    except (OSError, ValueError) as exc:
        p.error(str(exc))


if __name__ == "__main__":
    main()
