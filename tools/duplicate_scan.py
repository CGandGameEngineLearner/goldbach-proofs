#!/usr/bin/env python3
"""Offline scan for proof blocks duplicated across ``lean/Conjectures`` modules.

Every accepted task is merged as a single self-contained Lean file.  When the
same development is already available as a verified, importable community
module, a later task proof can ``import`` it; when it does not, the whole block
of lemmas is re-embedded and each verification recompiles it.  Issue #8308 has
one instance: ``BinaryChowlaMoebius`` re-embeds 162 declarations of
``ChowlaTypicalMoebiusCancellation`` instead of importing it.

This script hashes a normalised prefix of every ``lemma`` / ``theorem`` body
under ``lean/Conjectures`` and reports module pairs that share many identical
bodies.  The scan is read-only, uses only the standard library, and needs no
network access.  It is diagnostic: the exit code is 0 even when it reports
pairs, so it can run in advisory CI.

Usage
-----
    python tools/duplicate_scan.py
    python tools/duplicate_scan.py --min-kb 40 --min-shared 200 --top 20
    python tools/duplicate_scan.py --json duplicates.json

Modules below ``--min-kb`` kilobytes are skipped because small files rarely
carry a copied development.  A pair is reported when at least ``--min-shared``
declaration bodies are byte-identical after whitespace normalisation.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from itertools import combinations
from pathlib import Path

DEFAULT_SOURCE = Path("lean/Conjectures")
DEFAULT_MIN_KB = 60
DEFAULT_PREFIX = 400
DEFAULT_MIN_SHARED = 100
DEFAULT_TOP = 30

DECLARATION = re.compile(
    r"^(?:private |protected |noncomputable |@\[[^\]]*\]\s*)*(?:lemma|theorem)\s+([A-Za-z0-9_.]+)",
    re.MULTILINE,
)


def normalise(text: str) -> str:
    """Collapse whitespace so indentation-only edits do not hide a copy."""
    return re.sub(r"\s+", " ", text).strip()


def declaration_digests(path: Path, prefix: int = DEFAULT_PREFIX) -> dict[str, str]:
    """Map each declaration name in ``path`` to a hash of its body prefix.

    The declaration's own name is replaced by a placeholder before hashing, so a
    copied block is still detected when the copy renames its lemmas.
    """
    text = path.read_text(encoding="utf-8", errors="ignore")
    matches = list(DECLARATION.finditer(text))
    digests: dict[str, str] = {}
    for index, match in enumerate(matches):
        end = matches[index + 1].start() if index + 1 < len(matches) else len(text)
        raw = text[match.start() : min(end, match.start() + prefix)]
        body = normalise(raw.replace(match.group(1), "*", 1))
        digests[match.group(1)] = hashlib.sha256(body.encode("utf-8")).hexdigest()[:16]
    return digests


def collect(
    root: Path,
    source: Path = DEFAULT_SOURCE,
    min_bytes: int = DEFAULT_MIN_KB * 1024,
    prefix: int = DEFAULT_PREFIX,
) -> dict[str, dict[str, str]]:
    """Scan ``root / source`` and return ``relative path -> name -> digest``."""
    base = root / source
    modules: dict[str, dict[str, str]] = {}
    for path in sorted(base.rglob("*.lean")):
        if ".lake" in path.parts or path.stat().st_size < min_bytes:
            continue
        relpath = path.relative_to(root).as_posix()
        modules[relpath] = declaration_digests(path, prefix)
    return modules


def shared_pairs(
    modules: dict[str, dict[str, str]],
    min_shared: int = DEFAULT_MIN_SHARED,
) -> list[dict[str, object]]:
    """Report module pairs sharing at least ``min_shared`` identical bodies."""
    owners: dict[str, set[str]] = {}
    for module, digests in modules.items():
        for digest in set(digests.values()):
            owners.setdefault(digest, set()).add(module)

    counts: dict[tuple[str, str], int] = {}
    for digest, owners_here in owners.items():
        if len(owners_here) < 2:
            continue
        ordered = sorted(owners_here, key=lambda name: (len(modules[name]), name))
        for smaller, larger in combinations(ordered, 2):
            counts[(smaller, larger)] = counts.get((smaller, larger), 0) + 1

    rows: list[dict[str, object]] = []
    for (smaller, larger), shared in counts.items():
        if shared < min_shared:
            continue
        smaller_decls = len(modules[smaller])
        larger_decls = len(modules[larger])
        rows.append(
            {
                "shared": shared,
                "smaller": smaller,
                "larger": larger,
                "smaller_declarations": smaller_decls,
                "larger_declarations": larger_decls,
                "containment": round(shared / max(1, smaller_decls), 4),
            }
        )
    rows.sort(key=lambda row: (-int(row["shared"]), str(row["smaller"]), str(row["larger"])))
    return rows


def render(rows: list[dict[str, object]], modules: int, min_shared: int, top: int) -> str:
    lines = [f"scanned {modules} modules; {len(rows)} pair(s) share >= {min_shared} bodies"]
    lines.append(f"{'shared':>7} {'containment':>11}  pair")
    for row in rows[:top]:
        lines.append(
            f"{row['shared']:>7} {row['containment']:>10.0%}  {row['smaller']}  <=  {row['larger']}"
        )
    if len(rows) > top:
        lines.append(f"... {len(rows) - top} more pair(s); raise --top to see them")
    return "\n".join(lines)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, default=Path("."), help="repository root (default: current directory)")
    parser.add_argument("--source", type=Path, default=DEFAULT_SOURCE, help="directory to scan, relative to --root")
    parser.add_argument("--min-kb", type=int, default=DEFAULT_MIN_KB, help="skip modules smaller than this")
    parser.add_argument("--prefix", type=int, default=DEFAULT_PREFIX, help="body characters hashed per declaration")
    parser.add_argument("--min-shared", type=int, default=DEFAULT_MIN_SHARED, help="minimum shared bodies per pair")
    parser.add_argument("--top", type=int, default=DEFAULT_TOP, help="how many pairs to print")
    parser.add_argument("--json", type=Path, help="also write the full result as JSON here")
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    root: Path = args.root.resolve()
    source = root / args.source
    if not source.is_dir():
        print(f"error: {source} is not a directory", file=sys.stderr)
        return 2

    modules = collect(root, args.source, args.min_kb * 1024, args.prefix)
    rows = shared_pairs(modules, args.min_shared)
    print(render(rows, len(modules), args.min_shared, args.top))

    if args.json:
        payload = {"modules": len(modules), "pairs": rows}
        args.json.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
