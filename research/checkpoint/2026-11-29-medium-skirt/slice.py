"""Make a Lean draft from compiler-recorded source ranges for one theorem."""

import argparse
import os
from collections import defaultdict
from pathlib import Path
import re


IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)")
SCOPE_START = re.compile(r"^(?:noncomputable )?(?:section|namespace)(?:\s+\S+)?\s*$")
SCOPE_END = re.compile(r"^end(?:\s+\S+)?\s*$")
POTENTIAL_EFFECT = re.compile(r"^\s*(?:attribute|export|(?:builtin_)?initialize|syntax|macro|notation)\b")
DECL_PREFIX = re.compile(r"^\s*(?:(?:omit|include|set_option|open|attribute)\b.*\bin\s*$|@\[)")
SELECTIVE_OPEN = re.compile(r"^([ \t]*open[ \t]+[\w.'’]+)[ \t]+\(([\w.'’ \t]+)\)[ \t]*$", re.M)
IDENTIFIER = re.compile(r"[\w'’]+")
SOURCE = Path(os.environ.get("SKIRT_SLICE_SOURCE", Path(__file__).resolve().parent / "z11" / "src"))


def declaration_lines(path, names=None):
    lines = defaultdict(set)
    for row in path.read_text(encoding="utf-8").splitlines():
        module, name, first, _, last, _ = row.split("\t")
        if first != "0" and (names is None or name in names):
            lines[module].update(range(int(first), int(last) + 1))
    return lines


def trim(lines, required, omitted):
    scopes, stack = [], []
    for i, line in enumerate(lines, 1):
        if SCOPE_START.match(line):
            stack.append(i)
        elif SCOPE_END.match(line):
            if not stack:
                break
            scopes.append(range(stack.pop(), i + 1))
    else:
        if not stack:
            for scope in scopes:
                if required.isdisjoint(scope) and not any(
                    i not in omitted and POTENTIAL_EFFECT.match(lines[i - 1]) for i in scope
                ):
                    omitted.update(scope)

    for i in range(len(lines), 0, -1):
        if not DECL_PREFIX.match(lines[i - 1]):
            continue
        following = next((j for j in range(i + 1, len(lines) + 1) if lines[j - 1].strip()), None)
        if following in omitted:
            omitted.add(i)
    return "\n".join(line for i, line in enumerate(lines, 1)
                     if i not in omitted and not IMPORT.match(line))


def generate(root, needed, declarations, namespaces):
    visited = set()
    external = {}
    parts = []

    def visit(module):
        if module in visited:
            return
        visited.add(module)
        source = SOURCE.joinpath(*module.split(".")).with_suffix(".lean")
        if not source.is_file():
            external[module] = None
            return

        lines = source.read_text(encoding="utf-8-sig").splitlines()
        for line in lines:
            match = IMPORT.match(line)
            if match:
                visit(match.group(1))
        if module not in needed:
            return

        omitted = declarations[module] - needed[module]
        body = trim(lines, needed[module], omitted)
        body = re.sub(r"\n{3,}", "\n\n", body).strip()
        parts.append(f"\n-- Source module: {module}\nsection\n{body}\nend\n")

    visit(root)
    header = "\n".join(f"import {module}" for module in external)
    prelude = "\n".join(f"namespace {n}\nend {n}" for n in sorted(set(namespaces)) if n)
    body = "\n".join(parts)
    uses = set(IDENTIFIER.findall(SELECTIVE_OPEN.sub("", body)))

    def filter_open(match):
        available = [n for n in match.group(2).split() if n.rsplit(".", 1)[-1] in uses]
        return f"{match.group(1)} ({' '.join(available)})" if available else ""

    body = SELECTIVE_OPEN.sub(filter_open, body)
    body = re.sub(r"^(open scoped[^\n]*?) LSeries\.notation(?=\s|$)", r"\1", body, flags=re.M)
    body = re.sub(r"^open scoped[ \t]*$", "", body, flags=re.M)
    return header + "\n\n" + prelude + "\n" + body


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("root", help="Original Lean module to start from")
    cli.add_argument("needed", type=Path)
    cli.add_argument("declarations", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("--namespaces", type=Path)
    cli.add_argument("--retain", action="append", default=[])
    args = cli.parse_args()
    needed = declaration_lines(args.needed)
    for module, lines in declaration_lines(args.declarations, set(args.retain)).items():
        needed[module].update(lines)
    namespaces = args.namespaces.read_text(encoding="utf-8").splitlines() if args.namespaces else []
    draft = generate(args.root, needed, declaration_lines(args.declarations), namespaces)
    args.output.write_text(draft, encoding="utf-8")
    print(f"Draft bytes: {args.output.stat().st_size}")


if __name__ == "__main__":
    main()
