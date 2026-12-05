#!/usr/bin/env python3
"""Cross-check GSP registries, Lean subset, DAG, Markdown links, GFM math syntax, and evidence locks."""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path
from urllib.parse import unquote, urlsplit

from jsonschema import Draft202012Validator

ROOT = Path(__file__).resolve().parent.parent


def load_json(path: str):
    return json.loads((ROOT / path).read_text(encoding="utf-8"))


def validate_schema(data, schema_path: str, label: str):
    schema = load_json(schema_path)
    errors = sorted(Draft202012Validator(schema).iter_errors(data), key=lambda e: list(e.path))
    if errors:
        detail = "\n".join(f"  {list(e.path)}: {e.message}" for e in errors[:20])
        raise AssertionError(f"{label} JSON Schema validation failed:\n{detail}")


def strip_lean_comments(source: str) -> str:
    out = []
    i = 0
    depth = 0
    line_comment = False
    while i < len(source):
        if line_comment:
            if source[i] == "\n":
                line_comment = False
                out.append("\n")
            i += 1
            continue
        if depth:
            if source.startswith("/-", i):
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if source[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if source.startswith("--", i):
            line_comment = True
            i += 2
        elif source.startswith("/-", i):
            depth = 1
            i += 2
        else:
            out.append(source[i])
            i += 1
    return "".join(out)


def check_markdown_links_and_gfm_math(paths: list[Path]) -> tuple[int, int]:
    link_pattern = re.compile(r"\]\(([^)]+)\)")
    inline_math_pattern = re.compile(r"(?<!\\)\$(?!\$)(.+?)(?<!\\)\$")
    checked_links = 0
    missing = []
    math_errors = []

    for path in paths:
        rel = path.relative_to(ROOT).as_posix()
        text = path.read_text(encoding="utf-8")
        for raw in link_pattern.findall(text):
            target = raw.strip().strip("<>")
            parsed = urlsplit(target)
            if parsed.scheme or parsed.netloc or not parsed.path:
                continue
            target_path = ROOT / unquote(parsed.path) if parsed.path.startswith("/") else (path.parent / unquote(parsed.path))
            checked_links += 1
            if not target_path.exists():
                missing.append((rel, raw))

        lines = text.splitlines()
        in_fence = False
        in_display = False
        for idx, ln in enumerate(lines, start=1):
            if re.match(r"^\s*```", ln):
                in_fence = not in_fence
                continue
            if in_fence:
                continue
            if ln.strip() == "$$":
                in_display = not in_display
                continue
            if in_display:
                continue
            no_code = re.sub(r"`[^`]*`", "``", ln)
            # Disallow raw \[ / \( delimiters that GitHub Flavored Markdown does not render
            if re.search(r"\\\[|\\\]|\\\(|\\\)", no_code):
                math_errors.append(f"{rel}:L{idx} raw LaTeX \\[ / \\( delimiter")
            if re.match(r"^\s*>\s*\$\$", ln):
                math_errors.append(f"{rel}:L{idx} blockquote display math > $$")
            no_dd = no_code.replace("$$", "")
            if len(re.findall(r"(?<!\\)\$", no_dd)) % 2 != 0:
                math_errors.append(f"{rel}:L{idx} unbalanced inline $ count")
            is_table = no_code.strip().startswith("|") and no_code.strip().endswith("|")
            for m in inline_math_pattern.finditer(no_code):
                inner = m.group(1)
                if is_table and re.search(r"(?<!\\)\|", inner):
                    math_errors.append(f"{rel}:L{idx} raw pipe | inside table math")
                if re.search(r"\\[%#]|\\\\", inner):
                    math_errors.append(f"{rel}:L{idx} GFM-unsafe escape inside inline $...$: {m.group(0)[:60]}")

    if missing:
        raise AssertionError("Broken local Markdown links:\n" + "\n".join(map(str, missing[:30])))
    if math_errors:
        raise AssertionError("GitHub GFM MathJax hazards detected:\n" + "\n".join(math_errors[:30]))
    return checked_links, len(paths)


def main():
    registry = load_json("data/claim_registry.json")
    dag = load_json("data/dependency_dag.json")
    ledger = load_json("data/open_ledger.json")

    validate_schema(registry, "data/schemas/claim_registry.schema.json", "claim_registry")
    validate_schema(dag, "data/schemas/dependency_dag.schema.json", "dependency_dag")
    validate_schema(ledger, "data/schemas/open_ledger.schema.json", "open_ledger")

    claims = registry["claims"]
    claim_ids = [c["id"] for c in claims]
    claim_set = set(claim_ids)
    assert len(claim_ids) == len(claim_set), "Duplicate ResearchRegistry claim ID"
    assert registry["formalization_registry"]["count"] == len(registry["formalization_registry"]["claim_ids"])

    lean_paths = [
        "lean/GoldbachParity/EarlySpectral.lean",
        "lean/GoldbachParity/OuterStripping.lean",
        "lean/GoldbachParity/HenriotRound8.lean",
        "lean/GoldbachParity/Statements.lean",
    ]
    lean_ids = set()
    for rel in lean_paths:
        source = (ROOT / rel).read_text(encoding="utf-8")
        lean_ids.update(re.findall(r'id\s*:=\s*"([^"]+)"', source))
        code = strip_lean_comments(source)
        if re.search(r"\b(sorry|admit|axiom)\b", code):
            raise AssertionError(f"Lean placeholder declaration found in {rel}")
    formal_ids = set(registry["formalization_registry"]["claim_ids"])
    assert formal_ids == lean_ids, f"FormalizationRegistry/Lean mismatch: JSON-only={formal_ids-lean_ids}, Lean-only={lean_ids-formal_ids}"
    assert formal_ids <= claim_set, "FormalizationRegistry contains a claim absent from ResearchRegistry"

    nodes = set(dag["nodes"])
    assert nodes == claim_set, f"DAG/ResearchRegistry mismatch: DAG-only={nodes-claim_set}, registry-only={claim_set-nodes}"
    indegree = {node: 0 for node in nodes}
    adjacency = {node: [] for node in nodes}
    for edge in dag["edges"]:
        source, target = edge["source"], edge["target"]
        assert source in nodes and target in nodes, f"Unknown DAG endpoint: {source}->{target}"
        adjacency[source].append(target)
        indegree[target] += 1
    queue = [node for node, degree in indegree.items() if degree == 0]
    seen = 0
    while queue:
        node = queue.pop()
        seen += 1
        for target in adjacency[node]:
            indegree[target] -= 1
            if indegree[target] == 0:
                queue.append(target)
    assert seen == len(nodes), f"DAG contains a cycle ({seen}/{len(nodes)} nodes visited)"

    ledger_ids = [item["id"] for item in ledger["open_and_audit_items"]]
    assert len(ledger_ids) == len(set(ledger_ids)), "Duplicate Open Ledger item ID"
    for claim in claims:
        assert (ROOT / claim["doc_ref"]).exists(), f"Missing claim doc_ref: {claim['id']} -> {claim['doc_ref']}"

    for rel in [
        "docs/rounds/R8_independent_closure_and_dispersion_repair.md",
        "docs/rounds/R8_Heath_Brown_TypeII_Coefficient_Recovery.md",
    ]:
        text = (ROOT / rel).read_text(encoding="utf-8")
        referenced = set(re.findall(r"GSP-R8-[A-Z0-9-]+", text))
        unknown = referenced - claim_set
        assert not unknown, f"Unknown Round 8 Claim IDs in {rel}: {sorted(unknown)}"

    lean_round8 = (ROOT / "lean/GoldbachParity/HenriotRound8.lean").read_text(encoding="utf-8")
    assert "zeroFreqActualNormalization" in lean_round8
    assert "zeroFreqExactCancel" not in lean_round8

    md_files = sorted(p for p in ROOT.rglob("*.md") if ".git" not in p.parts)
    checked_links, md_count = check_markdown_links_and_gfm_math(md_files)

    assert registry["epistemic_locks"]["binary_goldbach_proved"] is False
    assert registry["epistemic_locks"]["round8_theorem2b_status"] == "AUDIT-PENDING"
    assert registry["epistemic_locks"]["round8_theorem2a_sharp_status"] == "AUDIT-PENDING"

    print(
        f"[PASS] JSON Schema; ResearchRegistry={len(claims)}; "
        f"FormalizationRegistry={len(formal_ids)}; DAG={len(nodes)} nodes/{len(dag['edges'])} edges acyclic; "
        f"Open Ledger={len(ledger_ids)}; Markdown files={md_count}, links={checked_links}, GFM math clean."
    )


if __name__ == "__main__":
    main()
