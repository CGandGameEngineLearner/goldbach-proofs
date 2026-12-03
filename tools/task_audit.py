#!/usr/bin/env python3
"""Offline audit of the Goldbach task desk: frozen statements and degenerate cuts.

Content-addressed cut tasks reveal their frozen statement only in the claim
receipt, so choosing a candidate currently means spending a lease first.  Every
accepted cut, however, is merged as ``lean/Conjectures/Cuts/Cut<key>.lean``:
its hypothesis binders hold the child statements and its conclusion is the
parent statement.  Every proven task is merged as ``Task<key>.lean`` whose
conclusion is the task statement.  The task id is content-addressed,

    L-<problem>-cut-<sha256(problem + "\\n" + statement)[:24]>

so those merged modules rebuild the id -> statement map without asking the desk
anything.  This script exposes that map (``statements``) and flags cuts whose
single premise already implies the parent (``duplicates``), the shape recorded
for L-goldbach-cut-6d5aa254cb1b84ecc9cf48aa in Discussion #7423.

Usage
-----
    python tools/task_audit.py statements --ids pool.json --json recovered.json
    python tools/task_audit.py statements --ids ids.txt --stats
    python tools/task_audit.py duplicates --json duplicates.json
    python tools/task_audit.py duplicates --problem square-packing

``--ids`` accepts the JSON document printed by ``tools/goldbach.py tasks`` or a
plain text file with one id per line.  Exit code is 1 when ``duplicates`` finds
a cut worth reviewing, 0 otherwise.

The analysis is syntactic.  A flagged cut is a review candidate, not a verdict:
open the cut file and check the guard lists the report prints.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

DEFAULT_PROBLEM = "goldbach"
DEFAULT_REPO = Path(__file__).resolve().parent.parent
CUTS = Path("lean") / "Conjectures" / "Cuts"
# Identifier characters from Lean 4.36's isIdFirst / isIdRest.
LEAN_LETTER = (r"A-Za-z_À-ÖØ-öø-ſα-κμ-ωΑ-Ο\u03a1-\u03a2Τ-Ωϊ-ϻ"
               r"\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f")
LEAN_IDENT_REST = rf"{LEAN_LETTER}0-9'!?₀-₉ₐ-ₜᵢ-ᵪⱼ"
ESCAPED_IDENT = r"«[^»]*»"
IDENT_COMPONENT = rf"(?:[{LEAN_LETTER}][{LEAN_IDENT_REST}]*|{ESCAPED_IDENT})"
QUALIFIED_IDENT = rf"{IDENT_COMPONENT}(?:\.{IDENT_COMPONENT})*"
COMMAND_RE = re.compile(
    rf"^(?P<indent>[ \t]*)(?:theorem\s+(?P<name>{QUALIFIED_IDENT})"
    r"|(?:(?:noncomputable|public)[ \t]+)*(?P<scope>namespace|section|mutual|end)(?=\s|$))",
    re.MULTILINE)
SCOPE_NAME = re.compile(rf"\s+({QUALIFIED_IDENT})")
# These declarations bound the proof search even when they are not audit targets.
OTHER_DECLARATION = re.compile(
    r"^[ \t]*(?:(?:public|private|protected|noncomputable|nonrec|unsafe|partial|local|scoped)[ \t]+)*"
    r"(?:def|abbrev|opaque|axiom|theorem|lemma|example|instance|inductive|structure|class)(?=\s|$)",
    re.MULTILINE)
# An apostrophe after an identifier is part of its spelling.
CHAR_LITERAL = (rf"(?<![{LEAN_IDENT_REST}])'"
                r"(?:[^'\\\r\n]|\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[^\r\n]))'")
LEXICAL_SPAN = re.compile(rf'{ESCAPED_IDENT}|{CHAR_LITERAL}|/-|--[^\n]*|"(?:\\.|[^"\\])*"', re.DOTALL)
BLOCK_DELIMITER = re.compile(r"/-|-/")
# Match the longer ASCII operator before its bind-arrow prefix.
HEADER_TOKEN = re.compile(rf":=|←|<->|<-|=>|(?<![|<])\|(?![|>])|[()\[\]{{}}λ]|\.?{QUALIFIED_IDENT}")
DIGIT = re.compile(r"\d+(?:\.\d+)?(?:e-?\d+)?")
# A binder starts with an identifier, never with a quantifier or a parenthesis
# (``∀ (x : ℝ), …`` and ``(x : ℝ)`` both contain " : " but are not binders).
BINDER_NAME = re.compile(r"^([A-Za-z_][\w'!?₀-₉ₐ-ₜ]*)\s*:\s+")

# Classification of a premise whose conclusion is the parent conclusion.
RESTATES = "restates_parent"
IMPLIES = "premise_implies_parent"
STRENGTHENS = "premise_strengthens_parent"
SAME_CONCLUSION = "same_conclusion_different_guards"
NUMERIC = "numeric_variant_of_parent"
SERIES = "numeric_instance_series"
DUPLICATE = "duplicate_premise"


# --------------------------------------------------------------------------- #
# theorem / statement extraction
# --------------------------------------------------------------------------- #



def _syntax_text(text: str):
    """Mask literals and comments and keep quoted names opaque at the same offsets."""
    parts = []
    start = 0
    while token := LEXICAL_SPAN.search(text, start):
        end = token.end()
        if token.group() == "/-":
            depth = 1
            for delimiter in BLOCK_DELIMITER.finditer(text, end):
                depth += 1 if delimiter.group() == "/-" else -1
                if depth == 0:
                    end = delimiter.end()
                    break
            else:
                end = len(text)
        parts.append(text[start:token.start()])
        span = text[token.start():end]
        if span.startswith("«"):
            parts.append("«" + "_" * (len(span) - 2) + "»")
        else:
            parts.append(re.sub(r"[^\r\n]", " ", span))
        start = end
    return "".join(parts) + text[start:]


def _theorem_declarations(text: str, syntax: str):
    """Yield explicit theorem headers and their names in the current namespace."""
    # A dotted scope name opens one scope per component. Sections and mutual
    # blocks contribute nothing to the namespace used for declaration names.
    scopes: list[str | None] = []
    for command in COMMAND_RE.finditer(syntax):
        scope = command.group("scope")
        if scope:
            start = end = command.end()
            argument = None if scope == "mutual" else SCOPE_NAME.match(syntax, end)
            if argument:
                # Lean requires a scope name to start to the right of its command.
                # Looking ahead leaves a following indented command in the scan.
                column = argument.start(1) - syntax.rfind("\n", 0, argument.start(1)) - 1
                if column > len(command.group("indent")):
                    start, end = argument.span(1)
        else:
            start, end = command.span("name")
        # A dot inside «…» belongs to that component of the original name.
        parts = [p.removeprefix("«").removesuffix("»")
                 for p in re.findall(IDENT_COMPONENT, text[start:end])]
        if scope == "namespace":
            scopes.extend(parts)
        elif scope in ("section", "mutual"):
            scopes.extend([None] * (len(parts) or 1))
        elif scope == "end":
            del scopes[-(len(parts) or 1):]
        elif parts[0] == "_root_":
            yield command, parts[1:]
        else:
            yield command, [s for s in scopes if s is not None] + parts


def _strip_outer(text: str, *, mask_non_code: bool = False):
    """Drop one or more parentheses that wrap the *whole* text."""
    text = text.strip()
    while text.startswith("(") and text.endswith(")"):
        depth = 0
        wraps = True
        syntax = _syntax_text(text) if mask_non_code else text
        for i, char in enumerate(syntax):
            if char == "(":
                depth += 1
            elif char == ")":
                depth -= 1
                if depth == 0 and i != len(text) - 1:
                    wraps = False
                    break
        if not wraps or depth != 0:
            break
        text = text[1:-1].strip()
    return text


def _proof_start(syntax: str, start: int, end: int):
    """Locate the declaration's ``:=`` outside binders and local definitions."""
    depth = 0
    bindings = []
    for token in HEADER_TOKEN.finditer(syntax, start, end):
        value = token.group()
        if value in ("(", "[", "{"):
            depth += 1
        elif value in (")", "]", "}"):
            depth -= 1
        elif depth == 0:
            if value in ("let", "letI", "have", "haveI"):
                bindings.append("signature")
            elif value in (":=", "←", "<-"):
                if bindings:
                    bindings.pop()
                elif value == ":=":
                    return token.start()
            elif bindings:
                # An equation arm supplies the binding's value with ``| ... =>``.
                # A match or lambda in the signature can also contain those tokens.
                if value in ("match", "fun", "λ"):
                    bindings[-1] = "term"
                elif value == "|" and bindings[-1] == "signature":
                    bindings[-1] = "pattern"
                elif value == "=>" and bindings[-1] == "pattern":
                    bindings.pop()
    return None


def parse_theorem(text: str, stem: str | None = None, *, allow_missing_conclusion: bool = False):
    """Return ``(name, hypotheses, conclusion)`` for the module's theorem.

    When supplied, ``stem`` identifies the registered declaration. Without it,
    the first theorem is used, as for legacy single-declaration cut files.
    This scans line-start commands and explicit type headers. Declaration
    macros and comments between binders are outside the supported header format.
    With ``allow_missing_conclusion``, complete binders can be returned with an
    empty conclusion when the proof separator cannot be located.
    Binders are the consecutive parenthesised groups after the theorem name; the
    conclusion is everything after the following ``:``.  Reading the conclusion
    as "the last depth-0 group" is wrong whenever the type is not parenthesised
    as a whole: ``: ∀ ε, (0 : ℝ) < ε → …`` would yield ``0 : ℝ`` instead of the
    statement.  ``hypotheses`` keeps the binder name (``"h1 : ..."``);
    :func:`statement_type` drops it.
    """
    syntax = _syntax_text(text)
    declarations = list(_theorem_declarations(text, syntax))
    if not declarations:
        return None
    match, _ = declarations[0]
    # A standalone cut can have a handwritten name. Proven Task modules use
    # the registered module name, sometimes shortened inside its namespace.
    if stem and (stem.startswith("Task") or len(declarations) > 1):
        qualified = ["Conjectures", "Cuts", stem]
        targets = [m for m, name in declarations if name == qualified]
        if len(targets) != 1:
            return None
        match = targets[0]
    next_command = COMMAND_RE.search(syntax, match.end())
    end = next_command.start() if next_command else len(text)
    if next_declaration := OTHER_DECLARATION.search(syntax, match.end(), end):
        end = next_declaration.start()
    hypotheses = []
    i = match.end()
    while True:
        while i < end and text[i] in " \n\t\r":
            i += 1
        if i >= end or text[i] not in "({[":
            break
        opener = text[i]
        closer = {"(": ")", "{": "}", "[": "]"}[opener]
        depth = 0
        j = i
        while j < end:
            if syntax[j] == opener:
                depth += 1
            elif syntax[j] == closer:
                depth -= 1
                if depth == 0:
                    break
            j += 1
        if j >= end or depth != 0:
            return None
        hypotheses.append(text[i + 1:j])
        i = j + 1
    if i >= end or text[i] != ":" or text.startswith(":=", i):
        return None
    start = i + 1
    proof = _proof_start(syntax, start, end)
    conclusion = "" if proof is None else _strip_outer(text[start:proof], mask_non_code=True)
    if not conclusion and not (allow_missing_conclusion and hypotheses):
        return None
    return text[match.start("name"):match.end("name")], hypotheses, conclusion


def statement_type(binder: str):
    """``"h1 : ∀ n, P n"`` -> ``"∀ n, P n"``; unchanged when there is no binder.

    Only a leading identifier separated by ``" : "`` counts as a binder: a type
    like ``∀ (x : ℝ), …`` must not be truncated at its own ``" : "``.
    """
    match = BINDER_NAME.match(binder)
    return binder[match.end():] if match else binder


def collapse(text: str):
    return " ".join(text.split())


def statement_variants(text: str):
    """Text forms a desk statement may take, most literal first.

    The desk hashes the statement string it received; merged files are written
    by contributors, so binder names, surrounding whitespace and line breaks
    differ.  Trying the plain, stripped, whitespace-collapsed and
    binder-stripped forms covers the forms actually merged here; statements
    rewritten more deeply are reported as missing rather than guessed.
    """
    variants = []

    def add(label, candidate):
        if candidate and candidate.strip():
            for known, _ in variants:
                if known == candidate:
                    return
            variants.append((label, candidate))

    add("raw", text)
    add("strip", text.strip())
    add("collapse", collapse(text))
    binder = BINDER_NAME.match(text)
    if binder:
        tail = text[binder.end():]
        add("type", tail)
        add("type_strip", tail.strip())
        add("type_collapse", collapse(tail))
    return variants


def task_id(problem: str, statement: str):
    digest = hashlib.sha256((problem + "\n" + statement).encode()).hexdigest()[:24]
    return f"L-{problem}-cut-{digest}"


# --------------------------------------------------------------------------- #
# id -> statement index
# --------------------------------------------------------------------------- #


def build_index(repo: Path, problem: str = DEFAULT_PROBLEM):
    """Map task id -> ``{kind, file, theorem, statement, label}`` from merged cuts.

    ``kind`` is ``"cut"`` for a parent statement (a ``Cut<key>.lean`` conclusion)
    and ``"premise"`` for a child statement (a hypothesis inside a cut file).
    Premises share the conclusion of the theorem that proves them, so the same
    statement text is normally indexed once.
    """
    cuts = repo / CUTS
    if not cuts.is_dir():
        raise SystemExit(f"No cut directory at {cuts}; pass --repo <checkout>.")
    index = {}
    for path in sorted(cuts.glob("*.lean")):
        if not (path.stem.startswith("Cut") or path.stem.startswith("Task")):
            continue
        try:
            text = path.read_text(encoding="utf-8").replace("\r\n", "\n")
        except (OSError, UnicodeDecodeError):
            continue
        parsed = parse_theorem(text, path.stem, allow_missing_conclusion=True)
        if parsed is None:
            continue
        name, hypotheses, conclusion = parsed
        kind = "cut" if path.stem.startswith("Cut") else "premise"
        for label, variant in statement_variants(conclusion):
            index.setdefault(task_id(problem, variant), {
                "kind": kind, "file": path.name, "theorem": name,
                "statement": variant.strip(), "label": label,
            })
        for binder in hypotheses:
            for label, variant in statement_variants(statement_type(binder)):
                index.setdefault(task_id(problem, variant), {
                    "kind": "premise", "file": path.name, "theorem": name,
                    "statement": variant.strip(), "label": label,
                })
    return index


def _read_ids(path: Path):
    """Read task ids from the desk's ``tasks`` JSON or a one-per-line file."""
    try:
        text = path.read_text(encoding="utf-8")
    except OSError as error:
        raise SystemExit(f"Cannot read --ids file: {error}") from None
    try:
        payload = json.loads(text)
    except ValueError:
        return [line.strip() for line in text.splitlines() if line.strip()]
    if isinstance(payload, dict) and isinstance(payload.get("tasks"), list):
        return [item["id"] for item in payload["tasks"] if isinstance(item, dict) and "id" in item]
    if isinstance(payload, list):
        return [item["id"] if isinstance(item, dict) else str(item) for item in payload]
    raise SystemExit("--ids JSON must be the desk tasks document or a list of ids.")


# --------------------------------------------------------------------------- #
# degenerate cut detection
# --------------------------------------------------------------------------- #


def split_arrows(text: str):
    """Split a statement into top-level ``→`` components (depth aware)."""
    parts = []
    depth = 0
    start = 0
    for i, char in enumerate(text):
        if char in "([{":
            depth += 1
        elif char in ")]}":
            depth -= 1
        elif char == "→" and depth == 0:
            parts.append(text[start:i])
            start = i + 1
    parts.append(text[start:])
    return [part.strip() for part in parts if part.strip()]


def split_universals(text: str):
    """Split leading ``∀ …,`` binders from the body, returning ``(guards, body)``."""
    guards = []
    rest = text.strip()
    while rest.startswith("∀"):
        depth = 0
        comma = -1
        for i, char in enumerate(rest[1:], 1):
            if char in "([{":
                depth += 1
            elif char in ")]}":
                depth -= 1
            elif char == "," and depth == 0:
                comma = i
                break
        if comma < 0:
            break
        guards.append(rest[:comma])
        rest = rest[comma + 1:].strip()
    return guards, rest


def telescope(text: str):
    """Return ``(guards, body)`` for a statement.

    Guards are the leading ``∀`` binders plus every ``→`` component except the
    last; the body is the final component.  This is the shape the desk's cuts
    use: ``∀ … , guard → guard → conclusion``.
    """
    universal, rest = split_universals(_strip_outer(text))
    components = split_arrows(rest)
    if not components:
        return universal, ""
    return universal + components[:-1], components[-1]


def _guards_norm(guards):
    return {collapse(guard) for guard in guards}


def _digits(text):
    return DIGIT.sub("#", collapse(text))


def _is_plain_statement(text: str):
    """Reject premise texts that are tactic blocks rather than propositions.

    Some older cuts wrote ``(h₁ : by classical … exact …)``; splitting those on
    arrows yields noise, so the audit only classifies plain propositions.
    """
    stripped = text.strip()
    return not (stripped.startswith("by") or ":=" in stripped or "\nby" in stripped)


def analyze_cuts(repo: Path, problem: str = DEFAULT_PROBLEM):
    """Flag cuts whose single premise already implies the parent statement."""
    index = build_index(repo, problem)
    cuts = repo / CUTS
    findings = []
    for path in sorted(cuts.glob("Cut*.lean")):
        try:
            text = path.read_text(encoding="utf-8").replace("\r\n", "\n")
        except (OSError, UnicodeDecodeError):
            continue
        parsed = parse_theorem(text, path.stem)
        if parsed is None:
            continue
        name, hypotheses, conclusion = parsed
        if not _is_plain_statement(conclusion):
            continue
        parent_key = path.stem[len("Cut"):]
        parent_guards, parent_body = telescope(conclusion)
        parent_set = _guards_norm(parent_guards)
        premises = []
        for position, binder in enumerate(hypotheses, 1):
            premise = statement_type(binder)
            if not _is_plain_statement(premise):
                continue
            guards, body = telescope(premise)
            guard_set = _guards_norm(guards)
            reason = None
            if collapse(body) == collapse(parent_body):
                if guard_set == parent_set:
                    reason = RESTATES
                elif guard_set < parent_set:
                    reason = IMPLIES
                elif guard_set > parent_set:
                    reason = STRENGTHENS
                else:
                    reason = SAME_CONCLUSION
            elif _digits(body) == _digits(parent_body):
                reason = NUMERIC
            child_ids = sorted({
                task_id(problem, variant)
                for _, variant in statement_variants(premise)
                if task_id(problem, variant) in index
            })
            premises.append({"position": position, "statement": premise, "guards": guards,
                             "body": body, "child_ids": child_ids})
            if reason in (RESTATES, IMPLIES, NUMERIC):
                findings.append({
                    "kind": reason, "cut": path.name, "parent_key": parent_key,
                    "theorem": name, "position": position,
                    "parent_guards": parent_guards, "premise_guards": guards,
                    "parent_body": parent_body, "premise_body": body,
                    "child_ids": child_ids,
                })
        # The desk refuses cuts whose premises differ only by numerals; report
        # merged cuts that predate that guard (see reductions.register).  One
        # finding per cut keeps the report readable: a residue-class split of a
        # single template yields many pairwise matches.
        repeated = {}
        for premise in premises:
            key = (_digits(" ".join(premise["guards"])), _digits(premise["body"]))
            repeated.setdefault(key, []).append(premise)
        for group in repeated.values():
            if len(group) < 2:
                continue
            by_text = {}
            for premise in group:
                by_text.setdefault(premise["statement"].strip(), []).append(premise)
            kinds = {DUPLICATE if len(texts) > 1 else SERIES for texts in by_text.values()}
            child_ids = sorted({ident for premise in group for ident in premise["child_ids"]})
            findings.append({
                "kind": DUPLICATE if DUPLICATE in kinds else SERIES,
                "cut": path.name, "parent_key": parent_key, "theorem": name,
                "positions": [premise["position"] for premise in group],
                "child_ids": child_ids,
            })
    return findings, index


# --------------------------------------------------------------------------- #
# driver
# --------------------------------------------------------------------------- #


def run(args):
    repo = Path(args.repo).resolve()
    if args.action == "statements":
        index = build_index(repo, args.problem)
        ids = _read_ids(Path(args.ids))
        recovered = {ident: index[ident] for ident in ids if ident in index}
        missing = [ident for ident in ids if ident not in index]
        if args.json:
            Path(args.json).write_text(json.dumps(recovered, ensure_ascii=False, indent=1),
                                       encoding="utf-8")
        print(f"indexed {len(index)} ids from {repo / CUTS}")
        print(f"requested {len(ids)}, recovered {len(recovered)}, missing {len(missing)}")
        if args.stats:
            kinds = {}
            for item in recovered.values():
                kinds[item["kind"]] = kinds.get(item["kind"], 0) + 1
            print("recovered by kind:", ", ".join(f"{k}={v}" for k, v in sorted(kinds.items())))
        shown = missing if args.verbose else missing[:20]
        for ident in shown:
            print(f"  missing {ident}")
        if len(missing) > len(shown):
            print(f"  ... and {len(missing) - len(shown)} more missing (use --verbose to list them)")
        return 0
    findings, _ = analyze_cuts(repo, args.problem)
    premise_level = [item for item in findings if item["kind"] in (RESTATES, IMPLIES, NUMERIC)]
    for item in findings[:args.limit]:
        if item["kind"] in (SERIES, DUPLICATE):
            print(f"{item['kind']:28s} {item['cut']} positions {item['positions']}")
            if item["child_ids"]:
                print(f"    task ids      : {', '.join(item['child_ids'])}")
            continue
        print(f"{item['kind']:28s} {item['cut']} premise {item['position']}")
        print(f"    parent guards : {item['parent_guards']}")
        print(f"    premise guards: {item['premise_guards']}")
        if item["child_ids"]:
            print(f"    task ids      : {', '.join(item['child_ids'])}")
    if len(findings) > args.limit:
        print(f"... {len(findings) - args.limit} more finding(s); use --json for the full list")
    if args.json:
        Path(args.json).write_text(json.dumps(findings, ensure_ascii=False, indent=1),
                                   encoding="utf-8")
    print(f"flagged {len(findings)} cut(s): {len(premise_level)} premise-level, "
          f"{len(findings) - len(premise_level)} repeated-premise series")
    return 1 if premise_level else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--repo", default=str(DEFAULT_REPO),
                        help="checkout root holding lean/Conjectures/Cuts (default: repo root)")
    parser.add_argument("--problem", default=DEFAULT_PROBLEM,
                        help="desk slug used in the id hash (default: goldbach)")
    actions = parser.add_subparsers(dest="action", required=True)
    statements = actions.add_parser("statements", help="recover frozen statements for task ids")
    statements.add_argument("--ids", required=True,
                            help="desk tasks JSON or a file with one task id per line")
    statements.add_argument("--json", help="write the recovered id -> statement map here")
    statements.add_argument("--stats", action="store_true", help="print a per-kind summary")
    statements.add_argument("--verbose", action="store_true",
                            help="list every id that could not be recovered")
    duplicates = actions.add_parser("duplicates", help="flag degenerate cuts")
    duplicates.add_argument("--json", help="write the findings here")
    duplicates.add_argument("--limit", type=int, default=40,
                            help="print at most this many findings (default 40)")
    args = parser.parse_args()
    return run(args)


if __name__ == "__main__":
    sys.exit(main())
