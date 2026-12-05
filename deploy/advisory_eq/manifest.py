"""Input manifest: a batch of statements grouped by parent task.

A manifest names the statements an advisory check should consider; it never
comes from this tool's own judgment. For cut premises the natural source is a
maintainer's desk/database dump assembled into this shape (see
docs/advisory-eq.md, "Feeding real cuts"). Statements are untrusted text and
are validated only for safe embedding (single-line, no command keywords; see
lean_probe.py); Lean probes on a manifest require the OS sandbox
(sandbox.py), never just these text checks.

Schema "advisory-eq/manifest@1":
{
  "schema": "advisory-eq/manifest@1",
  "parents": [
    {
      "parent_task_id": "L-...",            # required, printable [A-Za-z0-9._-]
      "statement": "P",                     # optional, enables premise-vs-parent pairs
      "ancestors": [                        # optional, enables premise-vs-ancestor pairs
        {"task_id": "L-...", "statement": "A"}
      ],
      "candidates": [                       # required, >= 1; the cut premises to review
        {"task_id": "L-...", "statement": "C1"}
      ]
    }
  ]
}
"""

import json
import re

from . import MANIFEST_SCHEMA

_ID_RE = re.compile(r"\A[A-Za-z0-9][A-Za-z0-9._-]{0,127}\Z")
MAX_STATEMENT_LENGTH = 2000  # mirrors register()/validate_children


class ManifestError(ValueError):
    """The manifest is malformed; nothing was checked."""


def _validate_statement(text, where):
    if not isinstance(text, str):
        raise ManifestError(f"{where}: statement must be a string")
    if not text.strip():
        raise ManifestError(f"{where}: statement must not be empty")
    if len(text) > MAX_STATEMENT_LENGTH:
        raise ManifestError(f"{where}: statement longer than {MAX_STATEMENT_LENGTH} chars")


def _validate_id(value, where):
    if not isinstance(value, str) or not _ID_RE.match(value):
        raise ManifestError(f"{where}: bad task id {value!r}")
    return value


def _validate_entry(entry, where):
    if not isinstance(entry, dict):
        raise ManifestError(f"{where}: entry must be an object")
    return entry


def _validate_grouping(group, where):
    imports = group.get("imports", [])
    if not isinstance(imports, list) or any(not isinstance(m, str) for m in imports):
        raise ManifestError(f"{where}: imports must be a list of module name strings")
    if any(not re.match(r"\A[A-Z][A-Za-z0-9_.]*\Z", m) for m in imports):
        raise ManifestError(f"{where}: imports entries must be Lean module names")
    probe = group.get("probe")
    if probe is not None:
        if not isinstance(probe, dict):
            raise ManifestError(f"{where}: probe must be an object")
        bounds = {"timeout_seconds": (1, 600), "max_heartbeats": (100, 10_000_000),
                  "max_rec_depth": (32, 10_000)}
        for key, (low, high) in bounds.items():
            if key in probe:
                value = probe[key]
                if not isinstance(value, int) or isinstance(value, bool) \
                        or not low <= value <= high:
                    raise ManifestError(
                        f"{where}.probe.{key} must be an int in [{low}, {high}]")
    explicit = group.get("explicit_pairs")
    if explicit is not None:
        if not isinstance(explicit, list):
            raise ManifestError(f"{where}: explicit_pairs must be a list")
        for epos, entry in enumerate(explicit, 1):
            ewhere = f"{where}.explicit_pairs[{epos - 1}]"
            if isinstance(entry, list):
                entry = {"pair": entry}
            if not isinstance(entry, dict) or not isinstance(entry.get("pair"), list) \
                    or len(entry["pair"]) != 2 \
                    or any(not isinstance(v, str) for v in entry["pair"]):
                raise ManifestError(f"{ewhere}: pair must be [task_id, task_id]")
            proof = entry.get("iff_proof")
            if proof is not None and (not isinstance(proof, str) or not proof.strip()):
                raise ManifestError(f"{ewhere}: iff_proof must be a non-empty string")


def load_manifest(path):
    """Load and validate a manifest file. Returns the parsed document."""
    with open(path, "r", encoding="utf-8") as handle:
        try:
            doc = json.load(handle)
        except json.JSONDecodeError as exc:
            raise ManifestError(f"{path}: not valid JSON: {exc}") from None
    return parse_manifest(doc, source=str(path))


def parse_manifest(doc, source="<manifest>"):
    """Validate an already-parsed manifest document."""
    if not isinstance(doc, dict):
        raise ManifestError(f"{source}: top level must be an object")
    if doc.get("schema") != MANIFEST_SCHEMA:
        raise ManifestError(f"{source}: schema must be {MANIFEST_SCHEMA!r}")
    parents = doc.get("parents")
    if not isinstance(parents, list) or not parents:
        raise ManifestError(f"{source}: parents must be a non-empty list")
    seen_ids = set()
    for pos, parent in enumerate(parents, 1):
        where = f"{source}: parents[{pos - 1}]"
        _validate_entry(parent, where)
        pid = _validate_id(parent.get("parent_task_id"), f"{where}.parent_task_id")
        if pid in seen_ids:
            raise ManifestError(f"{where}: duplicate parent_task_id {pid!r}")
        seen_ids.add(pid)
        candidates = parent.get("candidates")
        if not isinstance(candidates, list) or not candidates:
            raise ManifestError(f"{where}: candidates must be a non-empty list")
        seen_children = set()
        for cpos, cand in enumerate(candidates, 1):
            cwhere = f"{where}.candidates[{cpos - 1}]"
            _validate_entry(cand, cwhere)
            cid = _validate_id(cand.get("task_id"), f"{cwhere}.task_id")
            if cid in seen_children:
                raise ManifestError(f"{cwhere}: duplicate task_id {cid!r} within parent")
            seen_children.add(cid)
            _validate_statement(cand.get("statement"), f"{cwhere}.statement")
        for key in ("statement", "ancestors"):
            if key in parent and parent[key] is not None:
                if key == "statement":
                    _validate_statement(parent[key], f"{where}.{key}")
                else:
                    if not isinstance(parent[key], list):
                        raise ManifestError(f"{where}.ancestors must be a list")
                    for apos, anc in enumerate(parent[key], 1):
                        awhere = f"{where}.ancestors[{apos - 1}]"
                        _validate_entry(anc, awhere)
                        _validate_id(anc.get("task_id"), f"{awhere}.task_id")
                        _validate_statement(anc.get("statement"), f"{awhere}.statement")
        _validate_grouping(parent, where)
    return doc


def iter_statements(doc):
    """Yield (item_id, statement) for every statement in the manifest."""
    for parent in doc["parents"]:
        pid = parent["parent_task_id"]
        if parent.get("statement"):
            yield pid, parent["statement"]
        for anc in parent.get("ancestors") or []:
            yield anc["task_id"], anc["statement"]
        for cand in parent["candidates"]:
            yield cand["task_id"], cand["statement"]


def load_fixture_manifest():
    """The built-in fixture matrix as a manifest document (see fixtures/)."""
    from pathlib import Path

    fixture_path = Path(__file__).parent / "fixtures" / "fixtures.json"
    with open(fixture_path, "r", encoding="utf-8") as handle:
        doc = json.load(handle)
    return parse_manifest(doc, source=str(fixture_path)), doc


def fixture_expectations(doc):
    """Extract {case: {level, reason}} from the fixture document, if present."""
    out = {}
    for fixture in doc.get("fixtures", []):
        if "expect_level" in fixture:
            out[fixture["case"]] = {
                "level": fixture["expect_level"],
                "reason": fixture.get("expect_reason"),
            }
    return out
