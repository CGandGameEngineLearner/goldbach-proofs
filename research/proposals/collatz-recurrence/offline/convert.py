"""Offline Collatz review drafts. Python 3.10+, no HTTP, no credentials."""
from __future__ import annotations

import argparse
import graphlib
import hashlib
import json
from pathlib import Path
import re
import sys
from urllib.parse import urlsplit

DESK = "collatz"
INVISIBLE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f\u200b-\u200f\u202a-\u202e\u2060-\u2069\ufeff]")
ID = re.compile(r"L-collatz-[a-z0-9]+(?:-[a-z0-9]+)*")
RID = re.compile(r"[a-z0-9][a-z0-9-]{0,63}")


def need(condition, message):
    if not condition:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for k, v in pairs:
        need(k not in result, f"duplicate key {k}")
        result[k] = v
    return result


def read(path):
    return json.loads(path.read_bytes().decode("utf-8-sig"), object_pairs_hook=unique)


def encode(data):
    return (json.dumps(data, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def expand_catalogue(data):
    """Accept a complete compact HTTP response or the expanded CLI snapshot."""
    if "gaps" in data:
        need(not any(k in data for k in ("manifest", "manifest_sha256", "proved")),
             "ambiguous compact and expanded snapshot")
        return data
    rows, done = data.get("manifest"), data.get("proved")
    need(isinstance(rows, list) and isinstance(done, list),
         "use a full compact response without known_manifest or a CLI snapshot")
    calculated = digest(json.dumps(rows, separators=(",", ":")).encode())
    need(calculated == data.get("manifest_sha256"), "compact manifest digest mismatch")
    need(all(isinstance(r, list) and len(r) == 3 and type(r[1]) is bool for r in rows),
         "unexpected manifest row")
    need(all(type(i) is int and 0 <= i < len(rows) for i in done) and len(done) == len(set(done)),
         "invalid proved index")
    finished = set(done)
    return {"catalogue_revision": data["catalogue_revision"],
            "gaps": [{"id": r[0], "generated": r[1], "statement_sha256": r[2], "proved": i in finished}
                     for i, r in enumerate(rows)]}


def clean(s, key, limit=None):
    need(isinstance(s, str) and s and s == s.strip() and not INVISIBLE.search(s),
         f"{key}: empty, invisible characters, or surrounding whitespace")
    need(not limit or len(s) <= limit, f"{key}: exceeds {limit} characters")
    return s


def labels(obj, key, limit=None):
    need(set(obj) == {"zh", "en"}, f"{key}: need zh/en")
    return {lang: clean(obj[lang], key + "." + lang, limit) for lang in ("zh", "en")}


def check_url(s, key, material=False):
    parts = urlsplit(clean(s, key, 500 if material else None))
    need(parts.hostname and not parts.username and not parts.password and
         (s.startswith("https://") or (material and s.startswith("http://"))) and
         not any(ch.isspace() for ch in s), f"{key}: invalid URL")


def location(tid):
    parts = tid.removeprefix("L-collatz-").split("-")
    stem = "".join(("Part" if i and p.isdigit() and parts[i-1].isdigit() else "")
                   + p.capitalize() for i, p in enumerate(parts))
    return {"module": "Conjectures.Collatz." + stem, "file": f"lean/Conjectures/Collatz/{stem}.lean"}


def check_goal(stmt, tid):
    clean(stmt, tid, 8000)
    need(not re.search(r'["«»]|\b(sorry|admit|axiom|unsafe|opaque)\b', stmt), tid + ": forbidden token")
    stack = []
    for c in stmt:
        if c in "([{":
            stack.append(")]}"["([{".index(c)])
        elif c in ")]}":
            need(stack and stack.pop() == c, tid + ": mismatched delimiters")
    need(not stack, tid + ": unclosed delimiter")


def ordered_routes(profile, routes):
    live = {r["id"]: r["feeds"] for r in profile["routes"] if r["status"] == "approved"}
    drafts = {}
    for r in routes:
        rid = r["id"]
        need(set(r) <= {"id", "title", "description", "feeds"}, rid + ": unexpected route key")
        need(RID.fullmatch(rid) and rid not in live and rid not in drafts, rid + ": invalid or existing route")
        payload = {"desk": DESK, "id": rid}
        for k, n in (("title", 160), ("description", 2000)):
            payload.update({k + "_" + lang: val for lang, val in labels(r[k], rid + "." + k, n).items()})
        feeds = r.get("feeds", [])
        need(isinstance(feeds, list) and len(feeds) == len(set(feeds)), rid + ": invalid feeds")
        drafts[rid] = {**payload, "feeds": feeds}
    graph = {**live, **{k: r["feeds"] for k, r in drafts.items()}}
    for key, targets in graph.items():
        need(set(targets) <= graph.keys(), key + ": unknown feed target")
    return [drafts[k] for k in graphlib.TopologicalSorter(graph).static_order() if k in drafts], set(graph)


def materials_patch(profile, additions):
    need(isinstance(additions, list), "materials must be an array")
    if not additions:
        return None
    merged = profile["materials"].copy()
    for item in additions:
        need(set(item) == {"zh", "en", "url"}, "unexpected material key")
        for lang in ("zh", "en"):
            clean(item[lang], "material." + lang, 200)
        check_url(item["url"], "material.url", True)
        if item in merged:
            continue
        need(not any(m["url"] == item["url"] for m in merged), "material URL already has a different label")
        merged.append(item)
    need(len(merged) <= 16, "materials exceed 16")
    if merged == profile["materials"]:
        return None
    for lang in ("zh", "en"):
        need(profile["background_" + lang] and profile["description_" + lang] == profile["summary_" + lang],
             "server could also normalize background/description, review manually")
    return {"materials": merged}


def make_task(t, extra, routes):
    tid = t["id"]
    need(ID.fullmatch(tid) and len(tid) <= 64, tid + ": invalid ID")
    need(t["route"] in routes, tid + ": undeclared route")
    need(set(extra) <= {"role", "visibility", "challenge_only", "imports", "points_base"},
         tid + ": unexpected supplemental key")
    need(extra.get("imports", []) == [], tid + ": this offline profile only supports self-contained goals")
    check_goal(t["statement"], tid)
    check_url(t["source"], tid + ".source")
    deps = t["depends_on"]
    need(isinstance(deps, list) and len(deps) == len(set(deps)), tid + ": invalid dependencies")
    row = {"id": tid, "desk": DESK, "route_id": t["route"], **location(tid), "statement": t["statement"],
           "plain_statement": labels(t["plain_statement"], tid + ".plain_statement"),
           "brief": labels(t["brief"], tid + ".brief"), "source": t["source"],
           "program": clean(t["program"], tid + ".program"), "depends_on": deps, "imports": [],
           "role": extra.get("role", "lemma"), "challenge_only": extra.get("challenge_only", False),
           "visibility": extra.get("visibility", "public")}
    need(row["role"] in ("lemma", "conditional", "target", "endpoint"), tid + ": invalid role")
    need(type(row["challenge_only"]) is bool, tid + ": invalid challenge_only")
    # The server omits false in its normalized draft. The optional CLI comparer
    # requires every sent field to be present in that draft.
    if not row["challenge_only"]:
        del row["challenge_only"]
    need(row["visibility"] in ("public", "reserve"), tid + ": invalid visibility")
    if "points_base" in extra:
        p = extra["points_base"]
        need(type(p) is int and 1 <= p <= 500, tid + ": points_base outside publisher range")
        row["points_base"] = p
    return row


def schedule(tasks, known, size):
    """Prefer ordinary tasks. Keep each payload within one route and one pool."""
    def pool(row):
        return bool(row.get("challenge_only"))
    initial = set(known)
    done = initial.copy()
    # Group independent starters first, preserving input order within each class.
    def priority(row):
        return pool(row), not set(row["depends_on"]) <= initial
    pending = {t["id"]: t for t in sorted(tasks.values(), key=priority)}
    while pending:
        batch = []
        available = done
        for _ in range(size):
            ready = next((r for r in pending.values()
                          if (not batch or (r["route_id"] == batch[0]["route_id"]
                                            and pool(r) == pool(batch[0])))
                          and set(r["depends_on"]) <= available), None)
            if not ready:
                break
            batch.append(pending.pop(ready["id"]))
            # A starter batch may use its own preceding rows, never another
            # new batch. This keeps all such batches independently reviewable.
            if len(batch) == 1 and set(ready["depends_on"]) <= initial:
                available = initial.copy()
            available.add(ready["id"])
            done.add(ready["id"])
        need(batch, "dependency cycle or unknown prerequisite among " + ", ".join(pending))
        yield {"desk": DESK, "tasks": batch}


def build(changes, supp, profile, catalogue, size):
    need(1 <= size <= 64, "batch size must be 1..64")
    need(profile["slug"] == DESK and profile["origin"] == "dynamic" and profile["visibility"] == "public",
         "expected existing public dynamic collatz profile")
    need(not profile.get("verification"), "nonstandard verification policy requires manual review")
    need(set(supp) <= {"routes", "tasks", "materials"}, "unexpected supplement field")
    routes, declared = ordered_routes(profile, supp["routes"])
    patch = materials_patch(profile, supp.get("materials", []))
    known = {r["id"]: r for r in catalogue["gaps"]}
    need(len(known) == len(catalogue["gaps"]) == profile["total_tasks"], "inconsistent snapshot counts")
    need(all(ID.fullmatch(k) and re.fullmatch("[a-f0-9]{64}", v["statement_sha256"])
             for k, v in known.items()), "invalid Collatz catalogue")
    modules = {location(tid)["module"].casefold() for tid in known}
    hashes = {r["statement_sha256"] for r in known.values()}
    extras, tasks, info, sources, cautions = supp.get("tasks", {}), {}, {}, {}, []
    for doc in changes:
        req, parent = doc["request_id"], doc["parent"]
        need(doc["version"] == 1 and doc["problem"] == DESK and req not in sources,
             "wrong schema, desk, or duplicate request_id")
        need(doc["base_revision"] == catalogue["catalogue_revision"],
             req + ": public catalogue revision changed, compare and re-review")
        need(parent["id"] in known and known[parent["id"]]["statement_sha256"] == parent["statement_sha256"],
             req + ": parent hash/ID mismatch")
        sources[req] = {"parent": parent, "base_revision": doc["base_revision"]}
        for t in doc["tasks"]:
            tid = t["id"]
            need(tid not in known and tid not in tasks, tid + ": duplicate or existing ID")
            row = make_task(t, extras.get(tid, {}), declared)
            loc = location(tid)
            module = loc["module"].casefold()
            sha = digest(row["statement"].encode())
            need(module not in modules and sha not in hashes, tid + ": module/file or statement collision")
            modules.add(module)
            hashes.add(sha)
            tasks[tid] = row
            info[tid] = {"request_id": req, **loc, "statement_sha256": sha,
                         "characters": len(row["statement"]), "utf8_bytes": len(row["statement"].encode())}
            if t["assumptions"] or t["parallel"] is not True or t.get("reductions"):
                cautions.append(tid + ": review v1 assumptions, parallel and reductions separately")
            if info[tid]["utf8_bytes"] > 8000:
                cautions.append(tid + ": exceeds optional research-loop byte limit")
    need(tasks and set(extras) <= tasks.keys(), "no tasks or unknown supplemental task ID")
    for req, doc in zip(sources, changes):
        for link in doc["links"]:
            refs = set(link["inputs"]) | {link["output"]}
            if "bridge" in link:
                refs.add(link["bridge"])
            need(refs <= known.keys() | tasks.keys(), req + ": unknown link reference")
    batches = list(schedule(tasks, known, size))
    external = {}
    for i, b in enumerate(batches, 1):
        same = {r["id"] for r in b["tasks"]}
        outside = sorted({d for r in b["tasks"] for d in r["depends_on"]} - same)
        if outside:
            external[str(i)] = outside
        for row in b["tasks"]:
            tid = row["id"]
            info[tid]["batch"] = i
            for dep in row["depends_on"]:
                if dep in known and not known[dep].get("proved"):
                    cautions.append(f"{tid}: external prerequisite {dep} not marked proved in snapshot")
    index = {"status": "OFFLINE_REVIEW_ONLY", "desk": DESK, "catalogue_revision": catalogue["catalogue_revision"],
             "snapshot_count": len(known), "profile_updated_at": profile["updated_at"],
             "prior_materials": profile["materials"], "changes": sources, "tasks": info, "cautions": cautions,
             "research_loop_requires_proved_snapshot_by_batch": external,
             "limits": ["No authorization, network preflight, publication, Lean check or mathematical acceptance.",
                        "Refresh profile, materials, routes, and all-desk collision checks before use.",
                        "v1 links, assumptions, parallel and reductions remain in the review sources.",
                        "Complete and read back prior prerequisite batches before any dependent batch.",
                        "Research-loop also requires proved evidence for all out-of-batch dependencies."]}
    return routes, patch, batches, index


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--change", type=Path, action="append", required=True)
    for name in ("supplement", "profile", "catalogue", "out"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--batch-size", type=int, default=10)
    parser.add_argument("--upstream", type=Path, help="trusted offline checkout pair, see README")
    parser.add_argument("--research-loop-check", action="store_true",
                        help="extra local task/text compatibility checks, no release approval")
    opts = parser.parse_args()
    need(not opts.out.exists() or not any(opts.out.iterdir()), "output must be absent or empty")
    profile, catalogue, supp = map(read, (opts.profile, opts.catalogue, opts.supplement))
    catalogue = expand_catalogue(catalogue)
    docs = [read(p) for p in opts.change]
    routes, patch, batches, index = build(docs, supp, profile, catalogue, opts.batch_size)
    index["validation"] = {"local_projection": "PASS", "upstream": "NOT_RUN"}
    need(not opts.research_loop_check or opts.upstream, "--research-loop-check requires --upstream")
    if opts.upstream:
        from upstream import verify
        index["validation"]["upstream"] = verify(
            opts.upstream.resolve(), profile, catalogue, routes, patch, batches, index["tasks"],
            research_loop=opts.research_loop_check)
    files = {f"route-{i:03d}-{r['id']}.json": r for i, r in enumerate(routes, 1)}
    if patch:
        files["materials.patch.json"] = patch
    for i, b in enumerate(batches, 1):
        files[f"batch-{i:03d}-{b['tasks'][0]['route_id']}.json"] = b
    payloads = {name: encode(data) for name, data in files.items()}
    need(all(len(data) <= 24 * 1024**2 for data in payloads.values()), "payload exceeds 24 MiB")
    index["sha256"] = {name: digest(data) for name, data in payloads.items()}
    payloads["index.json"] = encode(index)
    opts.out.mkdir(parents=True, exist_ok=True)
    for name, data in payloads.items():
        with (opts.out / name).open("xb") as f:
            f.write(data)
    print(f"OFFLINE_REVIEW_ONLY routes={len(routes)} materials_patch={bool(patch)} "
          f"tasks={len(index['tasks'])} batches={len(batches)} upstream={bool(opts.upstream)}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, ImportError) as error:
        sys.exit(f"ERROR: {error}")
