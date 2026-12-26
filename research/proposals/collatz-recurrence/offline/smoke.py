"""Offline positive/negative tests using the two public snapshot files. No outputs retained."""
from copy import deepcopy
from pathlib import Path
import argparse

from convert import build, read, schedule, expand_catalogue


def check(valid):
    if not valid:
        raise ValueError("unexpected test result")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("profile", "catalogue", "upstream"):
        parser.add_argument("--" + key, required=True, type=Path)
    opts = parser.parse_args()
    profile, cat = read(opts.profile), read(opts.catalogue)
    cat = expand_catalogue(cat)
    try:
        expand_catalogue({"manifest": [], "proved": [], "manifest_sha256": "stale"})
    except ValueError as exc:
        check("digest mismatch" in str(exc))
    else:
        raise ValueError("stale manifest not detected")
    label = {"zh": "本地结构测试", "en": "Offline structural test"}
    first, second = "offline-example-a", "offline-example-b"
    base = "L-collatz-offline-example-"
    supp = {"routes": [{"id": k, "title": label, "description": label, "feeds": f}
                       for k, f in ((first, [second]), (second, ["collatz-lean-core"]))],
            "materials": [{**label, "url": "https://example.invalid/local-only"}],
            "tasks": {base + str(i): {"points_base": 1, "challenge_only": i == 1, "role": "lemma"}
                      for i in range(3)}}
    docs = []
    for i, rr in enumerate((first, second, first)):
        parent = cat["gaps"][2 + i]
        t = {"id": base + str(i), "route": rr, "statement": f"by exact ({i} : ℕ) = {i}",
             "plain_statement": {"zh": "【难度：简单】本地测试", "en": "[Difficulty: simple] Local test"},
             "brief": label, "source": "https://example.invalid/",
             "program": "foundation", "parallel": True, "assumptions": [],
             "depends_on": [base + str(i-1)] if i else [cat["gaps"][0]["id"]]}
        docs.append({"version": 1, "problem": "collatz", "request_id": f"offline-{i}",
                     "base_revision": cat["catalogue_revision"], "tasks": [t], "links": [],
                     "parent": {k: parent[k] for k in ("id", "statement_sha256")},
                     "motivation": label, "route_note": label})
    docs.reverse()
    routes, patch, batches, index = build(docs, supp, profile, cat, 64)
    check([r["id"] for r in routes] == [second, first])
    check([b["tasks"][0]["id"] for b in batches] == [base + str(i) for i in range(3)])
    check(set(patch) == {"materials"} and patch["materials"][:-1] == profile["materials"])
    # Independent starters must not wait on a dependency from another route.
    sample = {i: {"id": i, "route_id": r, "depends_on": deps}
              for i, r, deps in (("a", first, []), ("b", second, ["a"]),
                                 ("c", second, []), ("d", second, ["c"]))}
    check([[t["id"] for t in b["tasks"]] for b in schedule(sample, {}, 10)]
          == [["a"], ["c", "d"], ["b"]])
    rows = {k: {"id": k, "depends_on": [], "route_id": first} for k in map(str, range(65))}
    check([len(b["tasks"]) for b in schedule(rows, {}, 64)] == [64, 1])
    rows["0"]["challenge_only"] = True
    split = list(schedule(rows, {}, 64))
    check([len(b["tasks"]) for b in split] == [64, 1])
    check(split[-1]["tasks"] == [rows["0"]])
    for edit in ({"statement": "x"*8001}, {"statement": "sorry"}, {"statement": "x]"},
                 {"depends_on": [base+"0"]}, {"depends_on": [base+"999"]},
                 {"id": cat["gaps"][0]["id"]}, {"route": "absent"}, {"statement": "by exact (1 : ℕ) = 1"}):
        altered = deepcopy(docs)
        altered[-1]["tasks"][0].update(edit)
        try:
            build(altered, supp, profile, cat, 64)
        except ValueError:
            continue
        raise ValueError("unexpectedly accepted malformed input")
    try:
        build(docs, supp, profile, {**cat, "catalogue_revision": "changed"}, 64)
    except ValueError as exc:
        check("revision changed" in str(exc))
    else:
        raise ValueError("stale revision not detected")
    from upstream import verify
    print(verify(opts.upstream.resolve(), profile, cat, routes, patch, batches, index["tasks"], research_loop=True))
    print("PASS local fixture, 10 negative cases, multi-parent DAG, 64+1 split")


if __name__ == "__main__":
    main()
