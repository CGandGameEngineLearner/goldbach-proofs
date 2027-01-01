"""Validate, browse and export the offline Lean reuse snapshot. Python >= 3.10."""
from __future__ import annotations

import argparse
import base64
from collections import Counter, defaultdict
import csv
import gzip
import hashlib
import json
from pathlib import Path
from urllib.parse import quote

HERE = Path(__file__).resolve().parent
SNAPSHOT = HERE.parents[1] / "docs/lean-index/snapshot-20261226.json.gz"
DIGEST = "f40265ab38ea054b32f01b6db9673874252db096cb5ba22d4b15a82f144a89e1"
SOURCE = "faa21f2f62fa804fe4ef6bfaeebffdc70e36d9ad"
# The rank projection excludes the two columns that depend on the moving trust list.
PROJECTION = "d524ddec2e532e152c12a391a85ccade0a56c422975a83048c11aa55b7ae6fbc"
RANK_HEADER = (
    "symbol origin line kind modules callers tokens direct_modules full ns open global "
    "full_modules gold_modules matched_modules gold_tokens source_status desk task statement_sha256"
).split()


def require(ok, description):
    if not ok:
        raise ValueError(description)


def payload():
    b = SNAPSHOT.read_bytes()
    require(hashlib.sha256(b).hexdigest() == DIGEST, "snapshot SHA-256 mismatch")
    return b


def load_snapshot():
    d = json.loads(gzip.decompress(payload()))
    require(d["sha"] == SOURCE, "unexpected Lean source revision")
    return d


def closure(rows, root):
    seen = {root}
    todo = [root]
    while todo:
        for i in rows[todo.pop()][-1]:
            if i not in seen:
                seen.add(i)
                todo.append(i)
    return seen


def verify(d, full=False):
    """Verify joins. Optional full mode trades CPU for bounded memory."""
    rows = d["mods"]
    ids = range(1, len(rows))
    f = {key: j for j, key in enumerate(d["fields"])}
    require(len(ids) == 147257 and not rows[0], "module count")
    require(len(d["recent"]) == len(rows) and d["recent"][0] == 0, "recent row count")
    require(len({rows[i][0] for i in ids}) == len(ids), "duplicate module")
    reverse, totals, measured = Counter(), Counter(), Counter()
    eligible, seed = set(), set()
    for i in ids:
        row = rows[i]
        require(len(row) == len(f) + 1, f"schema at {i}")
        m = dict(zip(d["fields"], row))
        require(0 <= d["recent"][i] <= m["affected"], f"recent reach at {i}")
        parents = row[-1]
        require(len(set(parents)) == len(parents) == m["parents"], f"duplicate import at {i}")
        require(i not in parents and all(p in ids for p in parents), f"unknown import at {i}")
        reverse.update(parents)
        require(not (m["wire"] and m["replay"]), f"two formats charged at {i}")
        require(m["known_oss"] + m["n_replay"] + m["n_other"] == m["deps"] + 1,
                f"inconsistent closure at {i}")
        for k in ("source_bytes", "wire", "replay", "hist", "parents", "deps", "ndecl", "clean"):
            totals[k] += m[k] or 0
        for k in ("wire", "raw", "replay", "hist"):
            measured[k] += m[k] is not None
        strict = m["clean"] and m["known_oss"] == m["deps"] + 1
        if strict:
            eligible.add(i)
            if (m["module"].startswith("Conjectures.Goldbach.") and m["explicit_files"] >= 40
                    and m["closure_wire"] <= 8 * 2**20
                    and ((m["hist"] or 0) >= 3 or m["gb_roots"] >= 25)):
                seed.add(i)
        if full:
            group = closure(rows, i)
            require(len(group) == m["deps"] + 1, f"transitive count at {i}")
            require(all(rows[j][f["trust"]] == "match" for j in group) == bool(m["clean"]),
                    f"transitive source trust at {i}")
            for key, total in (("wire", "closure_wire"), ("source_bytes", "closure_src")):
                require(sum(rows[j][f[key]] or 0 for j in group) == (m[total] or 0),
                        f"{total} at {i}")
    require(all(reverse[i] == rows[i][f["direct"]] for i in ids), "reverse counts")
    require(totals == dict(source_bytes=4089172808, wire=196519975667, replay=20261824168,
                           hist=2409, parents=359331, deps=57464178, ndecl=2316673, clean=144653),
            f"unexpected totals {totals}")
    require(measured == dict(wire=116341, raw=618, replay=29212, hist=28349), "coverage")
    require(len(eligible) == 114606 and len(seed) == 10 and seed == set(d["seed"]), "seed")
    require(len(d["tasks"]) == 3153 and len(d["hot"]) == 2050, "shortlists")
    for i, symbol, line, files, tokens, named, gold, task in d["hot"]:
        require(i in ids and symbol and line > 0 and tokens >= files >= max(named, gold), "symbol")
        if task:
            require(d["tasks"][str(i)][:2] == [task, line] and rows[i][0] == symbol, "entry")
    needs = defaultdict(set)
    for i, p in d["need"]:
        require(str(i) in d["tasks"] and p in ids and p not in needs[i], "duplicate or unknown pair")
        needs[i].add(p)
    require(len(needs) == 253 and len(d["need"]) == 7297, "prerequisites")
    require(all(closure(rows, i) == g | {i} for i, g in needs.items()), "incorrect prerequisites")
    strict = {i: g for i, g in needs.items() if i in eligible}
    require(len(strict) == 250, "strict roots")
    require(len(d["lists"]) == len(d["profiles"]) == 27, "scenarios")
    for plan in d["profiles"]:
        key = f"{plan['profile']}_{plan['cap']}"
        s = set(d["lists"][key])
        require(len(s) == len(d["lists"][key]) == plan["count"] and s <= eligible, key)
        require(all(s.issuperset(rows[i][-1]) for i in s), "missing dependency " + key)
        require(sum(rows[i][f["wire"]] for i in s) == plan["wire"] <= plan["cap"] * 2**20, key)
        for label, roots in (("", needs), ("strict_", strict)):
            require(sum(g <= s for g in roots.values()) == plan[label + "full"], key)
            require(sum(not g.isdisjoint(s) for g in roots.values()) == plan[label + "gb"], key)
    return {"modules": len(ids), "strict_roots": len(strict), "plans": len(d["profiles"]),
            "checked_all_closures": full, "totals": dict(totals), "coverage": dict(measured)}


def ranking_rows(path):
    with path.open(encoding="utf-8-sig", newline="") as stream:
        reader = csv.reader(stream)
        require(next(reader, None) == RANK_HEADER, "expected symbols.py ranking.csv")
        for row in reader:
            require(len(row) == len(RANK_HEADER), "bad ranking columns")
            yield row


def check_ranking(path):
    digest = hashlib.sha256()
    n = 0
    for row in ranking_rows(path):
        values = row[:14] + row[15:16] + row[17:]
        digest.update((json.dumps(values, ensure_ascii=False, separators=(",", ":")) + "\n").encode())
        n += 1
    require(n == 666318 and digest.hexdigest() == PROJECTION,
            "ranking differs from the pinned source. Do not join observations across versions")


def cell(x):
    if isinstance(x, str) and x.lstrip().startswith(("=", "+", "-", "@")):
        return "'" + x
    return x


def write_csv(path, columns, rows):
    with path.open("x", encoding="utf-8-sig", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(columns)
        for row in rows:
            writer.writerow(map(cell, row))


def export(d, dest, ranking=None):
    if ranking:
        check_ranking(ranking)
    dest.mkdir(parents=True, exist_ok=False)
    data = d["mods"]
    by_name = {data[i][0]: i for i in range(1, len(data))}
    names = d["fields"]
    tasks = d["tasks"]
    def table(file, cols, rows):
        write_csv(dest / file, cols, rows)
    table("modules.csv", ["mid", *names, "recent_consumers", "seed_rank"],
          ([i, *data[i][:-1], d["recent"][i], d["seed"].index(i) + 1 if i in d["seed"] else None]
           for i in by_name.values()))
    table("imports.csv", ["caller_mid", "dependency_mid"],
          ((i, j) for i in by_name.values() for j in data[i][-1]))
    table("tasks.csv", ["mid", "task", "line", "summary_zh"], ([i, *v] for i, v in tasks.items()))
    table("needed.csv", ["target_mid", "task", "prerequisite_mid", "module"],
          ((i, tasks[str(i)][0], j, data[j][0]) for i, j in d["need"]))
    table("members.csv", ["plan", "mid", "module"],
          ((plan, j, data[j][0]) for plan, group in d["lists"].items() for j in group))
    cols = sorted(set().union(*(r.keys() for r in d["profiles"])))
    def plan_row(plan):
        row = plan.copy()
        if not row["hist_num"]:
            row["hist"] = row["hist_weighted"] = None
        return [row.get(key) for key in cols]
    table("plans.csv", cols, map(plan_row, d["profiles"]))

    def declarations():
        if ranking:
            for r in ranking_rows(ranking):
                i = by_name[r[1]]
                t = tasks.get(str(i))
                task = t[0] if t and t[1] == int(r[2]) and r[0] == r[1] else None
                yield i, r[0], int(r[2]), r[4], r[6], r[12], r[13], task
        else:
            yield from d["hot"]

    def joined():
        for i, symbol, line, files, tokens, named, gold, task in declarations():
            m = data[i]
            path = quote(m[0].replace(".", "/")) + ".lean"
            url = f"https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/{SOURCE}/lean/{path}#L{line}"
            yield [symbol, line, files, tokens, named, gold, task, i, *m[:-1], d["recent"][i], url]

    table("declarations.csv", ["symbol", "line", "files", "tokens", "full_files", "gold_files",
                               "entry_task", "mid", *names, "recent_consumers", "source_link"], joined())


def render(dest):
    template = (HERE / "atlas.html").read_bytes()
    require(template.count(b"@@PAYLOAD@@") == 1, "invalid atlas template")
    html = template.replace(b"@@PAYLOAD@@", base64.b64encode(payload()))
    with dest.open("xb") as stream:
        stream.write(html)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="action", required=True)
    sub.add_parser("verify").add_argument("--full", action="store_true", help="check every closure")
    sub.add_parser("html").add_argument("output", type=Path)
    out = sub.add_parser("export")
    out.add_argument("folder", type=Path)
    out.add_argument("--ranking", type=Path, help="same-revision ranking.csv from symbols.py")
    args = p.parse_args()
    if args.action == "html":
        render(args.output)
        return
    d = load_snapshot()
    result = verify(d, full=getattr(args, "full", False))
    if args.action == "export":
        export(d, args.folder, args.ranking)
        result["exported_declarations"] = 666318 if args.ranking else len(d["hot"])
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
