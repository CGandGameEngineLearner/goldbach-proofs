"""Recompute seven offline cache heuristics from the public Lean snapshot.

python tools/lean_index/policies.py --verify
python tools/lean_index/policies.py --profile 入口覆盖 --mib 32 --members
"""
from __future__ import annotations

import argparse
import json
from collections import defaultdict

from atlas import load_snapshot, require

MIB = 2**20
RANKED = ("入口覆盖", "旧查找数", "旧字节权重", "近期写入依赖", "全库静态引用")
FILL = ("配齐入口依赖", "先放十项再补齐")


class Policies:
    def __init__(self, data):
        self.rows = data["mods"]
        self.recent = data["recent"]
        self.f = {name: i for i, name in enumerate(data["fields"])}
        self.needs = defaultdict(set)
        for root, dep in data["need"]:
            self.needs[root].add(dep)
        self.strict = {i: deps for i, deps in self.needs.items() if self.eligible(i)}
        self.seed = self.starters()

    def eligible(self, i):
        row, f = self.rows[i], self.f
        return row[f["clean"]] and row[f["known_oss"]] == row[f["deps"]] + 1

    def total(self, ids, field="wire"):
        col = self.f[field]
        return sum(self.rows[i][col] for i in ids)

    def starters(self):
        f = self.f
        order = []
        for i, row in enumerate(self.rows):
            if not i or not row[f["module"]].startswith("Conjectures.Goldbach.") or not self.eligible(i):
                continue
            roots, files = row[f["gb_roots"]], row[f["explicit_files"]]
            if files >= 40 and ((row[f["hist"]] or 0) >= 3 or roots >= 25) and row[f["closure_wire"]] <= 8 * MIB:
                order.append((-roots, -files, row[f["module"]], i))
        return [entry[-1] for entry in sorted(order)]

    def ranking(self, profile):
        if profile in FILL:
            return None
        f = self.f
        order = []
        for i in range(1, len(self.rows)):
            if not self.eligible(i):
                continue
            row = self.rows[i]
            roots, files = row[f["gb_roots"]], row[f["explicit_files"]]
            # SQLite DESC puts missing historical counters after measured zeros.
            hits = row[f["hist"]] if row[f["hist"]] is not None else -1
            size = row[f["closure_wire"]]
            if profile == "入口覆盖" and roots > 0:
                key = (-roots, -files, -hits, size)
            elif profile == "旧查找数" and hits > 0:
                key = (-hits, -roots, -files, size)
            elif profile == "旧字节权重" and hits > 0:
                key = (-hits * row[f["wire"]], -roots)
            elif profile == "近期写入依赖" and self.recent[i] > 0:
                key = (-self.recent[i], -roots, -files)
            elif profile == "全库静态引用" and files > 0:
                key = (-files, -roots, -hits)
            else:
                continue
            order.append((*key, row[f["module"]], i))
        return [entry[-1] for entry in sorted(order)]

    def pack(self, capacity, ranked):
        """Add whole closures, visiting only unbilled modules until the budget runs out."""
        have, order, targets = set(), [], 0
        free = capacity
        wire, size = self.f["wire"], self.f["closure_wire"]
        for root in ranked:
            if root in have or self.rows[root][wire] > free or self.rows[root][size] > capacity:
                continue
            pending, diff, fee = [root], set(), 0
            while pending:
                i = pending.pop()
                if i in have or i in diff:
                    continue
                fee += self.rows[i][wire]
                if fee > free:
                    break
                diff.add(i)
                pending.extend(self.rows[i][-1])
            else:
                have.update(diff)
                order.extend(sorted(diff))
                free -= fee
                targets += 1
                if free < 256:
                    break
        return order, targets

    def fill(self, capacity, starter):
        """Choose the lowest incremental bytes per newly completed task."""
        order, have, targets = list(starter), set(starter), 0
        free = capacity - self.total(have)
        require(free >= 0, "预算低于首选模块合计大小。")
        while True:
            needs = {i: deps - have for i, deps in self.strict.items() if not deps <= have}
            best = None
            for i, diff in needs.items():
                fee = self.total(diff)
                if fee > free:
                    continue
                gain = sum(other <= diff for other in needs.values())
                choice = (fee / gain, fee, -self.total(diff, "gb_roots"), i)
                if best is None or choice < best:
                    best = choice
            if best is None:
                return order, targets
            _, fee, _, root = best
            order.extend(sorted(needs[root]))
            have.update(needs[root])
            free -= fee
            targets += 1

    def plan(self, profile, mib, ranked, members=False):
        if ranked is None:
            ids, targets = self.fill(mib * MIB, self.seed if profile == FILL[1] else [])
        else:
            ids, targets = self.pack(mib * MIB, ranked)
        chosen = set(ids)
        wire = self.total(chosen)
        require(wire <= mib * MIB and len(ids) == len(chosen), "invalid cost or repeated module")
        require(all(self.eligible(i) and chosen.issuperset(self.rows[i][-1]) for i in chosen), "unclosed plan")
        result = dict(profile=profile, cap=mib, targets=targets, count=len(ids), wire=wire)
        for prefix, needs in (("", self.needs), ("strict_", self.strict)):
            result[prefix + "full"] = sum(deps <= chosen for deps in needs.values())
            result[prefix + "gb"] = sum(not deps.isdisjoint(chosen) for deps in needs.values())
        if members:
            result.update(ids=ids, names=[self.rows[i][self.f["module"]] for i in ids])
        return result, chosen


def verify(data):
    policies = Policies(data)
    require(policies.seed == data["seed"], "seed mismatch")
    checked = 0
    for profile in RANKED + FILL:
        ranked = policies.ranking(profile)
        for mib in (32, 128, 512):
            _, chosen = policies.plan(profile, mib, ranked)
            key = f"{profile}_{mib}"
            expected = data["lists"][key]
            require(chosen == set(expected) and len(chosen) == len(expected), "membership mismatch: " + key)
            checked += 1
    return {"seed_modules": len(policies.seed), "verified_plans": checked}


def main():
    parser = argparse.ArgumentParser(description="离线复算缓存名单，预算仅含去重后的常规对象。")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--verify", action="store_true", help="核对首选模块及七种策略的三档名单")
    mode.add_argument("--profile", choices=RANKED + FILL)
    parser.add_argument("--mib", type=int, default=32)
    parser.add_argument("--members", action="store_true", help="列出模块编号和名称")
    args = parser.parse_args()
    if args.mib < 0:
        parser.error("请指定非负 MiB。")
    try:
        data = load_snapshot()
        if args.verify:
            result = verify(data)
        else:
            policies = Policies(data)
            result, _ = policies.plan(args.profile, args.mib, policies.ranking(args.profile), args.members)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
