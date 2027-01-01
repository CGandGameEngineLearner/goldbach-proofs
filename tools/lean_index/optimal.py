"""Optimize offline cache coverage. Requires NumPy and SciPy with optimize.milp.

python tools/lean_index/optimal.py --mib 32 [--seed] [--members]
"""
import argparse
import json
from collections import defaultdict


def prepare(snapshot):
    fields = {name: i for i, name in enumerate(snapshot["fields"])}
    mods = snapshot["mods"]
    fees = {
        mid: row[fields["wire"]]
        for mid, row in enumerate(mods)
        if row and row[fields["clean"]] and row[fields["known_oss"]] == row[fields["deps"]] + 1
    }
    # need contains the transitive dependencies, excluding the solution itself.
    # Roots without any community dependency do not enter the coverage target.
    needs = defaultdict(set)
    for root, mid in snapshot["need"]:
        if root in fees:
            needs[root].add(mid)
    tasks = {}
    for root, deps in needs.items():
        if root in deps or len(deps) != mods[root][fields["deps"]] or not deps <= fees.keys():
            raise ValueError("快照中严格匹配题目的依赖不完整。")
        tasks[snapshot["tasks"][str(root)][0]] = deps
    return tasks, fees, set(snapshot["seed"])


def solve(tasks, fees, initial, capacity, timeout=100):
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import csc_matrix

    def cost(ids):
        return sum(fees[mid] for mid in ids)

    base = cost(initial)
    free = capacity - base
    if free < 0:
        raise ValueError("预算低于首选模块合计大小。")

    roots = [k for k in sorted(tasks) if 0 < cost(tasks[k] - initial) <= free]
    consumers = defaultdict(list)
    for i, key in enumerate(roots):
        for mid in sorted(tasks[key] - initial):
            consumers[mid].append(i)
    # Bill each shared module once. Identical sets of consumers share a variable.
    grouped = defaultdict(int)
    for mid, users in consumers.items():
        grouped[tuple(users)] += fees[mid]

    n, g = len(roots), len(grouped)
    chosen = set(initial)
    maximum = minimum = True
    if n:
        # Binary x_i selects a task. Each required group must satisfy y_j >= x_i,
        # so continuous y_j in [0, 1] suffices. The final row bounds total bytes.
        last = sum(map(len, grouped))
        rows, cols, values = [], [], []
        row = 0
        for j, (users, fee) in enumerate(grouped.items(), n):
            for i in users:
                rows.extend((row, row))
                cols.extend((i, j))
                values.extend((1, -1))
                row += 1
            rows.append(last)
            cols.append(j)
            values.append(fee)
        matrix = csc_matrix((values, (rows, cols)), shape=(last + 1, n + g))
        budget = LinearConstraint(matrix, -np.inf, [0] * last + [free])
        binary = np.r_[np.ones(n), np.zeros(g)]
        options = {"time_limit": timeout, "mip_rel_gap": 0.0}
        first = milp(-binary, integrality=binary, bounds=Bounds(0, 1), constraints=budget, options=options)
        if first.x is None:
            raise RuntimeError("未找到可行方案。")
        count = round(-first.fun)
        second = milp(
            np.r_[np.zeros(n), list(grouped.values())],
            integrality=binary,
            bounds=Bounds(0, 1),
            constraints=[budget, LinearConstraint(binary, count, count)],
            options=options,
        )
        x = second.x if second.x is not None else first.x
        for i, key in enumerate(roots):
            if x[i] > 0.5:
                chosen.update(tasks[key])
        maximum = first.status == 0
        minimum = maximum and second.status == 0
        if minimum and cost(chosen) != base + round(second.fun):
            raise RuntimeError("模块并集大小与求解器结果不符。")

    covered = sorted(k for k, deps in tasks.items() if deps <= chosen)
    if n and maximum and len(covered) != count + sum(deps <= initial for deps in tasks.values()):
        raise RuntimeError("覆盖题数与求解器结果不符。")
    if cost(chosen) > capacity or chosen != initial.union(*(tasks[k] for k in covered)):
        raise RuntimeError("方案超出预算或含有多余模块。")
    return dict(
        capacity=capacity, billed_bytes=cost(chosen), modules=len(chosen), complete=len(covered),
        partial_or_full=sum(bool(deps & chosen) for deps in tasks.values()),
        maximum_verified_by_solver=maximum, minimum_bytes_verified_by_solver=minimum,
        eligible=len(tasks), variables=n, groups=g, ids=sorted(chosen), tasks=covered,
    )


def main(argv=None):
    parser = argparse.ArgumentParser(description="对快照中严格匹配的题目优化常规对象传输预算。仅离线计算。")
    parser.add_argument("--mib", type=int, default=32)
    parser.add_argument("--seed", action="store_true", help="预留快照首选模块的容量")
    parser.add_argument("--members", action="store_true", help="列出模块编号、名称和完整覆盖的题号")
    parser.add_argument("--timeout", type=int, default=100, help="每轮求解的秒数上限")
    args = parser.parse_args(argv)
    if args.mib < 0 or args.timeout < 1:
        parser.error("请指定非负 MiB 和正的秒数。")
    from atlas import load_snapshot

    data = load_snapshot()
    tasks, fees, seed = prepare(data)
    try:
        info = solve(tasks, fees, seed if args.seed else set(), args.mib * 1048576, args.timeout)
    except ImportError:
        parser.error("请使用带有 NumPy 和 scipy.optimize.milp 的 Python 环境。")
    except (ValueError, RuntimeError) as exc:
        parser.error(str(exc))
    if args.members:
        col = data["fields"].index("module")
        info["names"] = [data["mods"][i][col] for i in info["ids"]]
    else:
        info.pop("ids")
        info.pop("tasks")
    print(json.dumps(info, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
