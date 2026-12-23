"""Read-only checks and offline review of a Collatz roadmap. Python 3.10+."""
import argparse
import hashlib
import json
import re
import sys
from graphlib import TopologicalSorter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PREFIX = "L-collatz-"
SPECIAL = {"ep": "recurrence-every-orbit", "f3": "f3-periodic-bound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for key, val in pairs:
        require(key not in result, f"duplicate property {key}")
        result[key] = val
    return result


def load(path):
    return json.loads((ROOT / path).read_text(encoding="utf8"), object_pairs_hook=unique)


def check():
    interfaces = load("interfaces.json")
    parents, extras = interfaces["parents"], interfaces["interfaces"]
    meta = load("desk.json")
    tasks = {}
    digests = set()
    sources = [load(f"changes/{name}.json") for name in ("o1", "o4")]
    known = {p["id"]: p["statement_sha256"] for p in parents.values()}
    for p in parents.values():
        require(hashlib.sha256(p["statement"].encode()).hexdigest() == known[p["id"]], p["id"])
    for source in sources:
        req, parent = source["request_id"], source["parent"]
        require(source["version"] == 1 and source["problem"] == "collatz", req)
        require(known[parent["id"]] == parent["statement_sha256"], req)
        require(source["base_revision"] == sources[0]["base_revision"], req)
        for t in source["tasks"]:
            key = t["id"]
            require(key not in tasks and key not in known, key)
            require(len(key) <= 64 and re.fullmatch(r"L-collatz-[a-z0-9]+(-[a-z0-9]+)*", key), key)
            for field in ("plain_statement", "brief"):
                require(all(t[field][lang].strip() for lang in ("zh", "en")), key)
            data = t["statement"].encode()
            require(0 < len(data) <= 8000 and data not in digests, key)
            require(not re.search(r"\b(sorry|admit|axiom|unsafe|opaque)\b", t["statement"]), key)
            digests.add(data)
            tasks[key] = t
    require(meta["tasks"].keys() == tasks.keys(), "desk/task mismatch")
    routes = {r["id"] for r in meta["routes"]}
    require(len(routes) == len(meta["routes"]), "duplicate route")
    require(0 < len(meta["materials"]) <= 16, "materials count")
    for m in meta["materials"]:
        require(m["url"].startswith("https://") and len(m["url"]) <= 500, "material URL")
        require(all(0 < len(m[lang]) <= 200 for lang in ("zh", "en")), m["url"])
    targets = {k for k, v in meta["tasks"].items() if v["role"] == "target"}
    for key, t in tasks.items():
        deps = set(t["depends_on"])
        require(t["route"] in routes and len(deps) == len(t["depends_on"]), key)
        require(deps <= tasks.keys() and deps.isdisjoint(targets), key)
        require(bool(meta["tasks"][key].get("challenge_only")) == (key in targets), key)
        require(key not in targets or not deps, key)
        for a in t["assumptions"]:
            require(a in known or a in tasks or
                    (a.startswith("interface:") and a[10:] in extras), f"{key} → {a}")
    for group, value in extras.items():
        require(ident(group) not in tasks, group)
        require(value["statement"].encode() not in digests, group)
        digests.add(value["statement"].encode())
        require(value["target"] in (tasks.keys() | known.keys()), "unknown milestone")
    list(TopologicalSorter({k: t["depends_on"] for k, t in tasks.items()}).static_order())
    for source in sources:
        for link in source["links"]:
            refs = set(link["inputs"]) | {link["output"]}
            if link["kind"] == "sufficient_reduction":
                bridge = tasks[link["bridge"]]
                require(bridge["assumptions"] == link["inputs"], bridge["id"])
            require(refs <= tasks.keys() | known.keys(), repr(refs))
    for entry in meta["materials"]:
        path = entry["url"].split("/collatz-recurrence/", 1)[-1]
        require((ROOT / path).is_file(), f"missing material {path}")
    return tasks, parents, extras, sources, targets


def ident(value):
    return PREFIX + SPECIAL.get(value, value)


def lean(tasks, parents, extras, sources):
    """Generate a closed Prop catalogue and hypothetical applications, with no proof holes."""
    names = {p["id"]: key for key, p in parents.items()}
    names.update({ident(key): key for key in SPECIAL})

    def name(key):
        k = names.get(key, key.removeprefix(PREFIX))
        return "p_" + k.replace("-", "_")

    code = ["import Mathlib", "set_option autoImplicit false", "namespace RecurrenceReview"]
    for key, row in [*tasks.items(), *extras.items(), *parents.items()]:
        code.append(f"def {name(key)} : Prop :=\n  " + row["statement"].replace("\n", "\n  "))
    for source in sources:
        for link in source["links"]:
            if link["kind"] != "sufficient_reduction":
                continue
            rhs = " → ".join(name(k) for k in link["inputs"] + [link["output"]])
            code.append(f"example : {name(link['bridge'])} = ({rhs}) := rfl")
    # The actual premises remain arguments. None of the proposed goals are given as axioms.
    code.append("""example : p_return_polynomial = (p_f3 ↔ p_return_poly_bound) := rfl
example : p_return_ratio = (p_d3 ↔ p_return_small_ratio) := rfl
example : p_d3 = (p_f3 → p_o4) := rfl
example : p_escape_visits_to_ep = (p_escape_critical_visits → p_ep) := rfl
example : p_basin_cell_transfer =
    (p_basin_anchor → p_basin_affine_fit → p_basin_comparison) := rfl
example : p_basin_cells_to_dense =
    (p_basin_comparison → p_basin_cell_supply → p_basin_dense) := rfl
example : p_arc_shortcut = (p_arc_no_binary_cycle → p_arc_hit_five) := rfl

example (u : p_basin_unit_density) (a : p_basin_anchor) (f : p_basin_affine_fit)
    (h : p_basin_cell_transfer) (s : p_basin_cell_supply)
    (c : p_basin_cells_to_dense) (z : p_basin_dense_to_o1) : p_o1 :=
  z u (c (h a f) s)

example (u : p_basin_unit_density) (a : p_basin_anchor) (f : p_basin_affine_fit)
    (h : p_basin_cell_transfer) (g : p_basin_gate_gap) : p_basin_gate_result :=
  g u (h a f)

example (v : p_escape_critical_visits) (e : p_escape_visits_to_ep)
    (h : p_peak_height) (p : p_peak_fixed_power) (z : p_peak_to_f3)
    (s : p_return_small_ratio) (r : p_return_ratio) (c : p_spine_close) : p_o1 :=
  c (e v) (r.mpr s (z h p))

example (b : p_return_poly_bound) (p : p_return_polynomial)
    (s : p_return_small_ratio) (r : p_return_ratio) : p_o4 :=
  r.mpr s (p.mpr b)

example (h : p_arc_tall_binary_cycle) (a : p_arc_assembly) (b : p_arc_budget)
    (s : p_arc_shortcut) : p_arc_hit_five := by
  obtain ⟨N, C, hn, hc, hb, hs, hf⟩ := b
  exact s (a h N C hn hc hb hs hf)

end RecurrenceReview""")
    return "\n\n".join(code) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--lean", type=Path, help="create a fresh Lean file for type and wiring checks")
    group.add_argument("--card", help="inspect a short name, full proposed ID or interface:name")
    group.add_argument("--list", action="store_true", help="list proposed IDs and readiness")
    args = parser.parse_args()
    tasks, parents, extras, sources, targets = check()
    if args.lean:
        with args.lean.open("xb") as out:
            out.write(lean(tasks, parents, extras, sources).encode())
    elif args.card:
        key = args.card if args.card in tasks else ident(args.card)
        label = args.card.removeprefix("interface:")
        if label in extras or label in parents:
            row = extras.get(label) or parents[label]
            print(row.get("id", "interface:" + label))
            if "plain_statement" in row:
                print(row["plain_statement"]["zh"])
                print(row["plain_statement"]["en"])
                print("Related milestone", row["target"])
            if "url" in row:
                print(row["url"])
            print(row["statement"])
            return
        if key not in tasks:
            parser.error("unknown ID or short name")
        t = tasks[key]
        print(key)
        for lang in ("zh", "en"):
            print(t["plain_statement"][lang])
            print(t["brief"][lang])
        print("Guide", "routes/" + t["route"].removeprefix("collatz-") + ".md")
        print("Source", t["source"])
        print("Prerequisite task IDs (depends_on)", t["depends_on"])
        print("Named premises or bundles (see the exact goal for their scope)", t["assumptions"])
        print("Used by", [p for p, row in tasks.items() if key in row["depends_on"]])
        print("\n" + t["statement"])
    elif args.list:
        for key, t in tasks.items():
            flag = "challenge" if key in targets else "blocked" if t["depends_on"] else "ready"
            print(key, flag, t["plain_statement"]["en"])
    else:
        ready = sum(not row["depends_on"] and k not in targets for k, row in tasks.items())
        print(f"{len(tasks)} proposals, {len(targets)} challenges, {ready} non-challenges without prerequisites.")
        print("Local structure only. No online state, proof, or approval is implied.")


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
