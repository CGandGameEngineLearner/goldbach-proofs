"""Check the new B12 change-set, including its reused existing Mixed input."""
import hashlib
import json
from graphlib import TopologicalSorter
from pathlib import Path
import subprocess

from jsonschema import Draft202012Validator

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RESEARCH = ROOT / "research"
PLAN = RESEARCH / "change-sets/b12-centered-boundary-v1.json"
TASKS = RESEARCH / "problems/goldbach/routes/frontier-type2-dyadic-matrix/tasks"


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def main():
    plan = read(PLAN)
    Draft202012Validator(read(RESEARCH / "schema/change-set.v1.json")).validate(plan)
    base = json.loads(subprocess.check_output(
        ["git", "show", f'{plan["base_revision"]}:research/gaps.json'], cwd=ROOT))
    old = {g["id"]: g for g in base["gaps"]}
    current = {g["id"]: g for g in read(RESEARCH / "gaps.json")["gaps"]}
    parent = plan["parent"]["id"]
    statement = old[parent]["statement"]
    assert hashlib.sha256(statement.encode()).hexdigest() == plan["parent"]["statement_sha256"]
    assert current[parent] == old[parent]
    link, = plan["links"]
    assert link["kind"] == "sufficient_reduction" and link["output"] == parent
    bridge = link["bridge"]
    mixed, *leaves = link["inputs"]
    assert mixed == "L-goldbach-b12-secondary-vaughan-mixed"
    assert current[mixed] == old[mixed]
    tasks = {x["id"]: x for x in plan["tasks"]}
    assert set(tasks) == set(leaves) | {bridge} and mixed not in tasks
    assert bridge not in current
    for i in leaves:
        assert i not in old
        assert tasks[i]["statement"] not in {g["statement"] for g in old.values()}
        source = read(TASKS / f"{i}.json")
        for field in ("statement", "plain_statement", "brief", "depends_on",
                      "parallel", "program", "assumptions"):
            assert tasks[i][field] == source[field] == current[i][field], (i, field)
        assert tasks[i]["depends_on"] == []
    literal = " → ".join("(" + s + ")" for s in [
        old[mixed]["statement"], *(tasks[i]["statement"] for i in leaves), statement])
    assert tasks[bridge]["statement"] == literal
    assert literal in (HERE / "CatalogueBridge.lean").read_text()
    recovery = (HERE / "B12Recovery.lean").read_text()
    for prop in [old[mixed]["statement"], *(tasks[i]["statement"] for i in leaves), statement]:
        assert prop in recovery
    graph = {key: set(value.get("depends_on", [])) for key, value in current.items()}
    graph[bridge] = set(link["inputs"])
    graph[parent].add(bridge)
    tuple(TopologicalSorter(graph).static_order())
    print(f"{parent}: schema-valid change-set; three new leaves, existing Mixed, one literal recovery type.")


if __name__ == "__main__":
    main()
