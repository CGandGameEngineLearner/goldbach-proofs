"""Check statement and table transcription, then replay one failed deletion.

Run with python3 -B replay.py, Python >= 3.10. This does not replace Lean.
"""
from hashlib import sha256
from pathlib import Path
import re
from textwrap import dedent

import audit15
import dual16plus
import marker19

ROOT = Path(__file__).resolve().parent
FROZEN = "cc7582eb931341ebb0646ff4eae47217e23c850d330dc96aa3d97f8628ad215c"
MOVE = r"none|some \((?:true|false), (?:true|false), \d+\)"
ROW = re.compile(rf"\(({MOVE}), ({MOVE})\)[,\]]")


def read(name):
    return (ROOT / name).read_text(encoding="utf-8-sig")


def check_statements(controllers, marker):
    target = read("target.txt").rstrip("\n")
    assert sha256(target.encode()).hexdigest() == FROZEN
    body = controllers.split("namespace GoldbachPartial.Ports\n")[-1]
    body = body.split("def Frozen18 : Prop :=\n")[1].split("\n\ntheorem sufficient")[0]
    assert dedent(body).rstrip() == target
    theorem = marker.split("theorem marker19_full :\n")[1].split(" := by\n  intro Config")[0]
    assert dedent(theorem) == target.replace(" 18", " 19")
    print("Frozen18 matches target, marker19_full differs only in the state count")


def encode(cell, labels):
    if cell == "none":
        return "---"
    bit, right, q = cell[6:-1].split(", ")
    return ("1" if bit == "true" else "0") + ("R" if right == "true" else "L") + labels[int(q)]


def decode(lines, labels):
    assert len(lines) == len(set(labels)) == len(labels)
    result = {}
    for state, row in zip(labels, lines):
        match = ROW.fullmatch(row.split("--")[0].strip())
        assert match, row
        result[state] = "".join(encode(cell, labels) for cell in match.groups())
    return result


def check_tables(controllers, marker):
    blocks = marker.split("Machine 19 := ![\n")[1:]
    assert len(blocks) == 8
    for block in blocks:
        assert decode(block.splitlines()[:19], "ABCDEFGHIJKLMNOPQRS") == marker19.T

    tables = re.findall(r"def T : Machine (\d+) := !\[\n(.+?)\n\n", controllers, re.S)
    assert [int(k) for k, _ in tables] == [16, 18, 18, 15]
    for (size, body), reference in zip(tables, [dual16plus.T, dual16plus.U, None, audit15.T]):
        comments = dict(re.findall(r"-- ([A-Z]) ([01A-Z-]{6})", body))
        assert len(comments) == int(size)
        actual = decode(body.splitlines(), list(comments))
        assert actual == comments
        if reference is not None:
            assert actual == reference
    print("Checked 8 copies of the 19-state table and 4 partial tables")


def failed_deletion():
    # Modify the *original* Goldbach19, not the marker variant.
    machine = marker19.OLD.copy()
    del machine["N"]
    machine.update(D="0RO0LG", E="1LS0LG")
    assert len(machine) == 18
    assert all(z in machine or z == "-" for row in machine.values() for z in row[2::3])
    assert marker19.run(machine, "A", 20, 0, "O", 18, marker19.pair(2, 2) << 18, 100) == 50
    state, head, ones = "O", 0, dual16plus.pair(5, 2)
    for time in range(128):
        assert state != "O" or {i - head for i in ones} != dual16plus.pair(7, 2)
        i = 3 * int(head in ones)
        op = machine[state][i:i + 3]
        if time == 127:
            assert (state, head, op) == ("C", 1, "---")
            assert ones == {0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12}
            break
        bit, direction, state = op
        assert bit in "01"
        (ones.add if bit == "1" else ones.discard)(head)
        head += 1 if direction == "R" else -1
    print("Deleting N: boot OK, C(5,2) halts after 127 steps without reaching C(7,2)")


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Run without -O")
    c, m = read("Controllers.lean"), read("Marker19.lean")
    check_statements(c, m)
    check_tables(c, m)
    failed_deletion()
