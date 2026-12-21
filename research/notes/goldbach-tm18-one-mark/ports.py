"""Replay a proposed shifted controller. Finite diagnostics only, with exact tape sets."""
import argparse
from collections import Counter
from pathlib import Path

TABLE = "1RA1RK 0LM0RB 0RN1RP 1RO0RB ---1RD 0RF1LM 0LG1LH 0LH0LI 0RA1RL 1LQ1RE 1RC1RD 0RL1RF 1LG1RB 0RN0RB 0RO0RJ 1RQ1RP 0LR0RP 0LO1LR"
FREE = "C1 J0 O0 P0 P1 Q0 Q1 R0 R1".split()
STATES = "ABCDEFGHIJKLMNOPQR"
CASES = ((0, 2, 2), (0, 3, 2), (0, 4, 2), (1, 2, 2), (1, 3, 2), (2, 2, 2), (2, 2, 3))


def parse(raw):
    rows = raw.split()
    if len(rows) != 18 or any(len(row) != 6 for row in rows):
        raise ValueError("expected 18 words of six characters each, as in TABLE")
    t = {s+str(b): row[3*b:3*b+3] for s, row in zip(STATES, rows, strict=True) for b in (0, 1)}
    for key, action in t.items():
        w, d, s = action
        if action != "---" and (w not in "01" or d not in "LR" or s not in STATES):
            raise ValueError(f"bad action {key} = {action}")
    return t


def shifted(raw):
    t = parse(raw)
    core = parse(TABLE)
    for key, action in t.items():
        if key == "D0":
            if action not in ("0RO", "1RO"):
                raise ValueError("D0 must choose 0RO or 1RO")
        elif key not in FREE and action != core[key]:
            raise ValueError(f"frozen cell {key} must be {core[key]}")
    return t, int(t["D0"][0])


def simulate(table, state, head, tape, bound):
    # Each yielded tape is valid until the next iteration.
    for j in range(bound+1):
        action = table[state + str(int(head in tape))]
        yield j, state, head, tape, action
        if action == "---":
            break
        w, d, state = action
        if w == "1":
            tape.add(head)
        else:
            tape.discard(head)
        head += 1 if d == "R" else -1


def pair(p, q):
    return set(range(p+1)) | set(range(p+2, p+q+3))


def handoff(w, k, x, y, z):
    """Lengths in ControllerBlank. Translation is relative to the final head."""
    r = x+y if k == 0 else (z if k == 1 else x)
    s = x+y if k == 1 else z
    h = x+2 if k == 0 else x+z+4
    ones = set(range(1, r+1)) | set(range(r+(2 if k == 0 else 3), r+s+3))
    if w and k:
        ones.add(r+1)
    if w and k == 2:
        ones.add(r+s+3)
    wanted = pair(r+s, 2) if k == 2 else pair(r-1, s+1)
    return ("O" if k == 2 else "C"), h, ones, wanted


def general(table, w, k, x, y, z, bound):
    state, h, ones, wanted = handoff(w, k, x, y, z)
    for j, st, head, tape, action in simulate(table, state, h, ones, bound):
        if st == "O" and head in tape and {i-head for i in tape} == wanted:
            return "ok", j, head
        if action == "---":
            return "halt", j, head
        # An outward zero self-loop reads zero forever. The goal reads one.
        if head not in tape and st == action[2]:
            if (action[1] == "R" and all(i < head for i in tape)) or (
                    action[1] == "L" and all(i > head for i in tape)):
                return "drift", j, head
    return "unknown", bound, head


def grid(table, w, length, bound):
    lengths = range(2, length+1)
    for k in range(3):
        counts, first = Counter(), {}
        for x in lengths:
            for y in (range(2, x+1) if k < 2 else (2,)):
                for z in lengths:
                    result, steps, t = general(table, w, k, x, y, z, bound)
                    counts[result] += 1
                    first.setdefault(result, (x, y, z, steps, t))
        print(f"ControllerBlank k={k}", dict(counts), "first (x,y,z,n,head)", first)
        yield counts


def sample(table, w, k, x, z, bound):
    # This older straight-crossing check is used only for SevenBlank.
    state, h, ones, wanted = handoff(w, k, x, x, z)
    r = 2*x if k == 0 else (z if k == 1 else x)
    guards = {}
    for t in (0, 1):
        gs = {r+3 if k == 1 else 2}
        if (k == 0 and x == 4) or (k == 1 and x == 3):
            gs.add(r+x+5 if k == 1 else x+3)
        if k != 2 or z == 3:
            gs.add(t+1 if k == 1 else r+3)
        guards[t] = gs
    previous = None
    for j, st, head, tape, action in simulate(table, state, h, ones, bound):
        if head in guards and st == "O" and {i-head for i in tape} == wanted:
            return f"ok n={j} t={head}"
        if action == "---":
            return f"halt at {j}"
        _, d, ns = action
        if d != previous or ns != st:
            guards = {t: gs for t, gs in guards.items() if head not in gs}
            if not guards:
                return f"both endpoints ruled out by crossing at step {j}"
        if st == ns and head not in tape:
            if (d == "R" and all(i < head for i in tape)) or (
                    d == "L" and all(i > head for i in tape)):
                return f"drift {d} at {j}"
        previous = d
    return "unknown at bound"


def blank(table, state, bound):
    wanted = pair(2, 2)
    for j, st, h, tape, _ in simulate(table, state, 0, set(), bound):
        if j and st == "O" and len(tape) == 6 and {i-h for i in tape} == wanted:
            return (state, j, h)
    return None


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("table", type=Path, nargs="?", help="A..R pairs as in TABLE, separated by whitespace")
    ap.add_argument("--bound", type=int, default=1000, help="per path and per blank start")
    ap.add_argument("--length", type=int, default=5,
                    help="test all ControllerBlank lengths x,y,z from 2 up to this value")
    args = ap.parse_args()
    if args.length < 2:
        ap.error("--length must be at least two")
    if args.bound < 1:
        ap.error("--bound must be positive")
    t, w = shifted(args.table.read_text(encoding="utf-8") if args.table else TABLE)
    print(f"w={w}", *(f"{k}={t[k]}" for k in FREE))
    counts = list(grid(t, w, args.length, args.bound))
    hits = [m for s in STATES if (m := blank(t, s, args.bound))]
    print("Blank (start, steps, head):", hits or f"no hit within {args.bound} steps per state")
    print("Restricted SevenBlank diagnostics (optional for ControllerBlank)")
    out = [sample(t, w, *case, args.bound) for case in CASES]
    for case, result in zip(CASES, out, strict=True):
        print(case, result)
    if not args.table and args.bound >= 27:
        expected = [f"ok n={j} t=1" for j in (21, 24, 27, 17, 20)] + ["drift R at 0"]*2
        if out != expected:
            raise ValueError("unexpected replay of the partial example")
    if not args.table and args.bound >= 1000 and args.length == 5:
        if counts != [{"ok": 40}, {"ok": 40}, {"drift": 16}]:
            raise ValueError("unexpected unrestricted replay of the partial example")
    if hits and all(set(c) == {"ok"} for c in counts):
        print("No counterexample on this finite grid. All lengths still require a proof.")


if __name__ == "__main__":
    main()
