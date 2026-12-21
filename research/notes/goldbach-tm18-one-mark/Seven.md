# Checking the seven-path restriction

[Back to the note](README.md) · [Precise statement](Goals.lean) · [C++ search](seven.cpp) · [Python checks](seven.py)

**Scope.** The computation below excludes the conjunction called `SevenBlank`, subject to review of both programs and the argument below. It does not decide `ControllerBlank`, the [18-state challenge](https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-goldbach18-behavior-challenge), the existence of a machine with the seven paths alone, or Goldbach's conjecture. There is no global time bound on a successful run in the argument.

**中文结论。** 对首版提案指定的移位判素核，两种共享位都已枚举。要求同表完成七段指定直穿回写和空带启动时，计算未留下可行表。程序只凭可复核的矛盾淘汰，不因步数耗尽淘汰。这个结论仍需独立复核。Lean 核验了充分条件的推导，未形式化枚举。新草案 `ControllerBlank` 允许折返、换态和任意平移，仍可继续研究。

## Replay

Run from this directory with a C++17 compiler and Python 3.10+. The C++ stage is CPU-intensive. OpenMP is optional. Sorting makes the comparison independent of scheduling.

```sh
g++ -O3 -std=c++17 -fopenmp seven.cpp -o seven
OMP_NUM_THREADS=6 ./seven > candidates.txt
python -B seven.py candidates.txt
```

PowerShell users can write ASCII output explicitly.

```powershell
g++ -O3 -std=c++17 -fopenmp seven.cpp -o seven.exe
$env:OMP_NUM_THREADS = '6'
.\seven.exe | Set-Content -Encoding ascii candidates.txt
python -B seven.py candidates.txt
```

The C++ program prints one table per line on standard output, and the counts on standard error. Python checks the row syntax, fixed cells, uniqueness, counts and SHA-256 of the sorted LF-terminated lines for each bit. The digests are regression checks. To audit exhaustiveness, inspect the branching code and run the C++ stage. The Python stage alone only checks the tables supplied to it.

| Shared bit | C++ branching nodes after choosing C1 | Tables passed to Python | Path violation | Collision at size 9 | Collision at size 12 | Missing pair window | Missing blank window |
|---|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1,653,183 | 6,200 | 0 | 5,883 | 25 | 235 | 57 |
| 1 | 1,571,625 | 1,465 | 35 | 1,184 | 36 | 155 | 55 |

The two rows account for 7,665 full tables after branching. They give 35 path violations, 7,128 collisions, 390 missing pair windows and 112 missing blank windows. These are counts of representatives at the final stage, not a count of the raw search space. The first obstruction encountered determines the column.

## Why the search covers all fillings

Use the raw row labels A through R, with C at 2 and O at 14. Read [the definition of SevenBlank](Goals.lean) before interpreting the samples. D0 has a single shared choice of `0RO` or `1RO`. For each choice there are 27 fixed cells including E0 and nine free cells. A free cell has 72 write, move and state choices and one missing action. The tests are applied to a single shared table. An unknown cell in the partial table differs from a missing action.

1. **First cell.** For the left-composite sample (k,x,z)=(0,4,2) the source ones are at [1,8] and [10,12], the starting state is C and the head is at 6. The goal has state O and head 0 or 1. Thus C1 must be defined. The head must cross position 2. On the first such crossing it reads 1, continues left and stays in its state. The test `left` retains the branch if even one such action remains possible.
2. **Symmetry.** Only P, Q and R are interchangeable. No fixed action refers to them and the boot may choose any row. Until one of those labels occurs as a source or destination in an assigned cell, all unexposed labels may be permuted. Use the least unseen label as the next fresh destination. This gives 16 possible destinations for C1, including P. If a split assigns a cell in an unexposed row, expose that row before restricting destinations. A permutation of remaining unseen labels fixes all choices made so far, including any paths followed so far. No symmetry of the two tape symbols or either direction is used.
3. **Branching.** Simulate the seven port samples, starting with (0,4,2). On a first unresolved read before reaching an allowed endpoint, split on every possible defined action modulo the symmetry above. Making that read undefined would halt before a valid endpoint. If none of the tests requires a particular unresolved cell, split on a fixed remaining cell and also allow it to be undefined. Exactly nine distinct assignments lead to a full table. The parallel jobs partition the second choice by residue modulo 18. If a path reaches its destination early, later unused cells are still covered by the other tests and the fallback splits.
4. **Limits.** Stopping a simulation at the storage boundary, a step threshold or a search cap always keeps the possibility alive. Such a table must pass the subsequent tests. Earlier rejected branches need only a single failed necessary condition. Residual tables are checked by [seven.py](seven.py), which raises an error on any unresolved case.

## Tests on partial tables

The initial head, complete source, target and guarded positions in `sample` follow `rep`, `head`, `src`, `dst` and `grows` in [Goals.lean](Goals.lean). On a guarded position, entering and leaving directions must agree and the next state must equal the current one. The written bit may change. Final positions 0 and 1 are tracked separately. The program checks the endpoint before the next instruction.

**Finite prefixes.** A halted path short of its goal or a path losing both allowed final positions cannot work. An identical tape, head and state forces repetition, and the allowed endpoint set can only shrink. For nonzero displacement, the [one-sided replay argument](Obstruction.md#finite-certificates-for-infinite-forward-runs) applies. A right-moving replay of a controller path must stay strictly right of both endpoints, or a left-moving replay strictly left of both. A future guard failure could itself only prevent success. The blank test checks the necessary seven-bit window 1110111 in state O. A left-moving replay therefore compares through six extra positions on the right.

The finite word has indices 0 through 63, with physical origin at 24. In `trace` only heads in [1,56] are read or written. All other positions outside the word remain zero. For a rightward shift Δ, the comparison starts at lo and lo+Δ. Since lo is at most the earlier head, lo+Δ is at most the later head. For a leftward shift it ends at hi and hi+Δ, plus the optional six-cell margin. Both lie inside the word. The test discards only the part of the tape outside the half-line being compared.

**Intervals between guarded positions.** Fix one candidate final head t. Take two guarded positions L and R with t < L < R. Keep the exact tape on [L,R], the head and state while inside, and the incoming direction. When the path leaves the interval, allow arbitrary exterior computation. Re-entry is possible only at the same edge, in the inward direction. Allow any state there whose edge instruction would keep its state and continue inward. For an unknown instruction allow both writes. The same rule applies if the source is outside. If the source is already to the left and the interval is correct we allow immediate success.

The true trace projects into this finite graph. Indeed, an outside excursion preserves the interval, and its first step back across the edge is among the transitions just allowed. Inside the interval the true step is followed exactly. An unassigned action in the interior or exhaustion of the node budget returns possible. A successful trace must exit to the left with the correct interval, because the final head is to its left. If the head exits with a wrong interval we still allow it to re-enter. Only absence of a successful exit after closure rules out that choice of t. For a sample with three guarded positions the full interval and its two adjacent subintervals are each necessary. Both final head choices have to fail before discarding the table.

**Reverse reachability.** Start at both full target configurations. Enumerate every instruction with matching next state and write at the appropriate predecessor head, and restore its read symbol. On a position guarded for both choices of t, drop instructions that change the state. Ignoring some direction constraints only enlarges the graph. The program rejects only when the whole backwards closure misses the specified source. An overflow or an excursion near the word boundary yields possible.

## From the seven paths to tests on arbitrary pairs

[Templates.lean](Templates.lean) proves the path expansion. [Shifted.lean](Shifted.lean) proves `all_pairs` for the same T with entry O. The two-step exit uses O1, J1 and E0. These facts hold in the raw numbering before any global renaming. Therefore every surviving `SevenBlank` witness must fulfill the strict pair and exit requirements, even on odd sums. See [Assembly.lean](Assembly.lean) and [Goals.lean](Goals.lean) for the implication to the frozen parent. The separate blank condition permits any starting row.

Python first tries a longer port prefix. A path can be rejected on a wrong halt, a guard violation for both endpoints or an infinite drift on the outward zero half-line. The next tests use [the collision and stack-window arguments](Obstruction.md#two-cells-in-different-rows). Two trajectories meeting in one complete head-relative configuration cannot have incompatible forced terminal sums. A closed overapproximation of a pair or blank trajectory must contain the requested target projection. Only an observed contradiction is counted. In particular, absence of a hit within the prefix is never a reason for rejection.

## What remains open

The programs target the exact statement in the first revision. They do not check kernels with different wiring, other finite sample families, arbitrary turning paths or arbitrary final translations. The [current controller draft](proposals.json) keeps the core and the blank requirement and asks for every handoff length directly. It no longer requires these seven particular straight-crossing witnesses.
