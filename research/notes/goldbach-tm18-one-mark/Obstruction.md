# A two-cell exclusion around the R table

[Back to the proposal](README.md) · [One row](one_edit.py) · [Two separate rows](two_edit.py) · [Final infinite cases](Exceptions.lean) · [Fixed data](https://github.com/skayla2007/goldbach-18-one-mark/blob/d213786442300445db2086620d0ac983001b5814/machine.json)

**Scope.** Take the fixed binary R table, keep its indexing A to R and replace at most two of its 36 instructions. Start, entry and stop may then be chosen freely, with entry distinct from stop. This covers a global renaming as well. None of these tables can meet the strict challenge. Python checks the finite elimination, with the last four cases discharged in Lean. This gives a distance bound of **at least three edits** from this particular table. It gives no bound for unrelated designs or the relaxed specification.

**中文摘要。** 保持 R 表的行标签，允许任选至多两格修改，之后可任选初态、入口与停机态并统一换号。所有方案均不满足严格原题。程序使用完整前驱闭包、有限错误停机、重复配置和单侧漂移排除候选。任何未走完的搜索都保留为可能，不凭超时淘汰。共排除 3,268,512 种非平凡改法。有限筛选由 Python 执行，最后两张表的四种入口由 Lean 证明在 C(1,2) 永不停机。仅限严格原题和这张基准表。

## Size and necessary tests

Every cell has 73 options, including undefined. There is one original table, 36 × 72 = 2,592 changes of exactly one cell, and 18 × 72² = 93,312 changes in both cells of exactly one state. Changing one cell in each of two different rows adds 153 × 4 × 72² = 3,172,608 other tables. This partitions all 36 × 72 + (36 choose 2) × 72² = 3,268,512 nontrivial edits. We use necessary tests only.

* Some blank start must reach the pair C(2,2). Even the local window at offsets 0 through 6 must be `1110111`.
* C(1,2) must reach H(3), which has ones precisely at −1, 1, 2, 3, with the head at zero. Likewise C(1,3) must reach H(4). Only a state whose zero cell is undefined can be the stop.
* C(2,2) must reach C(4,2), and C(2,4) must reach C(1,5), all using the same entry.

The unedited table fails the blank test for every start. As a separate diagnostic, C(3,5) to C(8,2) in 206 steps uses all 35 defined instructions. So do C(2,2) to C(4,2) in 52 steps and C(4,2) to C(3,3) in 56 steps taken together. Coverage alone would not rule out a different successful trajectory.

## Exact backwards filter

Translate the target so the final head is at 0. A previous head was one cell to the left or right. Its action must write the bit now there, move toward the new head and enter the new state. Its read bit uniquely recovers the old tape on that cell. All other cells stay unchanged. This gives every immediate predecessor, even when the action overwrites its input.

In the original table E0 is the only undefined cell. The complete backwards closure from E at H(3) has just three elements, with the same tape in each. The (state, head) pairs are (E,0), (M,−1), (B,0). None is a translate of C(1,2), which has five ones. If the stop remains E, a successful modified path must include an edited cell. After its **last** use of any edited cell it follows only original instructions. Its last edited action must therefore enter one of those three configurations. Reading the two possible predecessor positions gives exactly

```text
1RE  1LE  0LM  0RM  1RB  1LB
```

For a single edit, defining E0 removes every possible halt. Replacing a defined cell by undefined can only truncate an old blank path. The remaining possibilities reduce to 35 × 6 − 2 = 208 changes because M1 and B0 already carry two of those actions. Over their 3,744 blank runs we find 316 halts, 1,017 repeats and 2,411 one-sided drifts without the required window. The last certificate is at step 46.

For two changes in one row, a newly undefined zero cell may serve as an alternative stop. In this case we bypass the six-action filter and retain both stops where appropriate. A second backwards test starts from the required outputs **of the modified table**, tries all compatible entries, and checks for translated inputs. This test excludes an entry only after exhausting its backwards closure. At the size cap it retains every entry. The final forward checks keep any inconclusive outcome.

| First exclusion for the two-cell changes | Tables |
|---|---:|
| No possible stop on zero | 5,184 |
| Impossible last edited action | 73,061 |
| No blank start can even reach the local window | 14,994 |
| No eligible entry and stop survive the backwards H(3) test | 66 |
| Required pair update fails backwards | 6 |
| Boundary fails forwards for all remaining labels | 1 |
| Total | 93,312 |

## Finite certificates for infinite forward runs

A configuration stores its state, absolute head and finite set of ones. If a state and the head-relative set of ones repeat, every future observation repeats up to translation. A halt is checked at the configuration with no next instruction, after checking its window.

For a nonzero displacement from head h to h′, let σ be its sign. In coordinates relative to h and oriented by σ, take the minimum coordinate B of **all** head positions in the intervening segment. In the blank test include every position of the seven-cell observation windows too. For a left drift this lowers B by six.

If the states agree and the two head-relative tapes agree on σi ≥ B, every read and observed window of the segment can be replayed translated by h′−h. All writes replay identically. The half-line for the next period is contained in this one because the displacement goes in the positive oriented direction. Hence the same agreement holds at the next boundary, and induction covers all later times. A nonempty symmetric difference outside the half-line is harmless. For boundary runs only future halting is at issue, so the window margin is unnecessary.

```sh
python -B one_edit.py /path/to/goldbach-18-one-mark
python -B two_edit.py /path/to/goldbach-18-one-mark
```

The forward cutoffs limit certificate searches. Removing a certificate without finding another one makes the checker retain the option and ultimately fail if it cannot discharge it.

## Two cells in different rows

The second script enumerates every unordered pair of distinct rows, one input bit per row, and both replacement actions. It reconstructs the set of possible stops from scratch, including edits that move the only undefined zero instruction away from E. A last-edit test is used only if the sole possible stop is still E. The two programs count first exclusions separately.

| First filter | Tables |
|---|---:|
| No undefined zero cell | 175,032 |
| Impossible last edited action | 2,485,203 |
| Blank test | 508,504 |
| Backwards boundary test | 3,117 |
| Backwards pair tests | 186 |
| Forward boundary tests | 135 |
| Deferred | 431 |
| Total | 3,172,608 |

Those 431 tables have 1,256 remaining (entry, stop) choices, with the blank start still free. Incompatible futures exclude 952 choices, local window closure excludes 59 on boundaries, 239 on pairs and 2 on blank starts. The remaining four are handled below. The sizes and times in the program limit attempts to find certificates, never the validity of paths.

### Incompatible futures, including odd sums

For a chosen finite cutoff, follow just the **required mathematical successors** of each C(p,q) with q ≥ 2. If p=1 is reached below the cutoff, label the input by the forced output number p+q. Otherwise label it 0 on reaching the cutoff or higher. The calculation terminates since each sum either increases by two or stays fixed while p decreases. Primality is checked by trial division on small inputs.

Under the strict rules, a positive label n forces eventual halt at H(n). Label zero cannot halt at any H(n) below the cutoff. Indeed, all later required pairs have sum at least the cutoff. A finite chain ending at p=1 forces its own output, and an infinite chain cannot halt since every link takes positive time. Determinism also prevents an earlier halt en route to a required successor. No conjecture about sufficiently large even numbers is needed.

Two runs that share even one complete relative configuration have the same future. They cannot have different labels. Testing only an initial portion of each run is safe because the contradiction is an **observed** collision, not an absence of progress.

### Window closure

The function `separated` uses an overapproximation. It stores a local configuration consisting of state, read bit and w neighbours on each side, with w equal to 6 or 8. For each side it also stores possible extensions of every w-bit word by one farther bit on the corresponding head-relative stack. All initial subwords, including the infinite zero suffix, are seeded.

A move pushes the written bit onto one stack, creating just one new outer word of length w+1 at its front. Popping the other stack uses each recorded extension of its top word to form the next local configuration. Every old pop waiting on this word is revisited whenever another possible extension is found. Thus at closure every actual configuration projects into the computed set and all extension facts on its stacks are represented, by induction on time. Truncation and mixing contexts can create false positives. A target whose projection is absent at closure is impossible. Reaching the cap always keeps the candidate.

### Remaining infinite runs

[Exceptions.lean](Exceptions.lean) imports the same pinned table and modifies the indicated cells. It transports the two list representations to integer tapes via `step_machine`. The statements `no_right` and `no_left` say that for every time n the run on C(1,2) remains defined. Reaching a prescribed halt would make the run undefined one step later.

| Changed cells | Entry | Stop | Obstruction |
|---|---|---|---|
| B0 = 0RM, H0 = 1RA | L, M, R | E | At steps 41, 39, 43 respectively, the head is in H with right word 0100011. Each positive-time cycle extends the internal zero block and adds a 1 to the left stack. |
| B1 = 1LB, G1 = 0LK | G | E | Starting immediately in G with right word 110111, each cycle inserts another 0 after the first 1 and returns to G. |

The first cycle is `span(l,k) → span(1::l,k+1)` with right word 01 followed by k+1 zeros and 11. The second is `grow(k) → grow(k+1)` with right word 1 followed by k zeros and 10111. The verifier checks the prefixes by kernel reduction and proves the cycles by induction on the lengths of the scans. The finite enumeration and the correspondence between its four printed tuples and these definitions remain part of the Python and human audit.
