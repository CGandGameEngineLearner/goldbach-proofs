# What changing one row of the R table can and cannot do

[Back to the proposal](README.md) · [Executable check](one_edit.py) · [Fixed data](https://github.com/skayla2007/goldbach-18-one-mark/blob/d213786442300445db2086620d0ac983001b5814/machine.json)

**Scope.** Take the fixed binary R table, keep its indexing A to R and replace the instructions of at most one state. Start, entry and stop may then be chosen freely, with entry distinct from stop. This covers a global renaming as well. None of these tables can meet the strict challenge. This is a finite computer-assisted exclusion with a Python checker. It gives no bound for unrelated designs, the relaxed specification or edits across different rows.

**中文摘要。** 保持 R 表的行标签，允许任选一个状态重填它的两条指令，之后可任选初态、入口与停机态并统一换号。所有方案均不满足严格原题。程序使用完整前驱闭包、有限错误停机、重复配置和单侧漂移排除候选。任何未走完的搜索都保留为可能，不凭超时淘汰。此结论只针对原表的单行改法，未作 Lean 认证。

## Size and necessary tests

Every cell has 73 options, including undefined. There is one original table, 36 × 72 = 2,592 changes of exactly one cell, and 18 × 72² = 93,312 changes in both cells of exactly one state. We use necessary tests only.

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
```

The forward cutoffs limit certificate searches. Removing a certificate without finding another one makes the checker retain the option and ultimately fail if it cannot discharge it.
