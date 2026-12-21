# 从单标记机到空带 18 态挑战

[原题](https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-goldbach18-behavior-challenge) · [讨论 #9250](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250) · [单标记机][mark] · [两份中英文题面](proposals.json) · [Lean 命题与推导方向](Goals.lean) · [局部排除](Obstruction.md)

**严格原题仍待解决。** 这里给出一台可复核的非空带机器、两道空带候选题和一张独立的部分表。材料供路线讨论与非作者复核。未改动题库，未提交原题答案，不申请验收或积分。下文的证明状态均指本地 Lean 检查，另标明的 Python 结果独立计算。

> **English summary.** One initial 1 at −8 suffices for the R machine to search for a least counterexample. Its boundary output has an extra 1 at −2. The strict blank challenge remains open. We prove `SevenBlank → Parent → PrefixBlank` and the halting criterion for the last specification. A separate table realizes all non-prime-pair transitions and the exact exit but fails on (2,2). Neither table can be presented as a strict solution. See [bilingual drafts](proposals.json), [replay instructions](#replay) and the [two-cell exclusion](Obstruction.md).

## 单标记版已经做到了什么

[原表][machine]有 18 个工作态 A–R，双向无限单带，字母表为 0 和 1。初态 R，头在 0，**只有 −8 为 1**。机器无须预先写入素数表。按原题约定，缺失指令表示停机。为使初态编号为零，[Bridge.lean](Bridge.lean) 交换了 A 与 R 的编号，未改动作。入口 O 的编号是 14，停机态 E 的编号是 4。

用读头作坐标原点。C(p,q) 只在整数区间 [0,p] 和 [p+2,p+q+2] 置一。H(n) 只在 −1 和 [1,n] 置一。H†(n) 另外在 −2 置一。所有到达均要求正步数和整带相等。

| 原题条件 | R 表的结论 | 本地 Lean |
|---|---|---|
| 入口与停机态不同 | O ≠ E | `marked_spec` |
| 空带从状态零到 C(2,2) | 单标记起步，435 步到 C(8,2)。原表任一空带初态都到不了指定的 O 入口 C(2,2) | `boot`, `blank_not_boot` |
| 所有 p,q ≥ 2 的双素分支 | 到 C(p+q,2) | `pair_rules` |
| 同一范围其余分支 | 到 C(p−1,q+1)，含左素右合 | `pair_rules` |
| 对 q ≥ 2 从 C(1,q) 到 H(q+1) | 恰好两步到 H†(q+1) 并停机。逐格比较只差 −2，之后无法再到 H | `two_steps`, `exact_difference` |
| 所有 H(n) 均无下一步 | H 和 H† 都读 E0，无指令 | `standard_halt`, `tagged_halt` |

判素与更新对**所有合法预置数对**成立，包括总和为奇数的情形和空带搜索未必访问的数对。3 作为加数正常参与。进入 C(8,2) 后从 10 开始逐个偶数搜索。此前 4、6、8 分别用 2+2、3+3、3+5 处理，见 [原构造][mark] 的 `initialCases` 和 [Relaxed.lean](Relaxed.lean) 的 `marked_spec`。

[Applications.lean](Applications.lean) 的 `mark_halts` 给出停机当且仅当强哥德巴赫猜想为假。`Spec.first` 与 `Spec.stopped` 给出更强的双向说明，若存在最小反例 n 就会到 H†(n)，任何停机结果也必对应最小反例。这仍未判定机器最终是否停机。全零带上，原表只有从 E 出发会立即停机，其他起态永不停机，见 `blank_halt`。

**两个直接修补均失败。** 仅换初态无法启动。把 O1 从 `1RM` 改成 `0RM` 虽然会得到精确出口，但 C(2,2) 第 6 步起在 H 状态向左漂移，永远到不了 C(4,2)，见 `erase_exit` 与 `erase_breaks_pair_rules`。更一般地，[有限排除程序](Obstruction.md) 排除了仅改一格或两格的 3,268,512 种方案。即使另选初态、入口和停机态也至少要改三格。这个局部结论只针对 R 表和严格题面。

## 两道可独立复核的候选题

[Goals.lean](Goals.lean) 将 `Parent` 与原题的冻结文本对齐。`proposals.json` 是仅供维护者评审的本地批次草案，ID 尚未登记。两题都要求显式、可执行的同一张表和 Lean 证书。请保留原题门槛。若只考虑一道直接服务严格原题的题目，建议优先审查第二题。

| 候选题 | 需要交付 | 与原题的方向 |
|---|---|---|
| [PrefixBlank](Goals.lean) · `L-goldbach-tm-eighteen-blank-certified-prefix` | 选 m ≥ 2，从全零带进入 C(2m−2,2)，证明全部跳过的偶数 4 到 2m−2 有分解。完整保留全称数对规则。输出可统一选 H 或 H† | 原题取 m=2 和 H 即可推出此题。反向只证明了空带停机判据与最小反例输出 |
| [SevenBlank](Goals.lean) · `L-goldbach-tm-shifted-seven-blank-controller` | 选共享位 w，按移位判素核约束 27 格，补全余下 9 格。在同表上给出七段满足直穿条件的回写和一次从空带到 C(2,2) 的启动 | 此题推出原题的全部五项要求。排除此题仅排除一条充分路线 |

第一题允许有限前缀，但每个漏过的偶数都要有素数分解证明。没有可选择跳过的无穷族。取 m=5 和 H† 正好保留单标记版的数对、前缀和输出规格，剩下的工作是**在保持这三项的条件下同时解决空带启动**。这里不要求沿用 R 表。即使改变一个动作，也要重新证明被影响的通用行为。

[Relaxed.lean](Relaxed.lean) 为任意初始配置、任意符合规格的表证明停机判据。若猜想成立，正步的阶段推进给出在任意指定时刻之后仍存在的配置，与已停机矛盾。若有最小反例，有限前缀保证不会越过它。抵达该轮后，合数扫过引理将读头送至 C(1,n−1)。确定性与终态唯一性锁定输出。这个论证对原始单标记版及第一道候选题共同适用。

### 严格路线怎样缩成七条回写

指定行使用 A=0 到 R=17 的原始编号，和上节给单标记机换号是独立操作。移位判素核的 D0 在 `0RO` 与 `1RO` 间选一次。未定格恰为 `C1 J0 O0 P0 P1 Q0 Q1 R0 R1`。每个动作写一位、左右移动一步并进入下一状态，或缺失。E0 必须缺失。启动可任选原始行，最后用一个全局置换送到状态零。

| k | 交接带类型 | 样本 (x,z) | 目标 |
|---|---|---|---|
| 0 | 左合 | (2,2), (3,2), (4,2) | C(p−1,q+1) |
| 1 | 左素右合 | (2,2), (3,2) | C(p−1,q+1) |
| 2 | 双素 | (2,2), (2,3) | C(p+q,2) |

这些是**判素后的交接带**，不是从相同数字的 C(x,z) 抽测。对左合、右合，令 d 为相应合数的最大真因子，三个长度参数分别为 (p−d,d,q) 和 (q−d,d,p)。双素使用 (p,2,q)。精确头位和每格初末符号见 [Templates.lean](Templates.lean) 的 `port`、`dest`。小样本中前两参数均取 x。回写末头在绝对坐标 0 或 1，每段可独立选择。每次经过 `grows` 指定的可能加宽格，离开与进入方向相同，离开时状态不变，可改写符号。

1. [Templates.lean](Templates.lean) 的 `expand_one` 组合七模板与扫描伸长，证明分支内的代表轨迹推广到全部允许长度。它证明任意整数格落在某个复制区间中，因而得到整带相等。
2. [Shifted.lean](Shifted.lean) 将绝对头位轨迹转为原题相对坐标，对第二块任意偏移重用同一判素核，并用最大真因子的界校验参数。`all_pairs` 给出两项全称更新。
3. [Assembly.lean](Assembly.lean) 用两步停机引理得到精确 H，用同一置换重编号所有动作、配置和启动行。[Goals.lean](Goals.lean) 的 `seven_to_parent` 把独立草案接回冻结原题。证明没有预设满足这些要求的表一定存在，也没有给成功路径设统一步数上限。

### 一张可继续改的部分表

下面是另一张试验表 **S5**。按 A 至 R 顺序，每个词为读零、读一两条连续指令。w=1。

```text
1RA1RK 0LM0RB 0RN1RP 1RO0RB ---1RD 0RF1LM 0LG1LH 0LH0LI 0RA1RL 1LQ1RE 1RC1RD 0RL1RF 1LG1RB 0RN0RB 0RO0RJ 1RQ1RP 0LR0RP 0LO1LR
```

[Five.lean](Five.lean) 用稀疏纸带和 Lean 内核计算验证五段非双素回写，依表中顺序用时 21、24、27、17、20 步，均回到坐标 1。`Five.nonprime` 覆盖全部 p,q ≥ 2 且至少一个数为合数的输入。`Five.exact_exit` 覆盖全部边界输入并精确停止。**双素失败**，从 C(2,2) 第 8 步起，O0 读到向右全零的半带，执行 `0RO` 永远右移。`Five.failure` 在 Lean 中排除了晚些时候到 C(4,2) 的可能性。不能将这张表的出口与 R 表的双素更新拼作一个存在性证明。

[ports.py](ports.py) 提供试表入口，可直接换成自定义的 18 个词。它逐步检查七个样本的直穿约束和整带，并从所有 18 个原始行试启动。超出步数仅返回未确定。满足样本后仍须构造 Lean 轨迹证书。

## 和已有研究台模块的关系

- [单标记机][mark] 已被 [移位判素核的说明][trial] 列为参考，另一个来源为 cyanseek 的 TMFlexible。该模块的正式工作与这里的 R 表各自独立。感谢 [Alkaid910 的判素核][trial-commit]、[七模板][seven-commit]与[扫描伸长][sweep-commit]。本提案在这三个已核验结果之上完成同表条件推导。
- 单标记表直接满足 `TmEighteenPairRulesCompositeSweep` 和 `TmEighteenPairRulesEvenStageAdvance` 的数对前提，见 `sweep` 和 `advance`。另复用运行拼接、终态唯一性、停机行、两步分派和严格停机判据。共十个已核验入口的来源与哈希见 [inputs.sha256](inputs.sha256)。
- 原题停机主定理要求严格的初态与 H。单标记版使用推广后的 `Spec`。固定十二态判素核加六态控制的合成题另有指定内部接线，这里没有证明兼容。也未解决 16、17 态挑战或证明任何全局最小性。
- [留末位试除的单轮题][reserve-round]与[数对交接题][reserve-pair]另行指定了一组接线。其 O1 为 `0RN`，R 表为 `1RM`，S5 为 `0RJ`。留末位方案的左块交接孔位也不同，数对交接定理带有整轮规律前提。现有 R 表的全称更新不能代替该前提，S5 的五段轨迹也不能原样套用。
- 若直穿过强，可以探索 [逐格日志提取][extract] 与 [逐格日志重建][realize]，允许格内折返和换态。还需证明能拼接不同长度的日志以及同一转移表的一致性。上述推导不依赖这两项新结果。

## Replay

Use Python 3.10+, Git and Elan. The desk sources are pinned to [038ff69][base], Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The two one-mark Lean files come from a separate [checkout][mark]. No private receipt or account is needed.

```sh
# From the root of the checkout containing this note
git clone https://github.com/skayla2007/goldbach-18-one-mark.git ../goldbach-18-one-mark
git -C ../goldbach-18-one-mark checkout --detach d213786442300445db2086620d0ac983001b5814
(cd lean && lake exe cache get)
python -B research/notes/goldbach-tm18-one-mark/verify.py --mark-repo ../goldbach-18-one-mark
# Separate exhaustive check of edits to two distinct rows
python -B research/notes/goldbach-tm18-one-mark/two_edit.py ../goldbach-18-one-mark
```

The verifier checks the parent statement SHA-256 `cc7582eb931341ebb0646ff4eae47217e23c850d330dc96aa3d97f8628ad215c`, matches the exact two proposed statements, checks input hashes and dependency revisions, runs the one-row check and the five-path replay, compiles 32 modules in a temporary directory and checks 26 axiom reports. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. On a newer checkout with changed inputs, pass `--lean-root PATH` pointing to the pinned desk's `lean/` directory. Use `--packages PATH` to reuse a matching Lake packages cache. Use `--statements-only` for a quick text check. The second Python command can take several minutes. Compare its four printed tuples with [Exceptions.lean](Exceptions.lean). The enumeration itself is separate from the Lean proof.

For the bilingual proposal review, the bundled `goldbach-research-loop` scripts from CLI 2.13.0 validate the local draft with `python publish_tasks.py validate PATH/TO/proposals.json`. The JSON includes automatically computed provisional `points_base` values solely to exercise the batch schema. Only the maintainers can decide whether to adopt, edit, score or publish these drafts. The independent goals are self-contained. The ten desk modules are used to **prove the implications** in the note and are not prerequisites of the two statements.

## 来源

R 表的来源与差异见 [原作者说明][mark]，包括 [Cryptids Core12][core12]、[STARDUSTLC666 的 F12][f12] 与 [pacholigoooo 的 JQuick][jquick]。本笔记使用清单锁定的外部源码做本地复核，不复制这些项目的源文件。原题的 19 态基准来自 [Google DeepMind Cryptids][base19] 的 Teruhashisama 与 Gemini-neon。研究、形式化和整理使用了 Codex 辅助。

[mark]: https://github.com/skayla2007/goldbach-18-one-mark/tree/d213786442300445db2086620d0ac983001b5814
[machine]: https://github.com/skayla2007/goldbach-18-one-mark/blob/d213786442300445db2086620d0ac983001b5814/machine.json
[trial]: https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/038ff695eea1f39d950c17cfd0d5cd6aa197924d/lean/Conjectures/Goldbach/TmShiftedTrialCore/Base.lean#L6-L9
[trial-commit]: https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c60b17955e68965e08df3a65595a3aac71e3591b
[seven-commit]: https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/dbac1675f53e3487395e926665224c71d38fe156
[sweep-commit]: https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/6913a00edd2a11e5f95e27b768232bf7dfe5e819
[base]: https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/038ff695eea1f39d950c17cfd0d5cd6aa197924d
[extract]: https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-cell-log-extraction
[realize]: https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-cell-log-realization
[core12]: https://github.com/google-deepmind/cryptids/blob/b4d84c3c5a9561a5b5eaac611262014a367e8446/Cryptids/Core12.lean
[f12]: https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/f7862897a0b2c1575cf938e3a9a3ff26889b6280/lean/F12PairRules18.lean
[jquick]: https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20559332
[base19]: https://github.com/google-deepmind/cryptids/blob/e525a72eafd243c034206e4a1ac2220f63661518/artifacts/goldbach_19/machine.txt

[reserve-round]: https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-reserve-divisor-round
[reserve-pair]: https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-reserve-pair-frontier
