# 十阶五列阵列的偶交叉问题 · Independent lemma proposals

[Goldbach 母题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-mols-ten-cross-avoiding-shared-transpositions) · [讨论 #10561](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10561) · [20 条完整 Lean 题面](../change-sets/mols-ten-cross-lemmas-20261228.json)

## 登记顺序与范围 · Registration and scope

下表保留原有 20 个编号，便于核对题面。建议先核验第 5 项。两份单题申请共用 Goldbach 主研究台的 `mols-ten-cross` 路线，母题仍在动态路线 `default` 下。

- **第 5 项仅通过 [#15451](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/15451) 申请登记。** 两处 Lean 声明逐字相同。六文件证明包已在本地独立重建和重放。[公开复核](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/15451#pullrequestreview-6528697610)核对了量词、按整条线的并集计数以及取等的必要条件。
- **第 1 项优先采用 [#15710](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/15710) 的加强版。** 旧结论允许群阶为 1 或 2。四个和八个固定符号的两组排除均已在本地完成重放。加强版断言反例的自同构群只有恒等元。[公开复核](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/15710#pullrequestreview-6554894900)建议用它替代旧版。若采用加强版，请勿重复登记第 1 项。
- 其余 18 项可逐条审阅。上述两次复核限于公开题面与目录，私有证明尚未向研究台正式提交。母题还需处理自同构群平凡的阵列。

Please register item 5 only through #15451. The stronger statement in #15710 would replace item 1. The two reviews cover the public statements and catalogue changes. The private proofs have not yet been submitted for official verification. The remaining 18 items can be reviewed independently.

## 记号与范围

设 $X$ 是百行五列的十符号阵列，任两列的有序对投影均为双射。允许对列排序并逐列重标符号。以新前两列为 $r,s$，要求在 $r=0$ 时后三列为 $(s,s,s)$，在 $s=0$ 时为 $(r,b(r),c(r))$，其中 $b,c$ 为偶置换。称满足上述条件且 $b,c,c\circ b^{-1}$ 至少一个不含二循环的交叉为**合格交叉**。反例指没有合格交叉的合法阵列。

线 $(i,a)$ 是第 $i$ 列为 $a$ 的行。对线上的每一行 $t$ 和 $j,k\ne i$，题面中的相符置换族满足

$$
E_{i,a,k}\big(E_{i,a,j}^{-1}(X(t,j))\big)=X(t,k).
$$

不同方向的两条线在其余三列上的置换奇偶位若有相同的相等关系，则称它们兼容。第 5、11 项按**整条线的并集**计数。第 8、9、10 项的矩形支撑只计参与指定四行矩形的非中心行。第 10 项同时使用这两种集合。

## 原提案编号 · Original item numbers

| 编号 | 选中标题查看正式题面 | Result |
| ---: | --- | --- |
| 1 | [反例的完整自同构群阶为 1 或 2](../change-sets/mols-ten-cross-lemmas-20261228.json#L16) | Full automorphism group of a counterexample |
| 2 | [非平凡对称反例必有四固定符号正规形](../change-sets/mols-ten-cross-lemmas-20261228.json#L34) | Four fixed symbols in every symmetric counterexample |
| 3 | [八个固定符号的对称性保证合格交叉](../change-sets/mols-ten-cross-lemmas-20261228.json#L52) | A symmetry with eight fixed symbols forces a good cross |
| 4 | [三列投影的两个群阶联合限制](../change-sets/mols-ten-cross-lemmas-20261228.json#L70) | Joint order bounds on every three-column projection |
| 5 | [完全兼容组的线至少覆盖 86 行，含取等分类](../change-sets/mols-ten-cross-lemmas-20261228.json#L88) | At least 86 covered rows and the equality profile |
| 6 | [带标号正规形数与群阶的乘积下界](../change-sets/mols-ten-cross-lemmas-20261228.json#L106) | Weighted count of labelled normal forms |
| 7 | [反例的列作用忠实](../change-sets/mols-ten-cross-lemmas-20261228.json#L124) | Faithful action on columns |
| 8 | [3×3 组的矩形支撑至少 20 行](../change-sets/mols-ten-cross-lemmas-20261228.json#L142) | At least 20 rows in the rectangle support of a 3 × 3 block |
| 9 | [2×3 组的矩形支撑至少 17 行](../change-sets/mols-ten-cross-lemmas-20261228.json#L160) | At least 17 rows in the rectangle support of a 2 × 3 block |
| 10 | [五方向环的支撑重叠下界](../change-sets/mols-ten-cross-lemmas-20261228.json#L178) | Overlap of supports along a five-direction cycle |
| 11 | [恰覆盖 86 行时的漏行分布](../change-sets/mols-ten-cross-lemmas-20261228.json#L196) | Uncovered rows in the 86-row equality case |
| 12 | [37 格边界与 42 格赋值下的补全上界](../change-sets/mols-ten-cross-lemmas-20261228.json#L214) | Completion bound from 37 boundary cells and 42 prescribed cells |
| 13 | [兼容交叉总数为奇数且至少为 11](../change-sets/mols-ten-cross-lemmas-20261228.json#L232) | An odd number of compatible crossings, at least eleven |
| 14 | [三阶旋转下的 18 组或 27 组有向边](../change-sets/mols-ten-cross-lemmas-20261228.json#L250) | 18 or 27 blocks of directed edges under a cubic rotation |
| 15 | [指定 35 行不可补全与 34 行问题分解](../change-sets/mols-ten-cross-lemmas-20261228.json#L268) | A fixed 35-row obstruction and a reduction for 34 rows |
| 16 | [15 组足以保证合格交叉的行集](../change-sets/mols-ten-cross-lemmas-20261228.json#L286) | Fifteen sufficient row sets |
| 17 | [同一首列下的十个偶交叉原点](../change-sets/mols-ten-cross-lemmas-20261228.json#L304) | Ten even cross origins with one fixed first column |
| 18 | [相邻整数乘积的总和与局部上界](../change-sets/mols-ten-cross-lemmas-20261228.json#L322) | An adjacent-integer moment identity and bound |
| 19 | [不变有限集上的三边闭游走分解](../change-sets/mols-ten-cross-lemmas-20261228.json#L340) | Three-edge closed walks on an invariant finite set |
| 20 | [避开指定行全部坐标的六行计数](../change-sets/mols-ten-cross-lemmas-20261228.json#L358) | Exactly six rows avoid all coordinates of a given row |

## 依赖与边界

- **1 至 4、7、14、19**　完整自同构群按行、列置换对计数。第 1 项涵盖原来单独讨论的群阶被 3 或 5 整除的情形。第 2 项的本地证明使用第 3 项及对称型分类。第 2 项只刻画有非平凡对称性的反例。第 4 项允许投影上的对称无法延伸到全阵。第 19 项是已公开的[通用工具](https://github.com/XFDG/goldbach-proofs/blob/6a1073c32763c8fea01162eb112d633941ef805a/lean/Conjectures/Goldbach/OrderThreeEdgePartition.lean)。
- **5、6、8 至 11、13**　第 5、11 项均假设每条线在每一其他方向至多有三个兼容伙伴，无须假定母题失败。第 6 项计算不同的带标号行集。第 13 项计算线对，多个线对可对应同一行。第 8 项的本地证明使用第 9 项，第 10 项使用第 8 项。分别核验时可按 9、8、10 的次序处理。
- **12、15、16、18、20**　第 12 项给出补全数的上界。第 15 项排除列出的 34 行与 $(7,1,6,4,5)$ 同时出现，并把单独这 34 行的不可补全性归约到其余 31 个分支。第 16 项的结论是包含任一指定行集即有合格交叉。第 18 项的任意整权公式与第 20 项的六行计数给出局部检验。
- **17**　复核 [Relestic 在原帖中的观察](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10561)。请保留原归属。相关前置工作包括 quietsmile 的[偶交叉归一化](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-mols-ten-even-cross-normalization)与[符号相容性限制](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-mols-ten-compatible-sign-restrictions)。如有等价登记，请直接沿用。

## 核验记录 · Verification scope

20 条独立题面各自只需 Mathlib。使用 Lean 4.36.0 和仓库锁定版本，在本地核对每条题面与证明结论、重放对应入口，公理检查仅涉及 `propext`、`Classical.choice`、`Quot.sound`。大型证明复用了已有依赖对象。第 5 项另从六个源文件在空项目对象目录中编译、重放，并通过本地打包检查。题面 SHA-256 为 `8daf6f9c51a587c3126d4b759cbf7870ce3e64b91c4364d152726eea7fa8c0aa`，不含末尾换行。

These are proposed tasks for the Goldbach desk. The parent asks for an even normalized cross in which at least one of the three relative permutations has no 2-cycle. The local replay for the stronger proposal rules out the order-two case. The case of trivial symmetry remains open. Every statement is closed over Mathlib. The local proofs share intermediate results as indicated above. Entry-point replay reused existing dependencies for large proofs. Item 5 also passed a clean six-file rebuild. Official verification requires registered tasks and separate private submissions. Please have a second reviewer compare the hypotheses, quantifiers and conclusions in both languages.

背景文献为 Gill 与 Wanless 的 [Pairs of MOLS of order ten satisfying non-trivial relations](https://arxiv.org/abs/2204.10996v1)。具体命题的出处与讨论链接见各条 `source` 字段。这里的优先级只用于复核，未对各条的首创性或可得积分作出判断。
