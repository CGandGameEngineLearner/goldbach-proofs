# 有限实数集的仿射耗散门槛

称有限集 $D$ 仿射耗散，如果它任意两个等基数子集的和相等时，这两个子集就相同。八个互异实数总能选出五个仿射耗散元素，十四个互异实数总能选出六个。这两条提取定理和下列二进递推见 Plasma 的研究笔记。[八点定理](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/research/erdos_963/affine_eight.md) · [十四点定理与递推](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/research/erdos_963/affine_fourteen.md)

**实数转移。** 对有限实数集 $A$，整数模型给出单射 $g\colon A\to\mathbb Z$，保持并反映任意两个子集的和是否相等。整数提取在 $g(A)$ 中产生所需点集。取其原像保持基数，任意等基数子集和碰撞都会在整数像中产生相同碰撞，所以原像亦仿射耗散。[整数模型源码](https://github.com/plasma-ai/erdos/tree/5c555a89c6305fa110d3280c5e3561bfaff946da/lean/Erdos/Problem963)

**精确性。** 在 $\{0,1,\ldots,6\}$ 的全部 21 个五元子集中，每个至少有两个不同的二元子集和相等。在 $\{0,1,\ldots,12\}$ 的 1716 个六元子集中，1712 个已经有二项和碰撞。余下四个各有一条三项和碰撞，表中两边元素的并集就是对应的六元集。

| 左边三项 | 右边三项 | 和 |
| --- | --- | --- |
| 0, 1, 12 | 2, 4, 7 | 13 |
| 0, 6, 9 | 1, 2, 12 | 15 |
| 0, 10, 11 | 3, 6, 12 | 21 |
| 0, 11, 12 | 5, 8, 10 | 23 |

检查方法是对每个子集 $D$，分别比较其中二元、三元子集的不同和的数量与 $\binom{|D|}{2}$、$\binom{|D|}{3}$。其中一个严格变小即得反例。大于给定门槛的集合可以先任取门槛那么多的元素，更小的反例可以取上述区间的子集。由此，$n$ 个实数必含仿射耗散五元集当且仅当 $n\ge8$，必含仿射耗散六元集当且仅当 $n\ge14$。

**任意维数。** 对任意 $t\ge0$，超过 $13\cdot2^t$ 个实数中总能找到 $6+t$ 个仿射耗散元素。在整数模型中，当所有点奇偶性相同时，减去最小值并除以 2 可缩小非零直径，同时保留等基数子集之间的和关系。当两种奇偶性都出现时，在较大的一类提取仿射耗散集，再加入另一类的任意一个元素。平衡的有符号关系模 2 后，新元素的系数只能为零。于是，若每个仿射耗散子集至多有 $d\ge5$ 个元素，则原集大小至多为 $13\cdot2^{d-5}$。

**用于通常耗散。** 若整数集中的所有点属于模 $N$ 的同一个可逆剩余类，且 $6+t<N$，上述 $6+t$ 个点也通常耗散。任意两个和相等的子集，其元素个数模 $N$ 相同，又都小于 $N$，所以元素个数相等，进而由仿射耗散得到两个子集相同。特别地，模 8 的单一奇数剩余类没有通常耗散七元子集时，最多有 26 个元素。

## Lean 入口

这些定理均位于 `Erdos963.OrderedAffine`。所有列出的模块已在 Lean 4.36.0 与仓库固定 Mathlib 下核验，公开入口只依赖 `propext`、`Classical.choice`、`Quot.sound`。

| 模块 | 主要入口 |
| --- | --- |
| `Erdos963RealAffine` | `eight_reals_affine_five_set`、`fourteen_reals_affine_six_set` |
| `Erdos963SharpThresholds` | `seven_reals_without_affine_five`、`thirteen_reals_without_affine_six` |
| `Erdos963ExactThresholds` | `affine_five_threshold`、`affine_six_threshold` |
| `Erdos963AffineGrowth` | `real_affine_growth`、`real_card_le_of_affine_dimension` |
| `Erdos963UnitGrowth` | `unit_class_ordinary_growth`、`mod_eight_class_card_le_twenty_six` |
