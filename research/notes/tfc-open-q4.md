# 开放题　五坐标捕获之后，谁达到原能量最低值？

## 可以从哪里下手 / Where to start

- **隔离一个参考解。** 先用 1.1 排掉常数模太小的区，再给 Route 255 的参考真零点一个带有理端点的五维盒。缺 1.2 的具体盒、导数逆界与余项界。
- **证明盒外都输。** 用 Route 254 的常数模上界和 Route 256 的谱椭球把其余候选分盒。缺 1.3 的逐盒完整残差排除，或严格超过参考点能量的下界。
- **给五个坐标做宽度证书。** 在真实最小点集合上给每个坐标的上下端点。缺五个宽度都为零的有证据估计。
- **先做什么。** 1.1 是正式题 L-tfc-q4-positive-constant-mode。1.2 仍是待认证接口。Remark 1.1 的球面谱入口可供换算时核对，指数、归一化和模型各按题面。
- **已试捷径。** 单侧矩界仍容许真实残差不为零的试探，不能据此判定驻点。

- **Isolate a reference solution.** Use 1.1 to remove small zero modes, then put the Route 255 reference zero in a rational five-dimensional box. Item 1.2 still needs explicit endpoints, an inverse derivative bound and a remainder bound.
- **Exclude or beat every exterior box.** Cover the remaining region using the Route 254 zero-mode bound and the Route 256 spectral ellipsoid. Item 1.3 needs a certified nonzero residual or a certified energy above the reference on every relevant box.
- **Certify five widths.** Bound both ends of each coordinate on the genuine minimizer set. The missing result is that all five widths vanish.
- **Available task.** Item 1.1 is L-tfc-q4-positive-constant-mode. Item 1.2 awaits certification. The Remark 1.1 spherical spectrum helps check conversions, with exponents and normalizations kept at their respective values.
- **Shortcut already tested.** The one-sided moment bounds admit a test with nonzero true residual.

**近期进展（纸面推导，待独立核验和 Lean）。** 在 Route 251 的 $R=10$ 图中，每个满足物理带的非负、非零完整驻点都有 $x_0>7/1000$。这排除了原点附近的一片区域。它留下参考根的有效隔离及其余区域的全局最低能量比较。

**Recent progress (paper derivation, independent and Lean checks pending).** In the Route 251 $R=10$ chart, every nonnegative, nonzero full stationary field in the physical band has $x_0>7/1000$. Effective isolation and the remaining global energy comparison are open.

**题号 L-tfc-q4-ground-comparison。** 在 (N,α,p,q)=(3,1,3/2,4) 固定 Gamma 归一化核与两个单位系数。对每个实函数 w，记 A=∫|w|²、B=∫|w|⁴、D=∫(I₁∗|w|³ᐟ²)|w|³ᐟ²。此时 E=A/2+B/4−D/3，P=3(A/2+B/4)−4D/3。题目比较所有非零非负 L²∩L⁴ 原方程解，它们满足自己的 P=0，且能量不高于任一非零实值 P=0 竞争者。被冻结的是“任意两个这样的解相差一次平移”。真假未知，可给证明或反驳。[GHLM 的约束与基态定义](https://doi.org/10.1112/jlms.70115)

## 为什么不用五个抽象实数代替原题

TF-000 把每个原基态居中后，Route 251–256 才把它放入真实五坐标紧集 K。每点还要过高频恢复、原方程残差和物理可行性检查。在合格驻点上 A=7E，使最小 A 的点对应原能量最低者。五个坐标上“所有点的最小者唯一”只有在 K 以及往返关系都已证明时才能接回此题。相关项目结论是纸面证明和内部独立复核，未经同行评审。[路线的四个接口](tfc-main-single-point.md)

## 两种不同的证明交付

* **隔离加全域比较。** 给参考真零点明确的五维隔离域，证明该域内只有它。对外部每个合格驻点证明 A>A★，便完成原题。外部某点的 A=A★ 还需要证明再没有更低者，或直接证实它达到全外域的最小值。若它更低，只得到参考点不是基态。
* **不指定参考点。** 设 S 为 K 上 A 的全体最小点。分别求 S 在每个坐标上的宽度。五个都为零，且 S 非空，便只有一组五坐标；完整恢复给出同一个原居中态。若某个严格正，紧性给出两个取到端点的不同原基态。实际五宽度均未认证。

另一个现成起点是对两个真正基态构造完整尾部的合法中间态。保留原约束后，其相对能量为 (1−H_C+W_C)⁴/(1−H_D+W_D+G_K)³。两个端点方程给出 Volterra 边缘条件，已有纸面结果控制 G_K、W_C、W_D 的符号。分子、分母都会改变，尚缺同一对真实函数上足够强的联合交叠下界。边缘 Cauchy 估计给相反方向；抽象二点反例已排除只用边缘信息的推断。

建议按可交付的严格余量选择下一项。有效隔离域、外域一个带完整误差的闭盒、一个能够覆盖全部真实极小者的坐标宽度界，都应附清楚适用集合。整点肯定答案不决定邻近参数，整点反例则可直接反驳总题。[全参数题](tfc-open-universal.md)

## 后续认证

1.1 单列正式题。1.2 的有效有理隔离盒尚缺带具体端点的认证、导数逆界和余项界。Route 255 的定性局部孤立仍可复用。1.3 的区外排除或严格能量比较仍未决。
