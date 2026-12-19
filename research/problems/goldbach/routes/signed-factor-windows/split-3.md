# 第三批的因子线与深弧系数 / Factor lines and deep-arc coefficients

## 第三带的二点能量

固定正整数因子 $a,b$ 与目标 $n$，令 $g=(a,b)$。仅 $g\mid n$ 的纤维有整数解。取一组 Bézout 系数 $aA+bB=g$，令 $x=(n/g)A, y=(n/g)B, h=b/g, k=a/g$。在盒 $[l,r]\times[u,v]$ 内，参数 $i$ 同时满足

$$
\max\{\lceil(l-x)/h\rceil,\lceil(y-v)/k\rceil\}\le i\le
\min\{\lfloor(r-x)/h\rfloor,\lfloor(y-u)/k\rfloor\}.
$$

FW-9001 在这个整数区间精确求和，允许空区间和每个点不同的权。FW-9002 在 $r,s>U$、$ar+bs=n$ 的真实纤维保留两个截断 Möbius 除数和及两个 Mangoldt 权。两点行列式的绝对值为 $(n/g)|i-j|$。取行列式上界 $H$，每个点至多有 $2\lfloor Hg/n\rfloor$ 个不同邻点。因此近对角贡献以逐纤维真实平方权之和为界。举例，$a=6,b=10,n=100$ 时每个非零行列式至少为 50，所有 $H<50$ 的近对角非对角和都为零。远壳、纤维间的总损失以及宽弧扣除仍需各自的算术估计。[既有第三带与纤维分解](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/2495)

## 给同一偶数的整行系数一个有限模型

固定 $n$ 的素数权、截断和宽弧遮罩，取 $W=[n,2n]\cap2\mathbb Z$。对每个 $m\in W$ 用同一组 $K=(n+1)^6$ 个等宽中点采样，记得到的实深弧系数为 $a_m$。FW-9003 把可能跨界的闭格数控制在 $4\sum_{q\le Q_1}(q+1)$。FW-9004 用这一计数和光滑格上的导数界控制整行的绝对平方误差，并核验均匀概率权的平方预算。

具体地，在光滑格上，被积函数的振幅至多 $O(n^2\log^2(2n))$，导数至多 $O(n^3\log^2(2n))$。中点误差对每个 $m\le2n$ 一致。跨界格合计长度至多 $O(n^{2/3}/K)$。平方后对至多 $n+1$ 项求和，足以争取误差半径 $1/n$。模型的均值与 $a_n$ 之间仍须在每个充分大的偶数取得单侧比较。将模型计算精度提高，仍需算术输入来确定该差的符号。这个逐点估计沿用原反尖峰挑战。共享误差球、最优权与移动二阶矩分别见已有工作。[共享误差](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/2634) · [最优权](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/2507) · [移动二阶矩](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/2840)

## 第一章其他交接项

- [GSP Round 8](#gsp-round-8) 提供 Type-II 系数与 CRT 支撑的文献交接，可供复核 2A/2B 的参数、互素条件、零频配平及全区间误差预算。
- 中心窗一阶、二阶矩、上界筛与正密度结果复用 TH-0023–0029。由这些平均结果恢复给定偶数的正性仍需逐点传递。
- Θ 路线的下一项算术输入是同一真实素数权的正负局部测试、归一化及其误差。原谱假设 R 已退出。第三带远壳的指数也须由真实系数确定。[第二批路线](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/2495)

## GSP Round 8

[Round 1–7 双语索引 / Bilingual index](gsp-rounds-1-7.md) · [完整研究快照 / Full research snapshot](../../../../checkpoint/gsp-parity-workbench/README.md)

**来源 / Source.** [Goldbach Parity Workbench v2.4.0](https://github.com/zrz233/goldbach-parity-reduction/tree/d3e833cab1463a7d6720042d38fb2b0b5cc116be)，Goldbach Spectral Program (GSP) Contributors。[Heath–Brown 恒等式，§1](https://github.com/zrz233/goldbach-parity-reduction/blob/d3e833cab1463a7d6720042d38fb2b0b5cc116be/docs/rounds/R8_Heath_Brown_TypeII_Coefficient_Recovery.md#L23-L86) · [Type-II 系数与 CRT 支撑，§§7–8](https://github.com/zrz233/goldbach-parity-reduction/blob/d3e833cab1463a7d6720042d38fb2b0b5cc116be/docs/rounds/R8_Heath_Brown_TypeII_Coefficient_Recovery.md#L180-L262) · [开放义务，§10](https://github.com/zrz233/goldbach-parity-reduction/blob/d3e833cab1463a7d6720042d38fb2b0b5cc116be/docs/rounds/R8_Heath_Brown_TypeII_Coefficient_Recovery.md#L361-L374)

**与本站任务的交点。** FW-8001 展开带乘积截断的 Vaughan 第三带权，FW-8005 将同一第三带的深弧系数写成全圆项减宽弧项。GSP 在另一套截断下用 $J=4$ 的 Möbius–Heath–Brown 展开构造 Type-II 系数，借助
$$
\mu^2(ab)=\mu^2(a)\mu^2(b)\mathbf 1_{(a,b)=1}
$$
保留平方自由、互素及与目标偶数互素的支撑。其命题 8.1 在这些条件下给出 CRT 所需的逆元。两套系数的对应关系需要逐项核对。

**建议的首个核对。** 选定同一个偶数和一组候选对应的因子盒，固定本站中央窗、截断端点和宽弧遮罩。先写清两边的变量对应，再在相同索引下汇总每个因式分解的贡献，逐项核对符号、Mangoldt 权、重数和互素条件。分别记录全圆项与宽弧项，以便定位首个差异。一个有限实例只验证该实例。零频配平和全区间误差预算仍需在同一组参数下核对。

**证据范围。** Theorem 2A-SHARP 带 Dirichlet GRH 前提并仍待审。Theorem 2B 仍待审，非零频三重 Poisson–Weil 估计（§10 的 R8-2B-CRT-NONZERO）和回接 Round 7 受限支撑的桥梁（R8-R7-RESTRICTED-BRIDGE）仍开放。强哥德巴赫猜想仍开放。[形式化交接](https://github.com/zrz233/goldbach-parity-reduction/blob/d3e833cab1463a7d6720042d38fb2b0b5cc116be/FORMALIZATION_HANDOFF.md#L22-L36)

**English.** FW-8001 unfolds a product-truncated Vaughan band, and FW-8005 subtracts wide arcs from the full-circle coefficient. GSP Round 8 constructs Type-II coefficients from the truncated $J=4$ Möbius–Heath–Brown identity and uses the outer squarefree mask to obtain CRT inverse legality on the conditioned support (Proposition 8.1). For a first check, fix one even target and one candidate pair of boxes, align the variables, then compare coefficients after summing factorizations at each common index. Compare cutoff endpoints, signs, Mangoldt weights, multiplicities and coprimality masks, keeping the full-circle and wide-arc terms separate. A passing finite comparison covers that fixture. Zero-mode matching and a whole-range error budget still need a common parameter set. Theorem 2A-SHARP is conditional on Dirichlet GRH and audit-pending. Theorem 2B is audit-pending, with nonzero-frequency cancellation and the Round 7 restricted-support bridge open. Binary Goldbach remains open.

## English

FW-9001 transports a weighted box to the Bézout interval, including empty fibers. FW-9002 retains the actual squared arithmetic weights and the determinant cutoff on band three. The far shells still require cancellation at the same target. FW-9003 counts cells crossing the fixed wide-arc mask. FW-9004 uses the midpoint rule on a common grid for the entire even row and checks the square budget of the uniform weights. Comparing that finite model's mean with its value at the target remains the open arithmetic step. The [Round 8 handoff](#gsp-round-8) identifies the coefficient and support checks, with full parameter ranges and summed errors still to be aligned. The density and theta inputs retain the scopes of their original statements.
