# 第三带 Type II 格的大公因子尾部

沿用主站六格矩阵桥的冻结定义。对充分大的偶数 $n$，取 $U=\lfloor n^{1/16}\rfloor$，第三带 $B_2<a\le B_3$（$B_2=\lfloor n^{1/3}\rfloor$，$B_3=\lfloor n^{2/3}\rfloor$），$c(a)=\sum_{d\mid a,\ d>U}\mu(d)$。宽弧 $W$ 是以 $a/q$ 为中心、半径 $H/(qn)$ 的弧之并，其中 $1\le q\le Q_1=\lfloor n^{1/3}\rfloor$，$a\le q$，$(a,q)=1$，$H=256Q_1\lfloor\log_2(n+2)\rfloor^2$。记 $e(x)=e^{2\pi ix}$。[矩阵桥](../../lean/Conjectures/Goldbach/FrontierType2MatrixBridge.lean)

把 $(3,3)$ 格的平方展开成除数对之和，只保留 $\gcd(a,b)>G$ 的对：

$$K_{33}(n,G)=\Re\int_0^1\mathbf 1_{W^c}(t)\sum_{m,\ell\le n}\ \sum_{\substack{a\mid m,\ b\mid\ell\\ (a,b)>G}}c(a)\Lambda(m/a)\,c(b)\Lambda(\ell/b)\,e\big((m+\ell-n)t\big)\,dt ,$$

其中 $a$ 跑遍 $B_2<a\le B_3$、$m/a>U$，$b$ 同理。新任务 `L-goldbach-type2-large-gcd-tail` 要求：对任意 $e>0$，充分大的偶数 $n$ 满足 $|K_{33}(n,\lfloor n^{3/8}\rfloor)|\le e\,n$。纸面量级为 $O_\varepsilon(n^{23/24+\varepsilon})$。

$G=0$ 时 $\gcd$ 条件自动成立，被积函数逐点等于 $S(t)^2e(-nt)$，即仓库的 $(3,3)$ 格 `Jdeep n (τ₃ n) (τ₃ n)`。这一点已在本地 Lean 草稿中核对：两者的被积函数在每个 $t$ 处相等，公理只有标准三条。

## 用途

六格亏损尾题的提示建议：先在每个除数对上用全圆减宽弧，再去掉 $\gcd(a,b)>n^{3/8}$ 的部分。本题把这一步冻结成命题。$B_1,B_2\le n^{1/3}$，所以含第一、二带的格里 $\gcd\le n^{1/3}$；含第四带的格已由已核验模块处理。因此大公因子只出现在 $(3,3)$ 格。拆分 #7 的笔记由此推出：真实漏点至少有一格在 $\gcd(a,b)\le n^{3/8}$ 的部分仍 $\le-n/1800$，只要这里的尾部压到 $n/43200$；按同一预算可放宽到 $n/4800$。临界段 $n^{1/4}<g\le n^{1/3}$ 上宽弧在 $g\mid n+h$ 的**带符号**和仍是开放的，本题不触及。本题不改进任何公开定理，它把拆分 #7 笔记中的第一步变成可核验的输入。[拆分 #7 笔记](goldbach-split-7-fixed-loss.md) · [六格亏损尾题](https://www.goldbach.tech/api/task?lemma=L-goldbach-type2-six-cell-loss-tail)

## 纸面证明

1. **按频率归组。** 记 $h=m+\ell-n$。$m=0$ 或 $\ell=0$ 时除数集为空，所以只有 $1\le n+h\le2n$、$|h|\le n$ 的项。$h$ 是整数，故
   $$\int_0^1\mathbf 1_{W^c}(t)e(ht)\,dt=\mathbf 1_{h=0}-\widehat W(h),\qquad \widehat W(h)=\int_0^1\mathbf 1_W(t)e(ht)\,dt .$$
2. **宽弧的 Fourier 系数。** $Q_1\le H$。在 `ArcDisjoint` 中取 $Q=H$：当 $2H^2<n$ 时，不同既约中心的弧互不相交。分母 1 的两段 $[0,\delta_1]$ 与 $[1-\delta_1,1]$ 按周期合成一条（$\delta_q=H/(qn)$）。对 $h\ne0$，
   $$\widehat W(h)=\sum_{q\le Q_1}c_q(h)\,\frac{\sin(2\pi h\delta_q)}{\pi h},$$
   其中 $c_q$ 是 Ramanujan 和。另有 $0\le\widehat W(0)\le1$。
3. **非互素的 von Sterneck 界。** $|c_q(h)|\le(q,h)$。由 Hölder 闭式 $c_q(h)=\varphi(q)\mu(m)/\varphi(m)$（$m=q/(q,h)$）与 $\varphi(gm)\le g\varphi(m)$ 得到。仓库的 `RamanujanCoprimeMoebius` 只覆盖互素情形；对 Kluyver 公式直接用三角不等式只能得到 $\sigma((q,h))$。再由 $(q,h)=\sum_{g\mid(q,h)}\varphi(g)$ 交换求和，$\sum_{q\le Q}(q,h)\le Q\tau(h)$。于是 $|\widehat W(h)|\le Q_1\tau(|h|)/(\pi|h|)$，并且
   $$\sum_{1\le|h|\le n}|\widehat W(h)|\le\frac{2Q_1}{\pi}\sum_{h\le n}\frac{\tau(h)}h\le\frac2\pi Q_1(1+\log n)^2 .$$
4. **每个频率的绝对质量。** 固定 $h$，令 $M(h)$ 为满足 $m+\ell=n+h$、$(a,b)>G$ 的项的绝对值之和。$g=(a,b)$ 同时整除 $m$ 与 $\ell$，故 $g\mid n+h$。给定 $g$，满足 $g\mid m$ 的 $m\le n$ 至多 $n/g<n/G$ 个，$\ell$ 随之确定。由 $|c(a)|\le\tau(a)\le\tau(m)$ 与 $\Lambda\le\log n$，每对 $(m,\ell)$ 的除数选择与权合计至多 $\tau(m)^2\tau(\ell)^2\log^2n=O_\varepsilon(n^\varepsilon)$。$g$ 的个数至多 $\tau(n+h)=O_\varepsilon(n^\varepsilon)$。所以 $M(h)=O_\varepsilon(n^{1+\varepsilon}/G)$。
5. **合并。** $K_{33}(n,G)$ 是 $\sum_h(\mathbf 1_{h=0}-\widehat W(h))P_h$ 的实部，$P_h$ 是频率 $h$ 上的带符号项和，$|P_h|\le M(h)$。故
   $$|K_{33}(n,G)|\le\Big(2+\sum_{1\le|h|\le n}|\widehat W(h)|\Big)\max_hM(h)=O_\varepsilon\big((1+Q_1\log^2n)\,n^{1+\varepsilon}/G\big).$$
   取 $G=\lfloor n^{3/8}\rfloor$ 得 $O_\varepsilon(n^{1+1/3-3/8+2\varepsilon})=O_\varepsilon(n^{23/24+2\varepsilon})$，固定 $\varepsilon<1/48$ 即为 $o(n)$。∎

第 1、2 步的数值核对：在玩具参数下，第 2 步的展开式与逐段精确积分之差小于 $5\cdot10^{-16}$；$|c_q(h)|\le(q,h)$ 在 $q\le60$、$h\le400$ 时全部成立。这些只是数值检查。

## 依赖与 Lean 状态

- `depends_on`：`L-goldbach-factor-band-unfold`（除数带展开成 $(a,b)$ 对）、`L-goldbach-type2-center-wide-subtraction`（$(3,3)$ 格等于全圆系数减宽弧积分）、`L-goldbach-arc-disjoint`（第 2 步的不交性）、`L-goldbach-ramanujan-coprime-moebius`（互素情形）。四个模块都只导入 Mathlib，社区模块计数为 4。[因子带展开](../../lean/Conjectures/Goldbach/FactorBandUnfold.lean) · [全圆减宽弧](../../lean/Conjectures/Goldbach/Type2CenterWideSubtraction.lean) · [弧不交](../../lean/Conjectures/Goldbach/ArcDisjoint.lean) · [互素 Ramanujan 和](../../lean/Conjectures/Goldbach/RamanujanCoprimeMoebius.lean)
- Mathlib 没有 $\tau(m)\ll_\varepsilon m^\varepsilon$。社区工具库 `ArithmeticDivisorConstantsKit.divisor_card_le_rpow` 有这个界；非互素 von Sterneck 界与 $\sum_{q\le Q}\|c_q(h)\|\le Q\tau(|h|)$ 已提交到工具库 PR #256（`RamanujanGcdBoundKit`）。工具库不在主仓受信快照中，复用须内联。[工具库 PR #256](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/256)
- 已完成：冻结命题在只导入 Mathlib 的环境中 elaborate 通过；$G=0$ 与 $(3,3)$ 格一致的核对（本地草稿，标准三公理）。**未完成**：完整的 Lean 证明。主要工作量在第 2 步（宽弧指示函数的逐弧积分与周期拼接）和第 4 步（除数界），估计 1500–3000 行。

**English.** The new lemma restricts the expanded (3,3) Type II cell to divisor pairs with gcd(a,b)>G, in the frozen definitions of the six-cell matrix bridge, and asks that the deep-minor-arc real part is o(n) for G=floor(n^(3/8)); the paper bound is Oε(n^(23/24+ε)). At G=0 the integrand equals the bridge's (3,3) cell pointwise. The proof groups terms by h=m+ℓ−n, writes the wide-arc Fourier coefficient as Σ_{q≤Q₁} c_q(h) sin(2πhH/(qn))/(πh) once the arcs are disjoint, bounds Σ_{1≤|h|≤n}|Ŵ(h)| by (2/π)Q₁(1+log n)² through the non-coprime von Sterneck bound |c_q(h)|≤gcd(q,h), and bounds the absolute mass at each frequency by Oε(n^(1+ε)/G) because gcd(a,b) divides n+h. It formalizes the first step of the split #7 note and improves no published theorem; the signed critical range n^(1/4)<g≤n^(1/3) remains open.

*核验范围（2026-12-05）。* 本页公布的是待证类型与纸面证明。冻结声明已按目录 CI 的方式 elaborate 通过；完整 Lean 证明尚未完成。
