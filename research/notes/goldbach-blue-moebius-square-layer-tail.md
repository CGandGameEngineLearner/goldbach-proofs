# 反射 Möbius 平方层尾部

对充分大的偶数 $N$，记 $P=\{p<N\}$ 为素数集合，$\pi=|P|$，$L=\log\log(N+16)$，$D=\lfloor L^2\rfloor$。对前缀上界 $u\le N$ 与 $d\ge1$，令

$$S_d(N,u)=\sum_{p\in P,\ p\le u,\ d^2\mid N-p}\mu\Big(\frac{N-p}{d^2}\Big).$$

新任务 `L-goldbach-blue-moebius-square-layer-tail` 要求存在常数 $C$，使对所有充分大的偶数 $N$ 和所有 $u\le N$，

$$\sum_{D<d\le\sqrt N}|S_d(N,u)|\le C\,\pi/L^2 .$$

## 用途与拼接

由 $\lambda(m)=\sum_{d^2\mid m}\mu(m/d^2)$，对每个前缀有

$$\sum_{p\in P,\ p\le u}\lambda(N-p)=\sum_{1\le d\le\sqrt N}S_d(N,u).$$

$d>\sqrt N$ 的层为空，因为 $1\le N-p<d^2$。各层的去向如下：

- $d=1$ 是反射 Möbius 前缀本身；
- 奇数 $3\le d\le D$ 由已验收的 `L-goldbach-blue-moebius-square-layer-sum` 合计控制，为 $O(\pi/L^2)$；
- 偶数 $d$ 只可能来自 $p=2$，每层至多 1 项，$d\le D$ 的部分合计至多 $D$；
- $d>D$（奇偶不限）由本题给出 $O(\pi/L^2)$。

两题的 $P$、$L$、$D$、前缀量词与被加项逐字相同，指标集 $\{3\le d\le D,\ d\text{ 奇}\}$ 与 $(D,\sqrt N]$ 不交，所以可以直接相加。合起来，任何 $d=1$ 的反射 Möbius 前缀估计都能以 $O(\pi/L^2)$ 的代价搬到 Liouville 前缀。拆分 6-4 登记奇层合计题时，把这段尾部只在纸面上交给 Brun–Titchmarsh；本题把它写成可核验的冻结命题。[奇平方层合计](../../lean/Conjectures/Goldbach/BlueMoebiusSquareLayerSum.lean) · [拆分 6-4 变更集](../change-sets/goldbach-split-6-4-blue-moebius-square-layer-sum.json)

对红队 2（`L-goldbach-liouville-red2-missed-target`）而言，反例 $N$ 须同时通过 $q=d=t=1$ 的 Liouville 测试与各层 Möbius 测试。上式说明这两族测试在 $q=d=t=1$ 处只差 $O(\pi/L^2)=o(E_N)$，其中 $E_N=\pi/\log\log(N+16)$ 是该题的阈值。因此任何联合证书都不必再处理平方层尾部。本题**不**给出漏点处的奇偶下界，讨论 #7985 列出的硬块（固定 $N$ 的反射双线性估计，或正核证书的对偶下界）原样保留。[讨论 #7985](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7985)

## 纸面证明

设 $N\ge16$（证明不用偶性）。记 $s=\lfloor\sqrt N\rfloor$，$t=\lfloor\sqrt s\rfloor$，于是 $t\le N^{1/4}<t+1$。令 $A_d=\#\{p\in P:\ d^2\mid N-p\}$。

1. **平凡化。** $|\mu|\le1$，去掉 $p\le u$ 只会增加项数，所以 $|S_d(N,u)|\le A_d$。
2. **$\gcd(N,d)>1$。** 取公共素因子 $\ell$。由 $\ell\mid N$ 与 $\ell\mid N-p$ 得 $\ell\mid p$，故 $p=\ell$，$A_d\le1$。
3. **$D<d\le t$，$\gcd(N,d)=1$。** $p\le s$ 的素数至多 $s+1$ 个。$p>s$ 时 $p^2>N$，所以 $\log p>\tfrac12\log N$，从而
   $$\#\{s<p<N:\ p\equiv N\ (d^2)\}\le\frac{2}{\log N}\,\psi(N;d^2,N).$$
   `GrhProgressionError` 给出常数 $C_0$，使 $(a,q)=1$ 时 $|\psi(X;q,a)-X/\varphi(q)|\le C_0\sqrt X\log^2(2qX)$。取 $q=d^2\le N$，有 $\log(2d^2N)\le3\log N$；又 $\varphi(d^2)=d\varphi(d)$。合并第 2 步，对所有 $D<d\le t$ 都有
   $$A_d\le s+2+\frac{2N}{d\varphi(d)\log N}+18C_0\sqrt N\log N .$$
4. **倒数欧拉函数尾和。** 对 $y\ge1$，
   $$\sum_{y<d\le Y}\frac{1}{d\varphi(d)}\le\frac8y .$$
   由 $\sum_{k\mid d}\varphi(k)=d$ 与超乘性 $\varphi(k)\varphi(d/k)\le\varphi(d)$ 得 $d/\varphi(d)\le\sum_{j\mid d}1/\varphi(j)$，于是 $1/(d\varphi(d))\le d^{-2}\sum_{j\mid d}1/\varphi(j)$。交换求和，记 $d=jm$，再用 $\sum_{m>T}m^{-2}\le2/(T+1)$：
   $$\sum_{y<d\le Y}\frac1{d\varphi(d)}\le\sum_{j\le Y}\frac{1}{\varphi(j)j^2}\cdot\frac{2}{\lfloor y/j\rfloor+1}.$$
   取 $y=0$ 并用 $\varphi(j)\ge1$，得 $\sum_{d\le Y}1/(d\varphi(d))\le2\sum_j j^{-2}\le4$。一般情形用 $2/(\lfloor y/j\rfloor+1)\le2j/y$，右边至多 $(2/y)\cdot4$。这里不需要 $d/\varphi(d)$ 的均值公式。
5. **$t<d\le s$。** $A_d\le\#\{1\le m\le N:\ d^2\mid m\}=\lfloor N/d^2\rfloor$，合计 $\le N\sum_{d>t}d^{-2}\le2N/(t+1)\le2N^{3/4}$。
6. **合并。** 由第 3–5 步，
   $$\sum_{D<d\le s}A_d\le t\big(s+2+18C_0\sqrt N\log N\big)+\frac{2N}{\log N}\cdot\frac8D+\frac{2N}{t+1}.$$
7. **收尾。** Chebyshev 下界给出 $\pi\ge N\log2/(2\log N)$（$N\ge16$，用于 $N-1$）。又 $L\ge1$（因为 $\log 16>e$），所以 $D\ge1$ 且 $L^2\le2D$；再由 $\log2>0.6931$，中间项至多 $93\pi/L^2$。其余两项至多 $(5+18C_0)N^{3/4}\log N$。由 $L\le2\log N$，当 $12(5+18C_0)(\log N)^4\le N^{1/4}$ 时它们至多 $\pi/L^2$，这对充分大的 $N$ 成立。于是可取 $C=94$。∎

速率 $\pi/L^2$ 与奇层合计题一致。尾部从 $D\approx L^2$ 开始，所以这已是平凡化方法的最好量级；若从 $d>\log N$ 起算，同样的论证给出 $O(N/\log^2N)$。

**文献。** 这是标准结论。Montgomery–Vaughan 的 Brun–Titchmarsh 不等式 $\pi(x;q,a)\le2x/(\varphi(q)\log(x/q))$ 在 $q=d^2\le\sqrt N$ 时给出 $A_d\le4N/(d\varphi(d)\log N)$，无需 GRH 即得同一尾部界。本题不声称改进任何公开定理。仓库目前没有已核验的 Brun–Titchmarsh 模块，所以走 GRH 进程误差；平台的 GRH 前提已由 `grh_show_term` 无条件给出。[Montgomery–Vaughan, *The large sieve*, Mathematika 20 (1973)](https://doi.org/10.1112/S0025579300004708)

## 依赖与导入

- `depends_on`：`L-goldbach-grh-progression-error`（模块 `Conjectures.Goldbach.GrhProgressionError`，只依赖 Mathlib，社区模块计数为 1）。它的假设是：对一切 $Q$、$\chi$、$s$，若 $0<\Re s<1$ 且 $L(s,\chi)=0$，则 $\Re s=1/2$。GRH 包 `Main` 中的 `LFunction_eq_zero_re : DirichletLZerosOnLine` 与这个假设逐字相同，可直接卸去。[GRH 进程误差](../../lean/Conjectures/Goldbach/GrhProgressionError.lean)
- 用到的 Mathlib 结论：`Nat.sum_totient`、`Nat.totient_super_multiplicative`、`Nat.totient_gcd_mul_totient_mul`（得 $\varphi(d^2)=d\varphi(d)$）、`sum_Ioo_inv_sq_le`、`Nat.Ioc_filter_dvd_card_eq_div`、`Chebyshev.pi_ge_of_four_le`、`isLittleO_log_rpow_rpow_atTop`。
- 第 4 步的倒数欧拉函数尾和与第 1、2、5 步的平凡计数，已作为通用工具提交到社区工具库 PR #256（`TotientReciprocalTailKit`）。该库不在主仓受信快照中，复用须按其说明内联。[工具库 PR #256](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/256)

**English.** The new lemma bounds, for every large even N and every prefix u≤N, the sum over all d in (floor(L²), √N] of the absolute reflected Möbius layer sums by O(π(<N)/L²), with L=log log(N+16). Together with the accepted odd-layer sum for 3≤d≤floor(L²) and the trivial even layers (p=2 only), it closes the decomposition λ(m)=Σ_{d²|m} μ(m/d²): any bound for the reflected Möbius prefix at d=1 transfers to the Liouville prefix at a cost O(π(<N)/L²). The proof bounds each layer by the number of primes p<N with p≡N (mod d²), uses the GRH progression error for d≤N^(1/4), the elementary tail Σ_{d>y} 1/(dφ(d))≤8/y, the count N/d² for larger d, and Chebyshev's lower bound for π. The result is standard (Brun–Titchmarsh gives it unconditionally) and improves no published theorem; its purpose is to make the tail of the square-layer decomposition checkable. For Red 2 it shows that at q=d=t=1 the Liouville and Möbius tests differ by o(E_N); it gives no parity lower bound at a miss.

*核验范围（2026-12-05）。* 本页公布的是待证类型和纸面证明。完整的 Lean 证明已在本地编译通过（不随本 PR 提交）：`lake build Conjectures.Goldbach.BlueMoebiusSquareLayerTail` 中该模块用时 15 s；`#print axioms Conjectures.Goldbach.BlueMoebiusSquareLayerTail` 输出 `[propext, Classical.choice, Quot.sound]`。冻结声明已按目录 CI 的方式在只导入 Mathlib 的环境中 elaborate 通过。
