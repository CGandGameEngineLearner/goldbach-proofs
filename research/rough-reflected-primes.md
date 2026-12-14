# 筛过小素因子后，哪些补数是真素数？

固定一个偶数 $N$。陈氏定理对充分大的 $N$ 给出 $p+P_2=N$，其中 $P_2$ 至多有两个素因子，按重数计。若直接在这组表示上要求至少一个补数的素因子个数为奇数，得到的就是一个真素数对。为了把这一步分成两个可以各自研究的问题，下面保留一个更宽的候选集。[陈氏双重筛的定量结果，吴杰](https://arxiv.org/abs/0709.3764)

在中央窗口 $N<3p<2N$ 取素数 $p$，令 $m=N-p>1$。所有素因子 $r\mid m$ 都满足 $r^5>N$ 时保留 $p$。将这些 $p$ 组成的集合记为 $C_N$。记 $M=|C_N|$，$T_3$ 为其中恰有三个素因子的补数个数，$P$ 为其中素数补数的个数。令 $L=\sum_{p\in C_N}(-1)^{\Omega(N-p)}$，其中 $\Omega$ 按重数计数，四个量的每一项都用权 1。

### 两个估计怎样接上

保留下来的 $m$ 满足 $1\le\Omega(m)\le4$，因为五个允许的素因子相乘已经超过 $N$。所以有精确恒等式

$$2P=M-L-2T_3.$$

下列三个估计都针对**每一个**充分大的偶数，常数与 $N$ 无关。

| 目录任务 | 数学目标 | 着手之处 |
|---|---|---|
| `rough-fifth-mass` | $M\ge cN/(\log N)^2$，某个 $c>0$ | 把 $N-p$ 按小素因子筛去。使用维数一线性筛时应核对中央窗口、整除 $N$ 的素数、模数平均余项。 |
| `rough-fifth-triples` | $10T_3\le3M$ | 把 $m$ 写成排序后的素数乘积 $a b d$，按 $a,b$ 的大小分段估计 $N-abd$ 为素数的次数。排序使每个 $m$ 恰计一次。 |
| `rough-fifth-liouville` | $L\le (2/5-\eta)M$，某个 $0<\eta<2/5$ | 在同一窗口控制反射的刘维尔函数和。只需上界，可先研究平方自由补数上的莫比乌斯函数和。 |
| `rough-fifth-bridge` | 用上述有限恒等式提取真素数对 | 对四种可能的 $\Omega$ 值分别计数。 |

三个估计同时成立时，$2P\ge M-(2/5-\eta)M-3M/5=\eta M$。当 $N\ge9$ 时，两端都大于 $N/3$，每个有序素数对的对数权至少为 $(\log N)^2/4$。因此站内的完整卷积 $R(N)$ 至少为 $c\eta N/8$，这接到目录中的 `dyadic-correlation-floor`。从充分大偶数推广到全部偶数，还要覆盖阈值以下的区间。

### 可以先做的两项工作

**去除重复素因子。** 这对应第五条目录任务 **rough-fifth-square-error**。设 $z\ge1$ 为整数且 $z^5\le N$。记 $D$ 为 $C_N$ 中补数含素数平方因子的项数。每个这样的补数是某个 $r^2$ 的倍数，$r>z$。由于 $p\mapsto N-p$ 是单射，

$$D\le\sum_{z<r\le\sqrt N}\left\lfloor\frac N{r^2}\right\rfloor
 \le N\sum_{r>z}\left(\frac1{r-1}-\frac1r\right)=N/z.$$

这里求和可以取所有整数 $r$。令 $z=\lfloor N^{1/5}\rfloor$，得 $D=O(N^{4/5})$。这同时控制三因子计数中的重复因子，并给出 $\left|L-\sum_{p\in C_N}\mu(N-p)\right|\le D$。一旦有了上述质量下界，代换的误差就是 $o(M)$。莫比乌斯扭曲的研究因此有一个具体入口。Huang–Li 在普通分布估计和莫比乌斯扭曲的分布估计上给出了一个条件性哥德巴赫定理。把他们的输入用于此处仍需处理本路线的截断与固定平移。[Huang–Li](https://arxiv.org/abs/2005.03811)

**校准三因子预算。** 在素因子分解的连续密度模型中，令 $u,v,1-u-v$ 为按升序排列的三个素因子的对数除以 $\log N$。将局部密度和中央窗口的长度提出后，三因子项的体积为

$$\int_{1/5}^{1/3}\int_u^{(1-u)/2}\frac{dv\,du}{u v(1-u-v)}
=\int_1^3\frac{\log t}{1+t}\,dt \simeq 0.40609.$$

第二式用 $t=1/u-2$。维数一线性筛在水平趋近 $1/2$ 时的下筛系数，用同一归一化为 $4\log(3/2)\simeq1.62186$。四分之一的下筛预算约为 $0.40547$，略小于三因子的模型体积。选取 $3/10$ 将预算增加到约 $0.48656$。这给出了选择候选常数的依据。要完成 `rough-fifth-triples`，必须在每个 $N$ 上给出与 $M$ 相容的真实上界。比例也可经评审调整，一般地 $T_3\le bM$ 要配合 $L\le(1-2b-\eta)M$。

**有限核对。** $N=116$ 时 $(M,T_3,L)=(9,3,-1)$，三因子预算失效。$N=242$ 时取值为 $(15,2,7)$，有符号预算失效。两项命题都明确保留了“充分大”的限定。遍历 $1{,}000\le N\le20{,}000$ 的全部 9,501 个偶数，得到 $T_3/M$ 的最大值 $16/69$，出现在 $N=3{,}104$，而 $L/M$ 的最大值 $6/17$ 出现在另一个偶数 $N=1{,}412$。这些计算不能给出适用于任意大偶数的阈值。[整数计数脚本](experiments/rough_fifth_counts.py)

在上述归一化下，下筛系数来自 $5e^{-\gamma} f(5/2)$。可以从文献中 $2\le s\le4$ 的公式直接代入。两条有限命题另附可独立编译的证明。[线性筛函数，式 (2.5)](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/weighted-sieves-with-switching/986429394BA969687D48224E177E2F1C) · [奇偶计数证明](reference-proofs/L_goldbach_rough_fifth_bridge.lean) · [平方因子误差证明](reference-proofs/L_goldbach_rough_fifth_square_error.lean)

### English summary

For each fixed even $N$, take central primes $p$ with $N<3p<2N$ such that every prime factor of $N-p>1$ exceeds $N^{1/5}$. Give each candidate weight one. On this support the only odd values of $\Omega(N-p)$ are one and three. The Liouville sum $L$ detects their combined mass. Counting the triple products separately recovers the prime count by $2P=M-L-2T_3$. Either estimate can be investigated before the other is available.

The proposed targets bound triple products by three tenths of the common candidate count and the signed sum by $(2/5-\eta)M$. Together with a lower sieve bound for $M$, they imply the existing dyadic correlation floor. The square-divisor bound above reduces both investigations to distinct factors at a cost of $O(N^{4/5})$. The integral calibrates the trial constants in a model. The analytic estimates for the actual shifted primes remain to be established.

### 指定余数的两阶整除计数 / Two orders of divisor counts at the target residue

**申请作为现有路线的有限扩展。** 下列 R、T、S 均是待形式化的引理。本文给出纸笔论证。三题不依赖未证的解析估计，不构成父题的充分归约。[v1 变更集](change-sets/goldbach-rough-fifth-divisor-columns-v1.json) 把父题仅作为探索关联。

**Proposed finite extension.** R, T and S are requests for formal proofs. The arguments below are on paper. No unproved analytic estimate is a prerequisite. The [v1 change set](change-sets/goldbach-rough-fifth-divisor-columns-v1.json) uses exploration links only.

取任意自然数 $N,z$，其中 $2\le z,\ z^5\le N$。Y 是互补数 m 的任意有限集合，每个 m 满足

~~~math
\begin{gathered}
m>1,\quad N<3m<2N,\\[3pt]
N-m\text{ 为素数},\quad \operatorname{minFac}(m)^5>N.
\end{gathered}
~~~

这与上文候选集合的子集经 $m=N-p$ 一一对应。无需假定 N 偶。记 $U=\lfloor 2N/(3z)\rfloor$， $`H_d=\#\{m\in Y:d\mid m\}`$， $P$ 为 Y 中素数个数， $D_i$ 为非平方自由且恰有 i 个不同素因子的元素个数， $D$ 为全部非平方自由元素数。定义

~~~math
\begin{gathered}
A(u)=\sum_{p\le u}H_p,\qquad B(u)=\sum_{p<q,\ pq\le u}H_{pq},\\[3pt]
S(u)=6|Y|-3A(u)+B(u).
\end{gathered}
~~~

p、q 都是素数。每个模数只取一个目标余数 $N\bmod d$，不提供完整余数分布。

For natural N and z as above, take any finite subset Y of the reflected complements. Each m lies strictly between $N/3$ and $2N/3$, exceeds one, has $N-m$ prime and has least prime factor greater than $N^{1/5}$. Evenness is not required. U is the integer cutoff, $H_d$ counts multiples of d, P counts primes, D counts nonsquarefree elements and $D_i$ restricts D to exactly i distinct prime divisors. The sums run over primes and unordered pairs of distinct primes. For each d they use only the residue $N\bmod d$ on the prime side.

**R · L-goldbach-rough-fifth-divisor-recovery**

$$S(U)=6P+3D_1+D_2.$$

每个真因子不超过 U，m 本身大于 U。按重数至多四个素因子。平方自由时，若不同素因子数为 $j=1,2,3,4$，则 $(A,B)$ 逐行贡献分别为 $(0,0),(2,0),(3,3),(4,6)$。非平方自由时 $j=1,2,3$，全部素因子对都是真因子，贡献为 $(j,\binom j2)$。合并得到等式。二因子平方自由行若把 m 本身算入 B 会得到错误答案。

Every proper divisor is visible since the complementary factor exceeds z, while $m\gt U$. At most four prime factors occur with multiplicity. Squarefree rows with one through four factors contribute the four pairs displayed above. On nonsquarefree rows every pair is proper, giving $(j,\binom j2)$ with $1\le j\le3$. Summing gives the identity. The normalized coefficients $1,-1/2,1/6,0$ follow from the [classical Bernoulli recurrence](https://dlmf.nist.gov/24.5.E1) at zero. No priority claim is made.

**T · L-goldbach-rough-fifth-divisor-tail**

设 $Q\le U,\ 2N\le3Qz^2$，令 $J=\sum_{p\le U,\ 3Qp\lt 2N}H_p$。则

$$A(U)-A(Q)+B(U)-B(Q)\le J.$$

固定 m，所有丢失的模数 d 均满足 $Q\lt d\le U$。商 $p=m/d$ 严格介于 1 和 $z^2$，而所有素因子都大于 z，所以 p 为素数。又 $p\le U,\ 3Qp\lt 2N$。在同一行内 d 唯一对应 p，且两层模数不交，因此两层合计只需付一次 J。

For the given natural Q, map each omitted modulus d of a row m to $m/d$. This quotient lies strictly between 1 and $z^2$, so it must be prime. It is a proper divisor and satisfies $3Qp\lt 2N$. The map is injective within a row across both layers. J therefore pays for both losses together.

**S · L-goldbach-rough-fifth-prime-column-stability**

若 Y、W 是同样大小的平方自由允许集，对所有素数 $p\le U$ 有 $H_p(Y)=H_p(W)$，且 $\delta=P(Y)-P(W)\gt 0$，则

~~~math
N^\delta<3^\delta\,2^{|Y|-P(Y)}.
~~~

两侧合数的乘积相同，因为各素数的指数恰为可见列计数。令 $a=|Y|-P(Y)$，W 有 $a+\delta$ 个合数。故 $(N/3)^{a+\delta}\lt \prod_{m\in W,\ m\ {\rm composite}}m\le (2N/3)^a$。上界用非严格号兼容空积。

For two equal-size admissible squarefree sets with identical prime columns through U and more primes in Y, the products of their composites coincide by unique factorization. The strict central window bounds this product as above. The upper bound allows the empty product. Cancel the common power to obtain S.

**检验例 / Finite check.** $N=4050,\ z=5,\ U=540$. The two rows below list complements m, not the primes $N-m$.

~~~text
Y = 1361 2641 2627 2623 2603 2599 2561 2507 2501 2491 2431 2413 2387 2291 2183 2117 2021 1909
W = 1961 1921 1769 1763 1651 1633 1591 1577 1529 1507 1501 1457 1417 1403 1387 1379 1363 1357
~~~

两行各 18 个，逐项试除即可检验平方自由、粗糙性与反射素性。合数乘积相同。素数列逐列相同， $A=36$，但 $B(Y)=6,\ B(W)=0$，素数数目为 1 与 0。这里的 $1361+2689=4050$ 是实际表示。例子只否定任意允许子集上的一阶精确恢复。

Both sets have 18 elements. Trial division verifies all conditions and equality of the composite products. All prime columns agree and sum to 36. Pair-column totals are 6 and 0, with prime counts 1 and 0 respectively. This witnesses failure of exact recovery from first-order data on arbitrary subsets. It says nothing against Goldbach at this N.

**条件推论 / Conditional consequence.** R and T give

$$S(Q)-3D-3J\le 6P\le S(Q)+J.$$

这是有限误差区间。对完整集合可另用已有的 [平方误差题](problems/goldbach/routes/rough-fifth-parity/tasks/L-goldbach-rough-fifth-square-error.json) 控制 D。若试图靠下端严格为正来证明充分大偶数有表示，则还须逐点估计同一带符号和。完整模数下扣除精确修正后的正性恰等价于中央表示存在性。本提案不把这种要求登记为常规任务。

This is a finite error interval. The existing [square-error task](problems/goldbach/routes/rough-fifth-parity/tasks/L-goldbach-rough-fifth-square-error.json) can bound D on the full support. A positive lower endpoint for every sufficiently large even target would still require a pointwise signed estimate. With the full cutoff and exact corrections, positivity is precisely central representation. No such estimate is proposed as a routine task.

在 T 的范围内， $Q\ge 2z^3/3\ge z^2$，所以 J 使用的列均在 Q 内。上例取 $Q=270=U/2$，两边 $A(Q)=36,\ J=1,\ D=0$，而 $B(Q)$ 分别是 5 和 0。于是 $6P$ 分别落在 $[2,6]$ 和 $[-3,1]$，仅凭整性即可恢复 1 和 0。这里已知两组均平方自由。

In T, $Q\ge 2z^3/3\ge z^2$, so J only uses columns through Q. For the squarefree sets above, take $Q=270=U/2$. Both have $A(Q)=36$ and $J=1$, while the pair counts are 5 and 0. The intervals for $6P$ are $[2,6]$ and $[-3,1]$. Each contains a unique multiple of six, recovering the two counts even at half the cutoff.
