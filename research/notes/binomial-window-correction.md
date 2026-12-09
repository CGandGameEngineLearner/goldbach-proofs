# A least uniform correction for Erdős problems 396 and 727

Write $C_s=\binom{2s}{s}$. For $m\ge k\ge1$, put $n=m-k$ and

$$
 A=(m)_k,\qquad Q=2^k\prod_{j=0}^{k-1}(2m-2j-1),\qquad D=(2m)_{2k}=AQ.
$$

Here $(x)_r$ is the falling factorial. The recurrence for the central binomial coefficients gives $AC_m=QC_n$. The weak condition $A\mid C_m$ is the terminal product of problem 396 with parameter $k-1$. The strong condition $(m!)^2\mid(2n)!$ is equivalent both to $D\mid C_m$ and to $A^2\mid C_n$. Thus every strong witness is a weak witness at the shifted index. [Problem 396](https://www.erdosproblems.com/396) · [Problem 727](https://www.erdosproblems.com/727).

Define the least clearing multipliers
$$
 w=\frac A{\gcd(A,C_m)},\qquad
 s=\frac D{\gcd(D,C_m)}=\frac{(m!)^2}{\gcd((m!)^2,(2n)!)} .
$$

**Theorem.** One has $w\mid s$. Among positive integers $T$ such that $s\mid T w$ for every $m\ge k$, the least under divisibility is
$$
 T_k=2^k\,\operatorname{oddpart}\!\left(
    \mathop{\mathrm{lcm}}_{0\le j<k}
     ((2j+1)!!)^2\, (2k-2j-2)!\right).
$$
Here $\operatorname{oddpart}$ removes the power of $2$. The range starts at $k=1$ for the comparison. The original problem 727 starts at $k=2$. In particular $v_p(w)=v_p(s)$ for every prime $p>2k$. At a weak witness one obtains $(m!)^2\mid T_k(2n)!$. Sharpness refers to the ratio $s/w$ over all $m\ge k$.

## Proof

Fix a prime $p$ and write $x=v_p(A)$, $z=v_p(Q)$, $b=v_p(C_m)$, and $y=v_p(C_n)$. Then $x+b=z+y$. With $t_+=\max(t,0)$ we have
$$
 v_p(w)=(x-b)_+,\qquad v_p(s)=(x+z-b)_+=(2x-y)_+ .
$$
Consequently $0\le v_p(s/w)\le\min(z,2x)$ and $v_p(s/w)\le(2x-y)_+$. This also proves $s/w\mid\gcd(A^2,Q)$. For $p=2$ we have $z=k$. To attain $k$, take $m=2^L\ge k$ with $L\ge2$. Then $b=1$ by Kummer's theorem and $x\ge L$, giving $v_2(s/w)=k$.

Suppose that $p$ is odd. Choose a term of maximum $p$-adic valuation among the $2k$ integers $2m-h$, $0\le h<2k$. If the chosen term has even index $h=2i$, every odd-indexed term has valuation bounded by that of its nonzero difference from the chosen term. This also covers ties for the maximum. Therefore
$$
 z\le v_p((2i-1)!!(2k-2i-1)!!).
$$
We use $(-1)!!=1$. For $i>0$ this is at most $v_p(((2i-1)!!)^2(2k-2i)!)$, the exponent supplied by $j=i-1$ in $T_k$. For $i=0$ it is at most the exponent supplied by $j=k-1$.

Suppose instead that the chosen term is $2m-2j-1$ and let $M=v_p(2m-2j-1)$, $r=k-j-1$, and $F=(2j+1)!!(2r-1)!!$. At each level $q=p^\ell$, $\ell\ge1$, define

- $N_A(q)=\#\{0\le i<k:q\mid m-i\}$.
- $N_F(q)=\#\{0\le i<k:q\mid |2j+1-2i|\}$, so that $\sum_{\ell}N_F(p^\ell)=v_p(F)$.
- $\gamma_q(t)=1$ if $2(t\bmod q)\ge q$, and $0$ otherwise. Legendre's formula gives $v_p(C_t)=\sum_\ell\gamma_{p^\ell}(t)$.

If $\ell\le M$, then $2m\equiv 2j+1\bmod q$, hence $N_A(q)=N_F(q)$. Also $n+r\equiv(q-1)/2\bmod q$. The two residues of $n$ and $r$ lie either both in $[0,(q-1)/2]$ or both in $[(q+1)/2,q-1]$. It follows that $\gamma_q(n)=\gamma_q(r)$.

If $\ell>M$, maximality gives $N_A(q)=0$. Whenever $\gamma_q(r)=1$, one has $q\le2r-1$. The odd number $q$ then occurs among $1,3,\ldots,2r-1$, giving $N_F(q)\ge1$. In both ranges,
$$
 2N_A(q)-\gamma_q(n)\ \le\ 2N_F(q)-\gamma_q(r).
$$
Summing over all levels yields
$$
 2x-y\le 2v_p(F)-v_p(C_r)
       =2v_p((2j+1)!!)+v_p((2r)!).
$$
The identity on the right follows from $(2r-1)!!=(2r)!/(2^r r!)$ and $p$ odd. Its right side is nonnegative. This proves the upper bound.

For sharpness at an odd prime $p$, fix $j<k$ and take $m=(p^L+2j+1)/2$, with $L$ arbitrarily large. Once $p^L>2k$, all the nonzero distances $|2j+1-2i|$ are smaller than $p^L$, so $x=v_p(F)$. Moreover $n=(p^L-1)/2-r$ has $\gamma_q(n)=\gamma_q(r)$ for $\ell\le L$ and neither number produces higher carries. Hence $y=v_p(C_r)$. Now $z\ge L$. It suffices to take $L\ge 2v_p(F)-v_p(C_r)$ to obtain $b=y+z-x\ge x$. The resulting value of $v_p(s/w)$ is exactly $2v_p((2j+1)!!)+v_p((2r)!)$. Choosing $j$ attaining the maximum proves the required local minimality. Distinct primes may use different values of $m$.

## Exact equivalence on an arithmetic progression

For $F=(2k+1)!$, suppose $F^2\mid m+1$. Then $s=w$. In particular
\[
(m!)^2\mid (2(m-k))!
\quad\Longleftrightarrow\quad
(m)_k\mid C_m
\]
at every $m\ge k$ in the residue class $-1\bmod F^2$. This class has natural density $1/F^2$ among the integers. Whether it contains infinitely many witnesses remains open for general $k$.

Indeed $D=\prod_{h=0}^{2k-1}(2m-h)$ is congruent to $\prod_{h=0}^{2k-1}(-2-h)=F$ modulo $F^2$. For $p\le2k$, put $e=v_p(F)\ge1$. Congruence modulo $p^{e+1}$ shows $v_p(D)=e$. The Catalan divisibility $m+1\mid C_m$ gives $v_p(C_m)\ge2e$. Both clearing multipliers therefore have valuation zero at $p$. Their valuations coincide at every larger prime by the theorem. The corresponding Lean theorems are `progression_shortages` and `progression_witness_iff`.

## Checks and relation to earlier work

The standalone Lean file `OptimalWindow.lean` proves the displayed closed formula and its minimality in `BinomialWindow.SharpCarry.least_factorial_correction`. Its statement uses the original factorial and descending-factorial denominators. The theorem `erdos727_implies_infinitely_many_396` gives infinitely many witnesses for every parameter of problem 396 under the assertion of problem 727. The file also proves a simpler uniform multiplier
$$
 2^k H_k^2,\qquad
 H_k=\mathop{\mathrm{lcm}}_{0\le i\le k}
          (2i-1)!!(2k-2i-1)!! .
$$
Lean defines $H_k$ by taking the row and column products in the matrix with entries $|2i+1-2j|$, $0\le i,j<k$. The row at $i$ is $(2i+1)!!(2k-2i-3)!!$, and the columns supply the same family of products in reverse. The table compares it with the least value $T_k$. The script `verify_correction.py` compares exact factorial denominators in 4,620 pairs and verifies the local sharpness constructions for all $k\le20$.

| $k$ | Least $T_k$ | Elementary upper bound $2^k H_k^2$ |
| --- | ---: | ---: |
| 1 | 2 | 2 |
| 2 | 36 | 36 |
| 3 | 1,800 | 1,800 |
| 4 | 529,200 | 1,587,600 |
| 5 | 28,576,800 | 28,576,800 |
| 6 | 34,577,928,000 | 172,889,640,000 |

Pomerance's 2015 Theorem 4 compares translates of the single-shift sets up to a set of density zero. The research note L23 establishes density-zero symmetric difference for the two product-window witness sets and already identifies the matching local tests above $2k$. Pomerance's later Theorem 1 proves a density-one statement for the first power of the forward product $\prod_{i=1}^k(n+i)$ on a growing range of $k$. The squared forward product is the one that occurs in problem 727. Infinitude for arbitrary fixed $k$ and unconditional witnesses for every terminal window remain open. [Pomerance, 2015](https://math.dartmouth.edu/~carlp/amm2015.pdf) · [Product-window density comparison L23](https://erdosproblems.ai/wiki/theory/number_theory/L23_central_binomial_product_density) · [Pomerance, Remarks on the middle binomial coefficient](https://math.colgate.edu/~integers/aa47/aa47.pdf).

## 任意区间中的分母差异

沿用 $m=n+k$、$C_m=\binom{2m}{m}$。记 $w_k(n)$ 为使 $(m)_k\mid wC_m$ 的最小正整数，$s_k(n)$ 为使 $(m!)^2\mid s(2n)!$ 的最小正整数。对每个固定 $k\ge1$、任意起点 $a\ge0$ 和长度 $H\ge1$，有

\[
\#\{a\le n<a+H:s_k(n)\ne w_k(n)\}\le C_k H^{1-\delta_k},\qquad
\delta_k=\min\left\{\frac1{12},\frac{\log(6/5)-(\log 2)/6}{\log(2k)}\right\}>0.
\]

Lean 证明给出可取的常数 $C_k=3\sum_{p\le 2k,\ p\text{ 素}}(2+k(3^{k v_p(k!)}+1))$，与区间起点、长度都无关。该计数包括两边整除条件同时失败、但最小分母乘子有差异的位置，因此也给出两个见证集合对称差的上界。

若两种乘子有差异，前面的逐素数比较给出一个 $p\le2k$，使 $v_p(C_n)<2v_p(\prod_{i=1}^k(n+i))$。在进位少的情形，每个达到 $\lceil p/2\rceil$ 的低位都强制一次进位，可按完整剩余类对低位的权重精确求和。在连乘的赋值大的情形，取赋值最高的一项，其余各项的赋值由它们与该项之差控制。这样两部分的计数都与区间位置无关。

L23 的双极限论证给出见证集合对称差的零自然密度，先固定低位截止数也可推出零上 Banach 密度。Pomerance 2015 年第 643 页包含单因子平方的密度比较，2026 年论文处理随下标增长的一次正向连乘。Sothanaphan 关于 #728 的引理 6、8–12 与 15 给出进位及高素数幂的相关估计。本次加入的是固定 $k$ 的全体最小分母乘子之间、对任意起点一致的显式幂次误差。 [L23](https://erdosproblems.ai/wiki/theory/number_theory/L23_central_binomial_product_density/_proof) · [Pomerance 2015](https://math.dartmouth.edu/~carlp/amm2015.pdf) · [Pomerance 2026](https://math.colgate.edu/~integers/aa47/aa47.pdf) · [Sothanaphan](https://arxiv.org/html/2601.07421v5)

Lean 4.36.0 已逐项核验 `BinomialWindow.IntervalDensity.uniform_interval_bound`、`savingExponent_pos` 与 `savingExponent_eq`。它们的公理依赖均为 `propext`、`Classical.choice` 和 `Quot.sound`。

[一致区间界的完整推导](../reference-proofs/binomial-window/UniformIntervalBound.md)

## 精确的斐波那契计数

当 $k=1$、$R\ge1$ 时，初始区间 $0\le n<2^R$ 中两种最小清分母不同的位置数恰为 $F_{R+1}$。这是所有同长整数区间所能达到的最大值。对所有固定的 $k\ge1$，初始区间 $[0,H)$ 中也至少有常数倍的 $H^{\log_2\varphi}$ 个不同位置，其中 $\varphi=(1+\sqrt5)/2$。对 $k=1$ 的任意起点，上界有相同的幂指数。[计数证明](../reference-proofs/binomial-window/FibonacciLower.md) · [数值复算](../reference-proofs/binomial-window/verify_fibonacci.py) · [公理检查](../reference-proofs/binomial-window/AuditOptimalWindow.lean)

## 窗口长度增大时的指数

每个奇素数 $p<2k$ 都给出一族初始区间中的差异位置，指数为 $\log_p((p+1)/2)$。对 $k\ge3$ 选取 Bertrand 定理给出的素数，推出对所有充分大的 $H$，$N_k(0,H)\gg_k H^{1-\log 2/\log k}$。结合前面的任意起点上界，最佳可节省的幂指数随 $k$ 增长的量级为 $1/\log k$。无进位数字计数及尾界出自 Pomerance 等人的已有工作，此处将它们用于强弱两种清分母不同的位置。[证明及原始来源](../reference-proofs/binomial-window/OddPrimeLower.md) · [数值核验](../reference-proofs/binomial-window/verify_prime_patterns.py)
