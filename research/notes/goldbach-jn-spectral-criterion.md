# A spectral threshold for binary Goldbach at a fixed even integer

**Research note for the Goldbach roadmap.** For every even integer $N\ge52$, the existence of a prime pair of sum $N$ is equivalent to a strict inequality for the minimum of a largest eigenvalue. The two alternatives are separated by an explicit gap. The pointwise lower estimate needed to use the criterion on every sufficiently large even integer remains open.

## Definitions and theorem

Fix an even integer $N\ge52$. Use the complete set of rows

$$
P_N=\{p\text{ prime}:3\le p\le N/2,\ 3\nmid N-p\},
\qquad h=|P_N|,\qquad g=7/200.
$$

This set contains 3 if $3\nmid N$, and contains 7 otherwise. For $1/2\le s\le1$, write $R_s(x)=1+s(x-1)$ and $D_s(n)=\prod_{\ell\ \mathrm{prime},\ \ell\mid n}R_s(\ell)^{v_\ell(n)}$. Define

$$
b_p(s)=\frac{R_s(N-p)-D_s(N-p)}{N},\qquad
G_N(s)=\frac gh\mathbf1\mathbf1^{\mathsf T}-\operatorname{diag}_{p\in P_N} b_p(s),
\qquad J_N=\min_{1/2\le s\le1}\lambda_{\max}(G_N(s)).
$$

The entries are continuous, so the variational characterization of the top eigenvalue and compactness give an attained minimum.

**Theorem.** Write $r(N)$ for the number of unordered prime representations, counting a repeated summand once. If $r(N)\ge1$, then $J_N\ge gr(N)/h$. If $r(N)=0$, then $J_N\le g-1/10+1/N$. Consequently, for each even $N\ge52$,

$$
(\exists\ p,q\ \mathrm{prime},\ p+q=N)
\quad\Longleftrightarrow\quad
J_N>-g-\frac{1}{2N}.
$$

**Proof.** Both summands of such a representation are odd, since an even $N>4$ cannot be 2 plus a prime. Order them as $p\le q$. Then $q\ge N/2>3$, so $p\in P_N$. Distinct unordered representations have distinct smaller summands. On these $r(N)$ rows, $D_s(q)=R_s(q)$ for every $s$. When $r(N)>0$, the unit vector constant on these rows and zero elsewhere has Rayleigh quotient $gr(N)/h$ at every $s$.

Conversely, suppose $r(N)=0$. Every $n=N-p$ in the row set is odd, composite and coprime to 3. If $n=ab$ with $a$ its least prime factor, then $5\le a\le\sqrt n$. The identity

$$
R_s(uv)-R_s(u)R_s(v)=s(1-s)(u-1)(v-1)
$$

gives $D_s(n)\le R_s(a)R_s(b)$ by multiplying the prime factors of $b$ successively. Since $x+n/x$ decreases on $[1,\sqrt n]$, we have $a+b\le5+n/5$, hence $(a-1)(b-1)\ge4n/5-4$. At $s=1/2$ this gives $b_p(1/2)\ge n/(5N)-1/N\ge1/10-1/N$ on every row. The rank-one positive term has top eigenvalue $g$. The Rayleigh quotient on any unit vector at $s=1/2$ is therefore at most $g-1/10+1/N$, which also bounds the minimum $J_N$ from above. The separation is strict since

$$
\left(-g-\frac1{2N}\right)-\left(g-\frac1{10}+\frac1N\right)
=\frac3{100}-\frac3{2N}>0.
$$

## Downstream use and review request

The proposed independently checkable lemma is the fixed-$N$ equivalence above. Its dependencies are elementary prime factorization, the displayed product identity, and the finite-dimensional Rayleigh principle. An independent estimate $L_N\le J_N$ with $L_N>g-1/10+1/N$ for every sufficiently large even $N$ would exclude the entire no-representation branch. The source need not identify any individual prime pair. Constructing such an estimate is the remaining arithmetic problem.

For comparison, the project's [CentralPositiveDensity](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/ec27a304e911c96966ab4709d9cd7fa48b19e42e/lean/Conjectures/Goldbach/CentralPositiveDensity.lean#L2653-L2655) counts a positive proportion of even inputs in each sufficiently large dyadic interval with central log-weighted mass at least a constant times the interval scale. The theorem above transfers that estimate to $J_N\gg1/\log N$ on those inputs: each unordered representation contributes at most $2\log^2 N$ and $h\ll N/\log N$. It leaves the other inputs open.

The criterion and proof presented here are the contributors' derivation. We request mathematical review of the complete candidate pool, the midpoint case $p=q$, and the strict threshold before any formal task statement is frozen. This submission is a roadmap research note; Lean verification of the criterion is pending.

**中文摘要。** 对每个偶数 $N\ge52$，有素数表示时，取支撑在零阻尼行上的单位向量，得到 $J_N\ge gr(N)/h$。无表示时，每个互补数都是最小素因子至少为 5 的奇合数，在共同参数 $s=1/2$ 处得到 $J_N\le g-1/10+1/N$。两界推出严格阈值的双向判据。仍待证明的是对每个充分大偶数的独立下界。
