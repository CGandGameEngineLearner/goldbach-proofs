# U4 容量上界中，哪些被删素数可以放回？

**结论**　对每个被删素数 $d$，如果补数 $N-d$ 是素数或属于新增集，就能得到 U4 要求的上界。这个条件涵盖 [PR #9652](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9652) 提出的修订版。修订版的完整题面已在本地用 Lean 检查。现行 U4 允许另一类删除，它们的统一上界仍待证明。

**Summary.** The capacity bound holds when every deleted prime has a complement that is prime or belongs to the added set. This covers the proposed revision in #9652. For the current U4 statement, the open part is a uniform estimate on a subset of the deletions that can be restored without creating a pair. All Lean checks reported here are local.

**本次新增**　文末给出一个关于素数特征和的无条件二择一结论，以及两种等价条件。其中一种可对给定偶数用整数核对。推导充分大偶数的哥德巴赫表示需要现行 U4 和额外估计。

## 两个版本的差别

当前任务为 `L-sieve-parity-u4-beurling-capacity-obstruction`。下文用 $N$ 表示题面的 $H$，用 $C$ 表示 $C_0$。

| 题面 | 对每个被删素数 $d$ 的要求 | 本地进展 |
| --- | --- | --- |
| [现行 U4](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5261cf0de1b6b42007762dfa578fb3989ce95ce6/research/problems/sieve-parity/routes/04-type1-clearance-and-capacity/tasks/L-sieve-parity-u4-beurling-capacity-obstruction.json) | $d<N$ | 有部分上界和等价归约，整题未解 |
| [#9652 中的 v2 提案](https://github.com/olxxo/goldbach-proofs/blob/db192b9336df32ded3849438aea47edae885d372/research/problems/sieve-parity/routes/04-type1-clearance-and-capacity/tasks/L-sieve-parity-u4-beurling-capacity-obstruction-v2.json) | $d<N$ 且 $N-d$ 为素数 | `U4PrimeComplement.verified` 检查通过 |

两段 Lean 题面的唯一差别是新增的 `(H - p).Prime` 条件。提案背景可参看[原验证脚本 §4B](https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca/verification/pkg3_typeI_and_obstructions/verify_w20_u4_capacity.py#L349-L358)。截至本次核对，Goldbach.tech 目录中只有第一行的题目。

固定 $C\ge 0$。对充分大的偶数 $N$，从小于 $N$ 的素数集合中删去 $D$，添入同样多的合数 $A\subseteq [2,N)$。所得集合中没有两个数之和为 $N$，包括两个数相等的情形。令 $L=\log N$。若对每个 $1\le q\le\sqrt N$ 和每个模 $q$ 的狄利克雷特征 $\chi$ 都有

$$
\left|\sum_{a\in A}\chi(a)-\sum_{d\in D}\chi(d)\right|\le \sqrt N\,L^C,
$$

就称 $(D,A)$ 为合格替换。两个版本的目标都是对各自条件下的所有合格替换证明

$$
|D|\ll_C F(N),\qquad F(N)=\frac{N(\log L)^2}{L^3}.
$$

## 现行 U4 的分界

记 $D_0$ 为所有满足以下两项的 $d\in D$ 构成的集合。

- $N-d$ 不是素数。
- $N-d\notin A$。

把 $D_0$ 的元素同时放回也不会产生和为 $N$ 的数对。称这些删除为**可恢复删除**。放回后等基数条件和特征和检验可能失效，因此以下估计始终使用原来的 $(D,A)$。

在现行题设下，`ExplicitCertificates.active_estimate` 给出

$$
|D\setminus D_0|\ll_C F(N).
$$

当 $D_0=\varnothing$ 时，`ExplicitCertificates.no_free_estimate` 给出完整的容量上界。一般情况下，`ExplicitCertificates.exact_free` 将现行 U4 等价地归约为 $|D_0|\ll_C F(N)$。

例如 $N=128$ 时，取 $D=\lbrace 5,19,23,31,61\rbrace$ 和 $A=\lbrace 9,33,35,51,63\rbrace$。这是一组合格替换，特征和误差至多为 $10<\sqrt{128}$。其中 $D_0=\lbrace 5,23\rbrace$，相应补数是 $123=3\cdot41$ 与 $105=3\cdot5\cdot7$。这个例子展示两版假设的差别，不能反驳渐近上界。

## 可恢复删除中已控制的部分

取 $z=\lfloor\exp(L/512)\rfloor^{16}$，称不超过 $z$ 的素数为小素数。对任意小素数集 $B$，令 $U_B$ 包含 $D$ 中满足下列任一条件的 $d$。

1. $N-d\le z^2$。
2. $N-d$ 没有小素因子。
3. $N-d$ 恰有一种小素因子，且它在 $B$ 中，重数不限。

当 $B$ 包含全部小素数时记为 $U$。它覆盖所有补数为两个素数之积的删除，允许两个素数相同。定义

$$
P_N=\prod_{p\mid N,\ p\ {\rm prime}}\frac{p}{p-1},
\qquad c(B)=1+\sum_{p\in B}\frac{6}{p}.
$$

- **逐点界**　$|U|\ll_C P_N F(N)$。对 $K\ge 1$，若 $c(B)\le K$，则 $|U_B|\ll_C K F(N)$。
- **平均界**　取任意 $S\subseteq[1,Y]$，其中每个元素都是充分大的偶数。为每个 $N\in S$ 任取一组合格替换，记对应的 $U$ 为 $U_N$。有 $\sum_{N\in S}|U_N|/F(N)\ll_C Y$。右侧依赖区间长度 $Y$，稀疏集合上不能直接换成 $|S|$。
- **排除一部分目标**　对每个固定的 $C$ 和所有充分大的正整数 $X$，在 $[1,2X]$ 内至少有 $X/10^7$ 个偶数根本不存在合格替换。

对应声明为 `LocalCapacity.pointwise`、`LocalCapacity.sharp_selection`、`LocalCapacity.mean_capacity` 和 `ManyTargets.positive_proportion`。$P_N$ 随 $N$ 变化，平均界仍不足以给出所有偶数上的统一常数。

## 精确剩余问题

在 $A$ 中取出形如 $uv$ 的元素组成 $A_{*}$，其中 $u,v$ 为素数且

$$
\sqrt N/L^{C+264}<u\le v<\sqrt N L^{C+264}.
$$

令 $D_m,A_m^{*}$ 分别为 $D,A_{*}$ 中与 $N$ 模 $m$ 同余的元素个数。对每个 $d\in D$，考虑所有满足 $m\mid N-d$ 且 $1\le m\le\sqrt N/L^{C+4}$ 的整数 $m$。若存在这样的 $m$ 使以下两式中至少一式失效，就把 $d$ 计入例外集 $I$。

$$
A_m^{*}\ge\frac{N}{mL^4},\qquad |D_m-A_m^{*}|\le D_m/L.
$$

`ReflectedCounts.discard` 给出 $|I|\le 6N/L^3$。因此同一集合 $D\setminus I$ 中的每个元素都同时满足所有相关除数的限制。不同除数对应的新增元素可能重叠。

给定 $K\ge 1$，定义

$$
R_{K,B}=(D_0\setminus I)\setminus
\begin{cases}
U & P_N\le K,\\
U_B & P_N>K.
\end{cases}
$$

**尚待证明的命题**　对每个 $C\ge 0$，存在 $K\ge 1$ 和 $M>0$，使得对所有充分大的偶数 $N$ 及其每一组合格替换，都能选取小素数集 $B$，满足 $c(B)\le K$ 且 $|R_{K,B}|\le M F(N)$。其中 $B$ 可以依赖 $N,D,A$，而 $K,M$ 和起点只依赖 $C$。

`FreeReduction.exact_remaining` 验证的是这个命题与现行 U4 等价。剩余补数都大于 $z^2$。它们要么含有两种不同的小素因子，要么恰有一种小素因子 $p$，且 $P_N>K$、$p\notin B$。以下进一步限制这两类补数。

## 补数在中间区间的素因子

现在可以进一步缩小 $R_{K,B}$。令 $\ell=\log L$，取任意固定整数 $k\ge1$，对每个 $d\in D$ 记

$$
J_k(d)=\lbrace p\text{ 为素数}\mid L^k<p\le z,\ p\nmid N,\ p\mid N-d\rbrace .
$$

**没有这类素因子时，上界已达标。** `LogWindow.gap_bound` 给出

$$
\left|\lbrace d\in D\mid J_k(d)=\varnothing\rbrace\right|\ll_C (1+k)F(N).
$$

这允许补数中出现任意多种不超过 $L^k$ 的素因子。更一般地，若 $T$ 为包含 $N$ 全部素因子的有限素数集，`MaskCapacity.capacity` 给出

$$
\left|\lbrace d\in D\mid
   \forall p\le z\text{ 为素数},\ p\mid N-d\Rightarrow p\in T\rbrace\right|
\ll_C \frac{N\ell}{L^3}\prod_{p\in T}\frac{p}{p-1}.
$$

$T$ 可以依赖整组替换。固定 $0<t<1$，`WindowTail.lower_tail` 和 `WindowTail.relative` 给出

$$
\left|\lbrace d\in D\mid |J_k(d)|\le t\ell\rbrace\right|
\ll_{C,k} F(N)L^{t-t\log t}
=o_{C,k,t}\left(\frac{N\ell}{L^2}\right).
$$

取 $t=1/2$，右侧上界中的 $L$ 指数为 $-3+(1+\log 2)/2\approx -2.1534$。它仍比目标上界多一个随 $N$ 增长的因子。

### 进一步的等价归约

记 $\tau(m)$ 为正约数个数，令 $H=6\ell |D|+3N/L^3$。沿用前述 $D_p$ 和 $A_p^{*}$ 的计数。定义

$$
R'_{K,B,k}=\lbrace d\in R_{K,B}\mid
  \tau(N-d)\le L^4,\quad \exists p\in J_k(d),\ pD_p\le H\rbrace .
$$

`WindowReduction.exact_window` 验证，对每个固定 $k\ge1$，把前述尚待证明的命题中的 $R_{K,B}$ 换为 $R'_{K,B,k}$，仍与现行 U4 等价。这个更小的集合依然需要统一上界。

`WindowSpread.dichotomy` 给出大规模替换必须满足的计数条件。对每个固定的 $C,k$，存在常数 $c_{C,k}>0$。若充分大的偶数 $N$ 有一组合格替换满足 $|D|>c_{C,k}F(N)$，则 $R'_{1,\varnothing,k}$ 包含超过一半的删除。把所有 $d\in R'_{1,\varnothing,k}$ 对应的、满足 $p\in J_k(d)$ 且 $pD_p\le H$ 的素数汇总去重，得到超过 $L^k/(18\ell)$ 个。它们都满足前述对 $A_p^{*}$ 和 $D_p$ 的同余计数限制。这里计数的是整组替换中的不同素数，单个补数无需含有这么多素因子。

## 同时保留同余和补数的小素因子

此前的 $D_m,A_m^{*}$ 逐个模数计数，允许同一个新增数反复出现。现在可以为每个模数选一份从 $D$ 到 $A$ 的双射，并让各轮中符合下述条件的指定配对互不重复。

令

$$
X=\lfloor N^{1/16}\rfloor,\quad
y=\left\lfloor\exp\!\left(\frac{L}{576\ell}\right)\right\rfloor,\quad
E_0=N/L^5.
$$

对 $x>0$，记 $s_y(x)$ 为 $x$ 的所有不超过 $y$ 的素因子按重数相乘的结果，空积为 1。对每个 $1\le q\le X$，用下面的有序对给 $n<N$ 分类。

$$
\lambda_q(n)=\big(n\bmod q,\ s_y(N-n)\big).
$$

在 $A$ 中取出半素数集合 $A^\circ$，要求两素因子满足 $\sqrt N/L^{C+5}<u\le v<\sqrt N L^{C+5}$，允许 $u=v$。这比前文定义 $A_{*}$ 时用的区间窄。令 $b_D(r,m)$ 和 $b_A(r,m)$ 分别为 $D$ 和 $A^\circ$ 中标签为 $(r,m)$ 的个数，省略对 $q$ 的依赖。

**单个模数。** `ProfileVariation.variation` 和 `ProfileMatching.matching` 分别给出

$$
\sum_{r=0}^{q-1}\sum_{m=1}^N |b_D(r,m)-b_A(r,m)|\le 268E_0
$$

以及一份双射 $f_q:D\to A$。除至多 $268E_0$ 个 $d$ 外，$a=f_q(d)$ 属于 $A^\circ$ 且 $\lambda_q(d)=\lambda_q(a)$。这同时保证 $d\equiv a\pmod q$，且对所有素因子都不超过 $y$ 的正整数 $t$，有 $t\mid N-d$ 当且仅当 $t\mid N-a$。这包括所有相关素数幂。两个补数也可能都没有这样的素因子。

**全部模数。** `ProfileRows.all_moduli` 给出一族双射 $f_q:D\to A$ 和指定子集 $V_q\subseteq D$，每个 $1\le q\le X$ 都满足 $|D\setminus V_q|\le670N/L^4$。对每个 $d\in V_q$，仍有 $f_q(d)\in A^\circ$，两者标签相同。该标签 $(r,m)$ 还满足

$$
m\le X,\qquad
\min\{b_D(r,m),b_A(r,m)\}\ge \frac{N}{qmL^5},\qquad
|b_D(r,m)-b_A(r,m)|\le b_D(r,m)/L.
$$

若 $q\ne q'$ 且 $d\in V_q\cap V_{q'}$，则 $f_q(d)\ne f_{q'}(d)$。只对指定子集要求不重复。令 $T$ 为至少在 $(1-1/L)X$ 个模数下属于 $V_q$ 的删除。`ProfileRows.row_bound` 给出 $|D\setminus T|\le670N/L^3$。

### 大规模替换需要怎样的二分图？

对上述一族双射，仅在 $d\in V_q$ 时连接 $d$ 和 $f_q(d)$，用 $q$ 标记这条边。每个顶点上所有边的标记互不相同，每对顶点至多连一条边。

`ProfileReduction.dichotomy` 给出以下必要条件。固定 $C\ge0$ 和正整数 $k$。存在 $B_{C,k}>0$，使得当充分大的偶数 $N$ 有一组合格替换满足 $|D|>B_{C,k}F(N)$ 时，可以选取上述一族双射以及两侧的子集

$$
U'\subseteq R'_{1,\varnothing,k}\cap T,\qquad W'\subseteq A^\circ,\qquad
\min\{|U'|,|W'|\}\ge |D|/4.
$$

只保留这两个子集之间的边，每个顶点仍至少有 $X/4$ 个不同的邻点。

`ProfileReduction.exact_graph` 验证，对任意固定的 $k\ge1$，现行 U4 等价于以下尚未证明的估计。对每个固定 $C\ge0$，所有充分大的偶数、所有合格替换、所有满足上述整族条件的双射和指定子集，以及所有满足上述包含关系、规模下界和度数下界的 $U',W'$，都有 $|U'|\ll_{C,k} F(N)$。目前的下界只限制大规模替换必须具有的结构，仍未得到这个上界。

## 两侧补数的除数能否集中在少数区间？

仍取上面的 $X,y,z$。和 $s_y$ 一样，$s_z(x)$ 也按重数计入所有不超过 $z$ 的素因子。下面两个估计都适用于整组 $D\cup A$，区间位置可以在看过替换后选取。

**较高截断点 $z$。** 取实数 $b\ge0$ 和正整数 $H$。定义 $Z_b(H)$ 为所有满足下列条件的 $n\in D\cup A$ 构成的集合。存在正整数 $m,u$ 使

$$
N-n=mu,\qquad H\le m\le \min\{HL^b,X\},\qquad
p\nmid u\ \text{对每个素数 }p\le z.
$$

允许 $u=1$。若有多个 $m$ 可选，每个 $n$ 只计一次。`SliceWindow.estimate` 给出一致上界

$$
|Z_b(H)|\ll_C (1+b)F(N).
$$

特别地，若 $s_z(N-n)$ 本身落在上述区间，就可以取它为 $m$。还允许 $m$ 含有大于 $z$ 的素因子，所以即使 $s_z(N-n)<H$，也可能计入 $Z_b(H)$。这里对小素因子的种数和重数都没有单独的限制。

**较低截断点 $y$。** 对每个满足 $H\ge L$ 的整数 $H$，定义

$$
Y(H)=\{n\in D\cup A\mid H\le s_y(N-n)\le 2H\}.
$$

`ClassInterval.deleted` 和 `ClassInterval.added` 给出 $|Y(H)|\ll_C F(N)$。这里没有 $X$ 的上限，但要求区间起点至少为 $L$。

因此，若固定数量的上述区间合起来覆盖至少固定正比例的删除或新增元素，并且 $b$ 有固定上界，就能对这类替换得到目标量级。此时隐常数还依赖于区间数、覆盖比例和 $b$ 的上界。一般情形还可能分散在越来越多的区间中，或有 $s_z(N-n)>X$ 的补数。

### 先固定配对，再选取区间

固定 $C\ge0$、整数 $k\ge1$、整数 $r\ge0$ 和实数 $b\ge0$。允许任选两组正整数起点 $I_Z,I_Y$，各至多 $r$ 个，且 $I_Y$ 中的每个起点至少为 $L$。从图的两侧删去

$$
Z_b(1)\ \cup\ \bigcup_{H\in I_Z}Z_b(H)\ \cup\ \bigcup_{H\in I_Y}Y(H).
$$

`SliceReduction.dichotomy` 给出常数 $B_{C,k,r,b}>0$。若充分大的偶数 $N$ 有合格替换满足 $|D|>B_{C,k,r,b}F(N)$，则可以**先固定**上节整族双射和指定子集。随后无论怎样选取这两组起点，剩余顶点中总能找到满足上节条件的 $U',W'$。两侧仍各有至少 $|D|/4$ 个顶点，最小度仍至少为 $X/4$。这两个子集允许随起点改变。

**还差的上界。** `SliceReduction.exact_intervals` 验证，对每组固定的 $k,r,b$，现行 U4 等价于以下未决命题。对每个 $C\ge0$、所有充分大的偶数和所有合格替换，给定任意满足上节条件的整族配对，总能选择两组允许的起点，使删点后**所有**满足上节条件的 $U',W'$ 都有 $|U'|\ll_{C,k,r,b}F(N)$。目前尚未证明这样的起点总能选到。

## 表示数很少时，素数特征和必须有多大？

记 $R(N)$ 为 $p+q=N$ 的有序素数对数，$p=q$ 时计一次。给定非负整数 $d$，用 $\mathcal C_d(N)$ 表示下面的**额外估计**。对所有实数 $x\ge 1$ 满足 $32x\le N$，所有整数 $1\le q\le N$ 和模 $q$ 的非主狄利克雷特征 $\chi$，都有

$$
\left|\sum_{x<p\le 32x,\ p\ \mathrm{prime}}\chi(p)\right|\le \sqrt{x}\,L^d.
$$

这个估计只涉及普通素数，模数上限是 $N$。原题检验的是两个替换集的差，模数上限是 $\sqrt N$。两项条件必须区分。

**无条件的二择一结论。** `PrimeInverse.test_or_swap` 给出，对任意固定的非负整数 $d$ 和实数 $B>0$，当 $N$ 充分大且

$$
R(N)\le \sqrt N\,L^{2d+15}
$$

时，以下两件事至少发生一件。

1. 至少有一个区间和一个非主特征违反 $\mathcal C_d(N)$ 的估计。
2. 存在满足现行题面全部替换条件的 $D,A$，检验指数为 $C=2d+16$，且 $|D|>B F(N)$。

这里 $B$ 在 $N$ 之前确定，检验指数与 $B$ 无关。若有某个固定的 $d$，使无穷多个偶数同时满足上述表示数上界和 $\mathcal C_d(N)$，则现行 U4 为假。`PrimeInverse.refutation_criterion` 给出了这一推论，尚未证明存在这样的无穷序列。

**条件推论。** 若现行 U4 成立，则每个充分大的、满足上述表示数上界的偶数必有第一种情况。再假设存在一个固定的 $d$，使 $\mathcal C_d(N)$ 对所有充分大的 $N$ 成立，则对任意固定非负整数 $j$，所有充分大的偶数都满足

$$
R(N)>\sqrt N\,L^j.
$$

`PrimeInverse.abundance` 和 `PrimeInverse.asymptotic_goldbach` 均保留这两个假设。这里没有证明任何一个假设，也没有给出可以衔接有限验证的起点。

## 一个可以用整数核对的等价条件

设 $P$ 为小于 $N$ 的素数集，$E=\sqrt N L^C$。取常数函数 1 及所有原题模数范围内的特征，收集它们的实部、虚部及各自的负值，去掉重复函数，得到一组实函数 $f_j$。另设一项 $f_\star(n)$，在素数上取 0，在其他整数上取 $-1$。给定 $M>0$，定义

$$
T_\star=-M F(N),\qquad T_j=2E+\sum_{p\in P} f_j(p)\quad(j\ne\star).
$$

对实函数 $v$，记

$$
K_N(v)=\sum_{1\le i<N/2}\max\bigl(0,\ \mathbf 1_{i>1}v(i),\ v(N-i)\bigr).
$$

这保留 $N-1$，排除 1 和偶数的中点。`GlobalExact.exact_global` 证明现行 U4 等价于如下命题。对每个 $C\ge0$，存在 $M>0$，使每个充分大的偶数 $N$ 都有非负且不全为零的实系数 $w_j$ 满足

$$
\sum_j w_jT_j+K_N\!\left(-\sum_j w_j f_j\right)\le0.
$$

求和包括 $\star$。这里的系数可依赖于 $N$，同一组系数要同时处理全部补数对。常数 $M$ 和起点允许随 $C$ 改变。

**有限的整数检验。** 再任意固定非负整数 $k$，令 $m=\lceil N/L^{2k}\rceil$。取整数表 $a_j,b_{jn}$ 满足

$$
NT_j\le a_j\le NT_j+2,\qquad
-Nf_j(n)\le b_{jn}\le -Nf_j(n)+2\quad(2\le n<N).
$$

`SparseExact.exact_sparse` 证明，现行 U4 也等价于以下命题。对每个 $C\ge0$ 存在 $M>0$，使每个充分大的偶数、每份符合上述范围的整数表，都能找到非负整数 $u_j$ 满足

$$
\sum_j u_j=m,\qquad
\sum_j u_j a_j+K_N\!\left(n\mapsto\sum_j u_j b_{jn}\right)\le0.
$$

常数和起点也可依赖于固定的 $k$。给定表和 $m$ 后，每个 $u_j$ 只需在 0 到 $m$ 之间取值，得分完全用整数计算。`SparseExact.certified` 另给出逐点结论。对于任意 $N\ge4$，将 $T_\star$ 改为 $-H$ 后，只要有一份合规表及一组通过检验的次数，就有 $|D|\le H$。

例如 $N=35\,928\,036$、$C=k=0$ 时，一份整数算例给出 $H=2\,004\,755$，小于 $|P|=2\,200\,111$。这是独立程序复算的单点结果。**仍须证明的是对所有充分大偶数的统一存在性。** 有限搜索无法替代这一步。

## 检查范围与版本

本笔记只记录研究结论和未决问题。证明源码保留在私有复核包中。这里没有平台核验回执，也没有给出强哥德巴赫猜想的证明。

- 在 Lean 4.36.0、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 下从源码重新编译九份文件，核对 614 条定理声明，含辅助引理。另为 v2 题面编译了一个直接推论。公理检查只出现 `propext`、`Classical.choice`、`Quot.sound`。
- 下列 SHA-256 供将来比对。题面按 JSON 中 `statement` 字段解码后的 UTF-8 原文计算，不追加换行。源码按文件原始字节计算。

| 对象 | SHA-256 |
| --- | --- |
| 现行 U4 题面 | `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a` |
| #9652 提案题面 | `1a2bfe476aa5585296e44bb061c8f416c11f3a6f445ca53a9c2be782aad00d54` |
| `GoldbachCertificates.lean` | `173be6830ee27748869a187bbcbf6fb5e7f5bb8d6f552a611fbbb05134b7d052` |
| `GoldbachDensity.lean` | `28e0d162c1fba79a66935ac200d22bf13e4735c6fc7b9692de8af4036eec6397` |
| `GoldbachFree.lean` | `a73649a5e5a2e50570bdba3188ae004e58ee083ab9110e9955abb1e18028dc67` |
| `GoldbachWindow.lean` | `9c3c1d5ce864e1868580b7b5d97ec01b48a1b43feefec3ac085b20f064cca57d` |
| `GoldbachProfile.lean` | `1791b68f53ce522e838414ffdfbe13cf27b6065baf8ffcffc298efb75df66734` |
| `GoldbachSlices.lean` | `eb019a3107e7468d6d6d0565e88b98ef8ee3d002d0b4ed0b49080ad62e8d3ab0` |
| `GoldbachInverse.lean` | `af3a3f60b244d775aee898d688d31cf068b3f81e5873a07973ee4fe298498ddf` |
| `GoldbachDual.lean` | `3e22d2bf96361d93c3934c81376891defa7d1810661c34dd0e6ac31d0e581613` |
| `GoldbachSparse.lean` | `7b790e13e4996df1f309dc7c9c63214a52204af00737b953ec228c29b5f0c93c` |
| `U4PrimeComplement.lean` | `0e6fede3920fb06abb5a39d94778ab5734ece147cfdf35cde8df844f805ada89` |
