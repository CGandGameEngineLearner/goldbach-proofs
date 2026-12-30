# U4 容量上界中，哪些被删素数可以放回？

**结论**　对每个被删素数 $d$，如果补数 $N-d$ 是素数或属于新增集，就能得到 U4 要求的上界。这个条件涵盖 [PR #9652](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9652) 提出的修订版。修订版的完整题面已在本地用 Lean 检查。现行 U4 允许另一类删除，它们的统一上界仍待证明。

**Summary.** The capacity bound holds when every deleted prime has a complement that is prime or belongs to the added set. This covers the proposed revision in #9652. For the current U4 statement, the open part is a uniform estimate on a subset of the deletions that can be restored without creating a pair. All Lean checks reported here are local.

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

`FreeReduction.exact_remaining` 验证的是这个命题与现行 U4 等价。剩余补数都大于 $z^2$。它们要么含有两种不同的小素因子，要么恰有一种小素因子 $p$，且 $P_N>K$、$p\notin B$。下一步需要对这两类补数给出统一的计数上界。

## 检查范围与版本

本笔记只记录研究结论和未决问题。证明源码保留在私有复核包中。这里没有平台核验回执，也没有给出强哥德巴赫猜想的证明。

- 在 Lean 4.36.0、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 下从源码重新编译三份文件，核对 252 条定理声明，含辅助引理。另为 v2 题面编译了一个直接推论。公理检查只出现 `propext`、`Classical.choice`、`Quot.sound`。
- 下列 SHA-256 供将来比对。题面按 JSON 中 `statement` 字段解码后的 UTF-8 原文计算，不追加换行。源码按文件原始字节计算。

| 对象 | SHA-256 |
| --- | --- |
| 现行 U4 题面 | `5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a` |
| #9652 提案题面 | `1a2bfe476aa5585296e44bb061c8f416c11f3a6f445ca53a9c2be782aad00d54` |
| `GoldbachCertificates.lean` | `173be6830ee27748869a187bbcbf6fb5e7f5bb8d6f552a611fbbb05134b7d052` |
| `GoldbachDensity.lean` | `28e0d162c1fba79a66935ac200d22bf13e4735c6fc7b9692de8af4036eec6397` |
| `GoldbachFree.lean` | `a73649a5e5a2e50570bdba3188ae004e58ee083ab9110e9955abb1e18028dc67` |
| `U4PrimeComplement.lean` | `0e6fede3920fb06abb5a39d94778ab5734ece147cfdf35cde8df844f805ada89` |
