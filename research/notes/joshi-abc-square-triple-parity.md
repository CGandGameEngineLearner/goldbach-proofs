# ABC 平方三元组的两个奇偶分支各自等价于终点命题

设 $R(n)=\prod_{p\mid n}p$，乘积遍历不同素数。对互素的正整数 $a,b$，置 $c=a+b$。登记的 ABC 终点命题断言，对每个 $\varepsilon>0$，存在与 $a,b$ 无关的常数 $C_\varepsilon$，使 $\log c\le(1+\varepsilon)\log R(abc)+C_\varepsilon$。

项目先前把终点化为平方三元组 $u^2+(v^2-u^2)=v^2$ 的高度估计，再按 $v-u$ 的奇偶性拆分。其中 $0<u<v$ 且 $\gcd(u,v)=1$。这里证明，两个冻结分支各自就与完整 ABC 终点等价。另一方面，仅保留 $2u\le v$ 的平方三元组，得到的高度估计也与终点等价。各高度估计的无条件证明仍然开放。[原平方归约](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4053) · [已核验的提升引理](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/4058) · [原奇偶拆分](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/97a58abcab347800fef9cea7d65dbbc327c279c9)

| 平方根条件 | 登记不等式右侧对数所用的根基乘积 | Lean 定理 |
| --- | --- | --- |
| $v-u$ 为奇数 | $R(u)R(v)R(v-u)R(v+u)$ | `oddFactored_iff_endpoint` |
| $v-u$ 为偶数 | $R(u)R(v)R((v-u)/2)R((v+u)/2)$ | `evenFactored_iff_endpoint` |

## 两个分支间的直接双射

给定奇差的根对 $(u,v)$，令 $(r,s)=(v-u,v+u)$。因为 $\gcd(u,v)=1$，公因子 $\gcd(r,s)$ 整除 $2$；$r$ 为奇数，因此 $r,s$ 互素。它们的差为 $2u$。偶差根对的逆变换是 $(r,s)\mapsto((s-r)/2,(s+r)/2)$。这直接给出两个集合之间的双射。

变换后四个因子依次为 $r,s,(s-r)/2,(s+r)/2$，即原来的 $v-u,v+u,u,v$。根基乘积完全相同。较大根满足 $v<s<2v$，所以高度 $\log(v^2)$ 的改变量小于 $2\log 2$。这解释了为何可以保留同一个 $\varepsilon$ 而只改变加法常数。`parityRootEquiv`、`parityRoot_weights` 和 `parityRoot_height` 分别核验双射、乘积恒等式和高度界。[Lean 参考证明](../reference-proofs/JoshiSquareTripleEquivalence.lean)

## 从一个分支返回 ABC

奇差分支可将 $a,b$ 中的奇数选作 $v-u$，取另一个加数为 $u$，取 $v=c$。由 $v^2-u^2=(v-u)(v+u)$，新三元组的根基 $R'=R(u^2(v^2-u^2)v^2)$ 至多为 $2cR(abc)$。若要求 $2u\le v$，则直接选较小的加数作为 $u$。对于偶差分支，取 $a,b,c$ 中两个奇数为根。若 $c$ 为偶数且 $a\ne b$，这两个根正是 $a,b$，较大者至少为 $c/2$。等值且互素的情形只有 $a=b=1$，此时可取 $(u,v)=(1,3)$。

这些选择均满足 $c\le 2v$ 及 $R'\le2cR(abc)$。将平方三元组的不等式用于 $\delta=\varepsilon/(2+\varepsilon)$，即可得到

$$
(1-\delta)\log c\le (1+\delta)\log R(abc)+(3+\delta)\log 2+C_\delta.
$$

因为 $(1+\delta)/(1-\delta)=1+\varepsilon$，这正给出终点允许的指数。反向只须将终点用于互素的 $u^2$ 与 $v^2-u^2$。参考证明还核验两类四因子乘积和 $R'$ 之间的常数界。次数为二的指数换元可见 Ellenberg 的引理 4。[Ellenberg，§2](https://people.math.wisc.edu/~ellenberg/CongruenceABC.pdf)

四项冻结命题逐字取自研究台。可在项目锁定的 Lean 4.36.0 与 Mathlib 上独立检查此文件。[ABC 终点](https://www.goldbach.tech/problems/joshi-abc/api/task?lemma=L-joshi-abc-endpoint) · [平方三元组](https://www.goldbach.tech/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-c2d73cbc39b95b209f6519d4) · [奇差分支](https://www.goldbach.tech/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-c9a2c8a43d1f184cb8c6b8db) · [偶差分支](https://www.goldbach.tech/problems/joshi-abc/api/task?lemma=L-joshi-abc-cut-db582fd89aac09fc03a0cc3e)
