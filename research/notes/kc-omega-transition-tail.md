# Ω(|p−b|) 计数的过渡区与尾部

两条登记命题对同一个素数计数给出了不相容的相对误差估计。取 `b = 2`，下述整数序列同时落入两条命题的适用范围。Lean 定理 `frozen_clt_tail_incompatible` 证明两个冻结命题的合取为假。单独判定哪一条为假还需要独立的计数估计。[Lean 参考证明](../reference-proofs/KcOmegaTransitionIncompatibility.lean)

| 冻结任务 | 原命题 UTF-8 文本的 SHA-256 |
| --- | --- |
| `L-goldbach-kc-omega-beyond-pb-clt` | `a1f615b09b182b7ca79ba4b21c992e9f9aefd3610c26e6b07cd0843b46e01360` |
| `L-goldbach-kc-omega-beyond-pb-tail` | `9e232bfc3852fea721c0477e15b51dd0d98812e3eada06cd4f34efb63ced523a` |

## 两种估计在同一整数上的取值

记 $L=\log\log x$，$P$ 为不整除 $b$ 的最小素数，$\Phi$ 为标准正态分布函数。对于 $b=2$ 有 $P=3$。两条命题都取 $C=4$，尾部取 $K=1$，过渡区取 $M=2$。给定两个起始阈值，取超过两者且 $L\ge4$ 的自然数 $x$，并取

$$r=\lceil 3L+\sqrt L\rceil,\qquad j=r+1,\qquad u=\frac{r-3L}{\sqrt{3L}}.$$

由 $\sqrt L\le r-3L<\sqrt L+1\le\min(L,\sqrt{3L})$ 得到 $r\le4L$ 且 $0<u\le1$。此时两条命题中的 $q$ 都是满足 $\Omega(|p-2|)=j$ 的素数 $p\le x$ 的个数。

设 $A$ 为两条命题共同的主项中不含 $\Phi(u)$ 的部分。两处出现的欧拉偏积相同，因而假设中给出的极限 $G$ 相等。在这个积中 $p=2$ 的因子是 $1/8$，$p=3$ 被略去。对于 $p\ge5$ 的素数，利用 $(1-1/p)^3\ge 1-3/p$，对应的因子至少为

$$\left(1-\frac3p\right)\left(1+\frac{3(p-1)}{(p-2)(p-3)}\right)=1+\frac{3}{p(p-2)}.$$

于是 $G\ge1/8$。双素数常数的积也收敛，且由 $\prod_{k=2}^m(1-k^{-2})=(m+1)/(2m)$ 可得下界 $1/2$。其余因子均为正，故 $A>0$。

令 $h=\Phi(1)<1$，$\varepsilon=(1-h)/4$。尾部估计推出 $(1-\varepsilon)A\le q$，过渡区估计和 $\Phi(u)\le h$ 推出 $q\le(1+\varepsilon)hA$。两端的系数之差为 $(1-h)(3-h)/4>0$，产生矛盾。证明只用到了尾部命题中的主项估计。

## 与预印本的对应

Karalis 与 Cleveland 在 v4 第 12 页推论 1.15(i) 中要求 $(r-PL)/\sqrt L\to+\infty$，推论 1.15(ii) 在 $u$ 有界时保留 $\Phi(u)$。上述序列的第一个比值趋于 $1$，属于论文的过渡区。[Zenodo v4，第 12 页](https://zenodo.org/records/24925633/files/The-number-of-prime-factors-of-N-minus-p-and-of-p-plus-2.pdf#page=12)

保留原有的 $b,C,j,r$ 限制后，尾部的量词应允许位移阈值随精度增大。具体地，对每个 $\varepsilon>0$，存在 $K>0$ 及 $x_0$，使所有 $x\ge x_0$ 和 $j\ge2$ 在 $r-PL\ge K\sqrt L$、$r\le CL$ 时满足所列误差界。`uniform_tail_iff_all_sequences` 证明了该量词顺序在固定精度下与序列叙述的等价性，即样本大小和标准化位移沿任意序列同时趋于正无穷时，估计最终成立。
