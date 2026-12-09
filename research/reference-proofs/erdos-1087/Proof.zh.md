# 第 1087 题与等腰三元组

设 $P\subset\mathbb R^2$ 为 $n$ 点集。记 $T(P)$ 为含有两条等长且不同的无向边的四元子集数，$f(n)=\max_{|P|=n}T(P)$。记 $I(P)$ 为满足 $y\ne z$、$|x-y|=|x-z|$ 的有序三元组 $(x,y,z)\in P^3$ 数。等式已保证 $x\ne y,z$。允许三点共线，例如顶点恰是另两点的中点。Erdős 与 Purdy 在 1971 年原文第 4 节给出 $n^3\log n\ll f(n)\ll n^{7/2}$。本项目的冻结题还要求对每个 $\varepsilon>0$ 都有 $f(n)\ll_\varepsilon n^{3+\varepsilon}$。[原论文](https://doi.org/10.1016/0097-3165(71)90028-8)

## 等价条件

冻结题成立，当且仅当对每个 $\varepsilon>0$，所有充分大的 $n$ 及所有 $n$ 点集 $P$ 都满足 $I(P)\ll_\varepsilon n^{2+\varepsilon}$。

记 $D(P)$ 为含有两条不共端点的等长边的四元子集数。若四元子集的一对等长边共用一个端点，它包含一个等腰三元组，第四个点有至多 $n$ 种选择。反过来，每个有序等腰三元组可加 $n-3$ 个不同的第四点；固定四元子集对应至多 $4\cdot3\cdot2=24$ 个这样的有序延拓。因此对 $n\ge4$ 有

$$
 I(P)(n-3)\ \le\ 24T(P), \qquad T(P)\ \le\ nI(P)+D(P).
$$

不共端点的两条边可以排序并定向，从而得到一个有序等长线段对。由点对恢复四个端点的集合同其选取无关，故不同的四元子集不能给出同一个有序点对。Guth 与 Katz 的命题 2.2 对所有有序等长非零线段对给出 $O(n^3\log n)$ 上界，因而 $D(P)\ll n^3\log n$。对任何固定 $\varepsilon>0$，当 $n\ge1$ 时 $\log n\le n^\varepsilon/\varepsilon$。代入右侧不等式得到等价条件的充分性。由左侧不等式及 $n-3\ge n/2$（$n\ge6$）得到必要性。冻结下界已由格点构造覆盖。[Guth–Katz，命题 2.2](https://annals.math.princeton.edu/wp-content/uploads/annals-v181-n1-p02-p.pdf)

## 两种可定量的情形

若每条直线至多穿过 $M$ 个点，则给定有序端点 $y\ne z$，顶点 $x$ 位于它们的垂直平分线上，从而 $I(P)\le M n(n-1)$。因此 $T(P)\ll n^3(M+\log n)$。对任意无三点共线点集，以及对最大共线点数随 $n$ 次幂以下增长的点集族，这已经给出冻结题的四元组上界。

一般点集也满足 $I(P)\ll n^{7/3}$。令 $r_\ell=|P\cap\ell|$，$w_\ell$ 为垂直平分线是 $\ell$ 的有序端点对数。反射在给定第一个端点时唯一确定第二个端点，故 $w_\ell\le n$。此外 $\sum_\ell w_\ell=n(n-1)$，且 $I(P)=\sum_\ell w_\ell r_\ell$。若 $K=\lceil n^{1/3}\rceil$，有

$$
 I(P)\ \le\ n^2K+n\sum_{j=K+1}^{n}|\{\ell:r_\ell\ge j\}|.
$$

线族只取这些有序端点对的垂直平分线。Szemerédi–Trotter 的富直线界给出 $ |\{\ell:r_\ell\ge j\}|\ll n^2/j^3+n/j$ 对 $j\ge2$ 成立。求和后右边为 $O(n^2K+n^3/K^2+n^2(1+\log n))=O(n^{7/3})$。于是 $f(n)\ll n^{10/3}$。`Erdos1087TenThirds.lean` 形式化了此处的 Pach–Sharir 指数。代码用斜率和截距表示非竖直线，竖直平分线的贡献单独用 $n^2$ 控制。[Pach–Sharir，1992](https://doi.org/10.1016/0097-3165%2892%2990094-B)

Pach 和 Tardos 证明了更强的文献界。令 $\beta=(11e-3)/(5e-1)\approx2.1365$，则对每个固定的 $\varepsilon>0$ 有 $I(P)=O_\varepsilon(n^{\beta+\varepsilon})$，因而 $f(n)=O_\varepsilon(n^{1+\beta+\varepsilon})$。每个非共线无序三角形最多对应六个有序三元组，额外的有序共线三元组至多 $n(n-1)$，因为给定两臂端点后中点唯一。该更强估计与上述有界共线点数的分支在本文作书面说明。[Pach–Tardos，摘要、引言与定理 1](https://www.renyi.hu/~pach/publications/isosceles.pdf)

冻结题剩余的范围是任意逼近 2 的正指数误差。求解需要对所有平面点集建立一致的近二次等腰三元组界。
