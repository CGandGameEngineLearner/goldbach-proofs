# 格点过采样系数达到 8/5 的素数边长恰为 5

设 $T\subseteq\{0,\ldots,q-1\}^2$，$m=|T|$，$E$ 为 $T$ 中所有方向的无序共线三元组数。每组由三个互异的格点组成，四点共线时计入其中全部四个三元组。研究台的过采样条件为

$$
3cq\le 2m,\qquad 27E(cq)^2\le 4m^3.
$$

hy-jaw 在讨论 #7150 第 1 节证明了 $c\le8/5$，并指出端点处必有 $m=12q/5$。本文给出达到该端点的整点集，并证明对任意素数 $q$，存在满足上述两式且 $c=8/5$ 的 $T$，当且仅当 $q=5$。原题在所有充分大的模四余一素数上寻找固定 $c=3/2+d$、$0<d<1/10$ 的构造，这一存在性问题仍然开放。[原题](https://www.movan.tech/goldbach/problems/no-three-in-line/?lang=zh&lemma=L-no-three-in-line-cut-5e4f6c60e931cd24684d1205) · [上界与端点必要条件](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7150) · [整点例的讨论记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7150#discussioncomment-20046497)

## 十二点的最小三元组数

在 $5\times5$ 网格中按下表选择十二个点。

| 横坐标 $x$ | 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- |
| 选取的纵坐标 $y$ | 0, 1 | 1, 3 | 0, 4 | 0, 2, 4 | 1, 2, 3 |

全部 $\binom{12}{3}=220$ 个三点子集中，只有四组的整数面积行列式为零。它们分别在 $y=0$、$y=1$、$x=3$ 和 $x=4$ 上。给定任意十二个点，每条含 $r$ 个点的行或列贡献 $\binom r3\ge r-2$ 个三元组。横向与竖向的三元组互不重叠，各行及各列的点数之和均为 $m$，所以 $E\ge2(m-2q)=4$。这既证明了最小值，也给出了达到它的点集。

取 $q=5$、$c=8/5$，上述点集满足 $m=12$ 和 $E=4$。两条预算均取等号，

$$
3cq=2m=24,\qquad 27E(cq)^2=4m^3=6912.
$$

## 素数边长分类的必要方向

Lean 文件同时形式化了 #7150 中排除其他素数边长的论证。写 $s=m/q$、$e=E/q$。在 $c=8/5$ 时，预算给出 $s\ge12/5$ 和 $e/s^3\le25/432$。行列计数给出 $e\ge2(s-2)$。另一个下界是 $e\ge s(s-1)(s-2)/3$。确实，对 $f(z)=z(z-1)(z-2)$，每条线上点数 $r$ 满足

$$
f(r)-f(s)-f'(s)(r-s)=(r-s)^2(r+2s-3)\ge0.
$$

分别在行、列上求和，平均点数均为 $s$，故一次项消失。若 $s\ge3$，三次下界给出 $e/s^3\ge2/27>25/432$。若 $12/5\le s<3$，一次下界给出 $e/s^3\ge2(s-2)/s^3$。右端在此区间严格递增，在 $12/5$ 处恰为 $25/432$。于是只可能有 $m=12q/5$。因 $m$ 是整数，$5\mid q$，而素数 $q$ 只能等于 $5$。

## Lean 复核

证书用非零整数法向量定义格点共线，两个不同的格点之差为 $(u,v)$ 时可以取法向量 $(v,-u)$。有限检查遍历三元子集并检验整数行列式。三个公开定理分别给出十二点的最小三元组数、显式点集满足端点预算，以及任意素数边长的充要条件。[Lean 源码](./GridPrimeEndpoint.lean)

从仓库根目录运行以下命令。工具链为 Lean 4.36.0，Mathlib 版本以仓库的 `lean/lake-manifest.json` 为准。

~~~sh
cd lean
lake exe cache get
lake env lean ../research/notes/GridPrimeEndpoint.lean
~~~

文件末尾打印 `GridPrimeEndpoint.minimum_triples_twelve_of_five`、`GridPrimeEndpoint.five_attains_sampling_bound` 和 `GridPrimeEndpoint.prime_sampling_endpoint_iff` 的公理依赖。三条定理均仅使用 `propext`、`Classical.choice` 和 `Quot.sound`。
