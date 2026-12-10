# 第一象限高斯哥德巴赫猜想的等价形式与边界

取开第一象限 $Q=\{a+bi\in\mathbb Z[i]\mid a>0,\ b>0\}$。研究台的两条猜想等价。二元题要求坐标都大于 1 且坐标和为偶数的每个点能写成两个 $Q$ 内素元之和。三元题要求坐标都大于 2 的每个点能写成三个 $Q$ 内素元之和。两条猜想仍然开放。[Lean 证明](../reference-proofs/GaussianQuadrantBridges.lean)

| 冻结任务 | 声明 SHA-256 |
| --- | --- |
| `L-goldbach-gaussian-quadrant-binary` | `996ac73004a5e41383982e45d547e946ffb550cccf26520d7bff793ffa5e70fe` |
| `L-goldbach-gaussian-quadrant-ternary` | `726f25783099ea3d60ca0341bca035ae1b2384772ecbe04a29c6d1db3b14f630` |

## 两个方向的坐标界

假设二元题成立，给定 $a,b\ge 3$。若 $a+b$ 为偶数，先取素元 $1+i$。若为奇数且 $b\ge4$，取 $1+2i$。剩余情形有 $b=3$ 且 $a\ge4$，取 $2+i$。三个选择的范数分别为 2、5、5。减去选出的素元，两个坐标都至少为 2，坐标和为偶数，可以应用二元题。这也处理了角点 $3+3i$。Knill 已指出二元猜想蕴含三元猜想。[Some experiments in number theory，第 16 页](https://arxiv.org/pdf/1606.05971#page=16)

反过来，对二元目标 $a+bi$ 考虑 $(a+1)+(b+1)i$。三元猜想给出三个第一象限素元，它们的坐标和加起来是偶数，其中至少有一个的坐标和为偶数。第一象限里这样的高斯素元只有 $1+i$。去掉它，另外两个素元恰好给出所需的二元表示。这两步在 Lean 中合为 `GoldbachResearch.GaussianQuadrant.binary_iff_ternary`。[项目中的象限奇偶性引理](../../lean/Conjectures/Goldbach/GaussianQuadrantParity.lean)

## 实部为 2 的边界

令 $A$ 为使 $4k^2+1$ 为素数的所有正整数 $k$ 组成的集合。`boundary_iff_basis` 证明以下两个全称命题等价。

- 每个 $2+2Ni$（$N\ge2$）都是两个第一象限高斯素元之和。
- 每个整数 $N\ge2$ 都是两个 $A$ 中元素之和，允许两数相同。

在边界上，两加数的实部必须都是 1。若 $1+ti$ 为第一象限素元，则 $t^2+1$ 为有理素数。奇数 $t$ 只能等于 1。两个虚部之和为 $2N\ge4$，所以它们必为正偶数 $2k,2l$。反方向取 $1+2ki$ 与 $1+2li$，其素数范数保证它们是高斯素元。$N=1$ 对应单独的边界点 $2+2i=(1+i)+(1+i)$。[项目中的范数引理](../../lean/Conjectures/Goldbach/GaussianPrimeNormPrime.lean)

在加法基命题中取 $N=2B+2$，必有 $k>B$ 或 $l>B$。因此任一全局猜想都蕴含 $n^2+1$ 取素数值的 $n$ 无界，对应 `landau_of_binary` 和 `landau_of_ternary`。Knill 在原文用交换实部和虚部后的边界给出了二元猜想的这一推论。[Goldbach for Gaussian, Hurwitz, Octavian and Eisenstein primes，第 3 页](https://arxiv.org/pdf/1606.05958#page=3)
