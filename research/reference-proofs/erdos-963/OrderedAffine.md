# Erdős 963 的有限仿射耗散引理

本包只有一份 Lean 源码 `Erdos963OrderedAffine.lean`，直接导入 `Mathlib`。源码大小为 163,065 字节，SHA-256 为 `ea82bd090628f1d79c8e8e1baeebdfc349471cb7f77ae1f29c40e4f43e677f64`。项目使用 Lean 4.36.0 和 [Mathlib 提交 fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。

## 数学陈述

三个入口均在 `Erdos963.OrderedAffine` 命名空间内。仿射耗散指所有等基数子集的和两两不同。

| Lean 定理 | 结论 |
| --- | --- |
| `eight_integers_extract_five` | 每个八元素整数集合都含有严格递增的五个仿射耗散元素。 |
| `seven_integers_hexagon` | 若七元素整数集合的每个递增五元组都有等基数子集和碰撞，则原集等于 `{t−u−v, t−v, t−u, t, t+u, t+v, t+u+v}`，其中 `0 < u < v`。 |
| `opposite_hexagons_compatible` | 两组六角形按中心从低到高排列，中心相差正奇数 `g`，两组的三个半径均为偶数。各组六角形可分别选出三个点，使两组的正差集合互不相交，且两组由两个不同点所得的和集合互不相交。 |

双六角引理以半半径坐标书写。设两个中心为 `α`、`α+g`，低组的三个半半径为 `r, r+d, 2r+d`，高组为 `u, u+e, 2u+e`，其中四个参数均为正整数。低组的实际点为 `α+2x`，高组为 `α+g+2y`。任意一条跨组对和碰撞等价于 `x₁+x₂ = y₁+y₂+g`，跨组正差碰撞等价于 `x₂−x₁ = y₂−y₁`。这正是源码中 `CrossClash` 排除的等式。

七点和八点证明按有序五元组的五种四元碰撞分支。七点使用 60 个算术状态，八点使用 53 个。双六角证明检查十五种三点对的选择，归并为 80 个状态。所有状态均由具体 Lean 推理封闭，最终证明仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

## 复验

从该项目的 `lean/` 目录运行下列命令。将源码的实际路径作为最后一个参数。

```sh
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false /absolute/path/Erdos963OrderedAffine.lean
```

文件末尾的三个 `#print axioms` 会打印各入口的依赖公理。要从其他文件引用，可将本文件作为 `Erdos963OrderedAffine` 模块编译，然后 `import Erdos963OrderedAffine`。

## 来源

Plasma 的两份研究笔记给出了相应陈述与双六角的三点选择。本证明独立构造有序线性等式的分支，并将每一支交由 Lean 验证。核对固定版本的完整 Git 树共 27,025 项，其中 404 份 Lean 源文件逐一通过 Git blob 校验。该版本的七个 `Problem963` Lean 模块处理赋值、基数、整数模型及渐近界。这三项有限结论出现在研究笔记中。[八点笔记](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/research/erdos_963/affine_eight.md) · [七点分类、相容三点及十四点笔记](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/wiki/research/erdos_963/affine_fourteen.md) · [Plasma 的 Apache-2.0 许可证](https://github.com/plasma-ai/erdos/blob/5c555a89c6305fa110d3280c5e3561bfaff946da/LICENSE)
