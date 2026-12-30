# 任意数域上的椭圆曲线 L 级数如何归约到代数闭包内的模型

[Lean 源码](EllipticLSeriesTransport.lean) 的主要结论是一个无条件的等式。给定两个数域间的环同构 `σ : K ≃+* F` 和椭圆曲线 `E/K`，将系数用 σ 搬到 F 后，Mathlib 定义的整数系数算术函数及其 L 级数均保持相等。数域可处于不同的 Lean 宇宙。

这给 Hasse–Weil 与 BSD 的三个问题提供同一条路线。**解析延拓仍为待证输入**。下文只讨论这些问题中的延拓命题，不讨论 BSD 的秩公式。

## 已验证的传递定理

1. `EllipticLSeries.polynomial_equiv` 用 `primes σ` 配对两边整数环的一维素理想。对应的剩余域基数与局部多项式都相等。比较涉及局部整数环、赋值、整模型、约化和点数，包含坏约化处。
2. `transport_coefficients` 重新索引局部因子，得到 `(E.map (σ : K →+* F)).LFunction = E.LFunction`。由此 `transport` 给出整个函数 `(E.map (σ : K →+* F)).LSeries = E.LSeries`。后一等式比较的是 Mathlib 在每个复数处的定义值，完全不需要声称级数处处收敛。
3. `model` 把任意数域嵌入固定的 `AlgebraicClosure ℚ`，取像作为中间域。`of_models` 把只依赖于这个复函数的任意性质从这些模型传回原数域。

## 下一条需要独立验证的引理

目标是证明 `EllipticLSeries.EntireOnModels`。具体地，对每个满足 `NumberField k` 的 `k : IntermediateField ℚ (AlgebraicClosure ℚ)` 以及每条满足 `W.IsElliptic` 的 `W : WeierstrassCurve k`，需要找到一个在整个复平面上复可微的函数 L，使得对所有 Re(s) > 3/2 都有 L(s) = W.LSeries(s)。只要亚纯延拓时可把复可微减弱为 `Meromorphic L`，得到 `MeromorphicOnModels`。

| 研究台题目 | 在本文件中使用的归约 |
| --- | --- |
| `L-math-encyclopedia-hasse-weil-analytic` | `analytic_of_model`，需整个延拓 |
| `L-math-encyclopedia-hasse-weil-meromorphic` | `meromorphic_of_model` 或 `meromorphic_from_models` |
| `L-bsd-lfunction-number-field` | 同上，特化到 `Type` 与 `WeierstrassCurve.Affine` |

可检查的上游来源是 constantterm/gln 的 [模型域定义](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Functoriality/SmallRank/NumberFields/CharactersWithLocalConditions/Statement.lean#L8-L11)、
[Modularity 与 IsLFunction.equation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/EllipticCurves/Modularity/Statement.lean#L36-L56)
以及 [result](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/EllipticCurves/Modularity/Main.lean#L15) 的第一部分。
按这版源码的声明，所需信息是 `equation` 给出的 L、L 的复可微性和半平面等式的第一个分量。需要核实该解析输入的依赖及工具链兼容性。本地复核只覆盖本笔记的 Mathlib 证明，没有重放整套上游结果。

## 复核

在本仓库已准备好 Mathlib 的环境内运行以下命令。测试版本为 Lean 4.36.0、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。

```sh
cd lean
lake env lean -DwarningAsError=true --root=../research/notes ../research/notes/EllipticLSeriesTransport.lean
```

在源码末尾临时追加 `#print axioms EllipticLSeries.transport` 等命令可查公理。上述传递及延拓归约定理的本地检查只涉及 `propext`、`Classical.choice`、`Quot.sound` 范围内的公理。

### 为何需要先隔离解析输入

以本仓库 `29a63b581322caecf51d5a248278ee83921fd057` 和上面链接的 gln 版本为准，静态扫描 `Results.Clauses.EllipticCurves.Modularity.Main` 中可达的上游 Lean 源文件共 72,262 个。与本仓库 `lean/Migrated/constantterm/gln` 的同名模块交集为 6,901 个。若在第一次遇到本地同名模块时就停止向下遍历，仍然访问 65,141 个上游文件，合计 767,177,835 字节。后一种统计会跳过部分间接依赖，不能直接用两个总数相减得到。

[离线复算脚本](CountTransport.py) 用单行 import 的文本扫描估计直接搬运源码的规模。同名模块未必等价。这组数不能用作最小证明依赖数，也不能代替内核检查。从本仓库根目录运行下列命令，其中 `GLN` 是包含该提交的本地 gln 仓库路径。

```sh
rev=9924a353b78b2920c20fdf585ae0e302d6206451
git -C "$GLN" archive --format=tar.gz --prefix="gln-$rev/" -o /tmp/gln-transport.tar.gz "$rev"
python3 research/notes/CountTransport.py /tmp/gln-transport.tar.gz . 29a63b581322caecf51d5a248278ee83921fd057
```

## 出处与改动

沿用 [#16568 的迁移来源](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/16568)。源码中逐节标出的八个局部计算模块取自 [constantterm/gln 的 AbelianVarieties/EllipticCurves](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451/AbelianVarieties/EllipticCurves)，按 [Apache 2.0](../../lean/Migrated/constantterm/gln/LICENSE) 和 [NOTICE](../../lean/Migrated/constantterm/gln/NOTICE) 保留出处。选取所需计算后适配 Lean 4.36，使用独立命名空间，改用双向单射，保留剩余域基数等式，再完成素理想重索引、全局比较和任意宇宙的传递。
