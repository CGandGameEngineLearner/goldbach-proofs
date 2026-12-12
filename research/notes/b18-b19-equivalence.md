# B18 与 B19 的等价性

[独立 Lean 证明](../reference-proofs/B18Equivalence.lean)的入口是 `GoldbachExpDiscrepancy.b18_iff_b19`。它给出两个任务之间的双向归约。任一方向的使用都需要另一端的证明，这里没有给出 B18 或 B19 的无条件解答。

| 任务 | 命题 |
| --- | --- |
| `L-goldbach-oai-dec12-b18-exists-derivation-discrepancy-eq` | 对每个加性映射 $f:\mathbb C\to\mathbb C$，存在一个 $\mathbb Q$-导子 $\delta$，使所有 $z$ 同时满足 $\delta(z)-\delta(\exp z)/\exp z=f(z)$。 |
| `L-goldbach-oai-dec12-b19-schanuel` | 对任意 $n$ 个在 $\mathbb Q$ 上线性无关的复数 $z_i$，由所有 $z_i$ 和 $\exp z_i$ 在 $\mathbb Q$ 上生成的域的超越次数至少为 $n$。 |

## 两个方向

中间命题 `FiniteInterpolation` 在任意有限的有理线性无关族上给定任意复数值，要求存在同一个导子在该族上实现所有给定的偏差。

* **B18 推出 B19**。将指定的有限族取值延拓为有理线性映射，再应用 B18，得到 `finite_of_global`。把偏差映射的满射性转移到由该族及其指数生成的域上。这个域的导子空间维数等于其超越次数，因而至少为 $n$。见 `Ax.trdeg_of_full_range` 和 `schanuel_of_finite`。
* **B19 推出 B18**。在有限族的有理张成空间中加入 $2\pi i$，以它为基中的指定元素，对维数归纳。若插值失败，`fill` 把低维归纳假设转化为 `Primitive` 的补空间条件。`Primitive.injective` 和 `Primitive.finrank` 迫使生成域的超越次数比基的元素个数少一，与 B19 矛盾。见 `not_primitive`、`achieve` 和 `finite_of_schanuel`。

从有限族过渡到全局时，`global_of_finite` 选取 $\mathbb C$ 的一组有理基。有限插值保证这组基对应的 Kähler 微分 $dz-(\exp z)^{-1}d(\exp z)$ 在 $\mathbb C$ 上线性无关。将指定取值延拓为微分模上的复线性泛函，再经泛性质得到一个在整个 $\mathbb C$ 上满足等式的导子。

## 独立复验

该文件仅导入 Mathlib。部分辅助声明与已有移植同名，请单独编译。用仓库锁定的 Lean `4.36.0` 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，在依赖已就绪的仓库根目录运行

```sh
cd lean
{
  cat ../research/reference-proofs/B18Equivalence.lean
  printf '\n#print axioms GoldbachExpDiscrepancy.b18_iff_b19\n'
} | lake env lean --stdin -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxHeartbeats=1500000 --tstack=131072
```

本地复验中，`#print axioms` 只列出 `propext`、`Classical.choice` 和 `Quot.sound`。保留 B19 原文中的 `hz` 参数名会产生一条未使用名称的提示，线性无关假设仍在声明中。

## 来源与使用范围

证明改编自 OpenAI/math 的 [Discrepancy](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/Discrepancy.lean)、[Reduction](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/Reduction.lean) 和 [Ax](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/Ax)，沿用本仓库的 [B11](../../lean/Conjectures/Goldbach/OaiDec12B11HoffmanAlgebraicindependentPiOddzeta) 与 [B12](../../lean/Conjectures/Goldbach/OaiDec12B12AlgebraicindependentLogarithms) 的部分域论和级数引理，遵循 [Apache 2.0](../../LICENSE)。这里直接用 B19 的维数下界排除归纳中的反例，并把两个方向写在同一个定理中。

建议在研究路线中记录这条等价关系。后续若一端获得独立证明，可用相应方向推导另一端。任务目录和依赖图保持不变，以免循环引用。
