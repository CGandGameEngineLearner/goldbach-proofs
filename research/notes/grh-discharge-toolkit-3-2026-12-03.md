# GRH-discharge toolkit (third batch) — Linnik weighted lower bound and smoothed explicit formula

**模块 / Modules:**
- `Conjectures.Goldbach.LinnikElevenWeightedLower`
- `Conjectures.Goldbach.GmSmoothedExplicitFormulaUnconditional`

**文件 / Files:** `lean/Conjectures/Goldbach/{LinnikElevenWeightedLower,GmSmoothedExplicitFormulaUnconditional}.lean`
**状态 / Status:** 本地四步核验（守卫 / 构建 / 公理 / import 冒烟）通过；随 PR 提交。

## 中文

### 这两个模块做什么

两个已核验模块的主定理都以半平面 GRH 作为假设；`Main` 无条件证明了它
（`LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf`），故可直接代入。

| 消去假设的模块 | 条件型来源 | 无条件结论要点 |
|---|---|---|
| `LinnikElevenWeightedLower` | `LinnikElevenWeightedLowerGrh`（15.8 KB） | 对 `N > (2¹²−2)·2⁶¹ + 4·10¹⁸` 的偶数 `N`，存在权重系数 `c`，使 11 幂光滑计数加权和 `W` 大于误差项 `U`（Linnik 型主弧下界） |
| `GmSmoothedExplicitFormulaUnconditional` | `GmSmoothedExplicitFormula`（375 KB） | 本原特征 `χ mod q`（`q ≥ 2`）的加窗显式公式：带 `Z`（临界带内 `\|im\| ≤ T` 的零点集）与核 `M`，给出 `Σ Λ(n)Φ(log(n/x))χ(n)` 的零点展开式子 |

### 依赖与核验

- 依赖：`Main`、`Mathlib`、对应条件型模块（社区依赖闭包：`GmSmoothedExplicitFormulaUnconditional` 约 9，`LinnikElevenWeightedLower` 含较大机器证明模块）。
- 公理：仅 `[propext, Classical.choice, Quot.sound]`。
- 核验命令：

```sh
cd lean && lake build Conjectures.Goldbach.LinnikElevenWeightedLower \
  Conjectures.Goldbach.GmSmoothedExplicitFormulaUnconditional
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.LinnikElevenWeightedLower --smoke
```

### 说明

- 两个模块都不引入新数学，只消去 GRH 假设。
- `LinnikElevenWeightedLower` 的 `∃c` 是原定理自带的权重自由度，本模块未改动其量词结构。
- 模块正文由程序化提取原定理语句并去掉首个假设生成，保证与源定理**逐字一致**。

## English

Both conditional sources take the half-plane form of GRH as hypothesis; `Main` proves it
unconditionally (`LFunction_ne_zero_of_half_lt_re`), so the corollaries are immediate
applications.

- `LinnikElevenWeightedLower`: for even `N > (2^12 - 2) * 2^61 + 4 * 10^18` there are weights
  `c` for which the weighted 11-power smooth count exceeds the error term (Linnik major-arc
  lower bound).
- `GmSmoothedExplicitFormulaUnconditional`: the windowed explicit formula for primitive
  characters `χ mod q` (`q >= 2`), expressing `Σ Λ(n) Φ(log(n/x)) χ(n)` through the zeros in
  the strip.

No new mathematics: only the GRH hypothesis is removed. The theorem statements were generated
programmatically from the conditional sources so that they are literally the same type with the
hypothesis dropped.
