# GRH-discharge toolkit — three hypothesis-free corollaries

**模块 / Modules:**
- `Conjectures.Goldbach.GrhProgressionErrorUnconditional`
- `Conjectures.Goldbach.ShortIntervalFourFifths`
- `Conjectures.Goldbach.RhSchoenfeldPsiUnconditional`

**文件 / Files:** `lean/Conjectures/Goldbach/{GrhProgressionErrorUnconditional,ShortIntervalFourFifths,RhSchoenfeldPsiUnconditional}.lean`
**状态 / Status:** 本地四步核验（守卫 / 构建 / 公理 / import 冒烟）通过；随 PR 提交，等待维护者审阅。

## 中文

### 这三个模块做什么

仓库的 `Main` 无条件证明了五个核心命题：Riemann 假设（`riemannHypothesis`）、
ζ 零点实部（`riemannZeta_eq_zero_re`）、GRH 半平面形式（`LFunction_ne_zero_of_half_lt_re`）、
GRH 零点实部（`LFunction_eq_zero_re`）、本原特征形式（`LFunction_eq_zero_re_of_isPrimitive`）。

许多已核验模块在陈述里仍把这些命题作为**前提**，因为它们写成时以「条件于 GRH」的形式入库。
本批模块把三个常用前提消去：

| 模块 | 消去的前提 | 得到的无条件结论 |
|---|---|---|
| `GrhProgressionErrorUnconditional` | 带内 L-函数零点实部 = 1/2 | `∃C>0, ∀q a X (q>0, (a,q)=1, 2≤X): |ψ(X;q,a) − X/φ(q)| ≤ C·√X·log²(2qX)` |
| `ShortIntervalFourFifths` | GRH 半平面形式 | 对 `4·10¹⁸ ≤ X ≤ 10⁴⁴`，存在偶数 `n ∈ [X, X + (4/5)log²X]` 是两素数之和 |
| `RhSchoenfeldPsiUnconditional` | `∀s, 1/2 < re s → s ≠ 1 → ζ s ≠ 0` | 对 `x ≥ 73.2`：`|Σ_{n≤x} Λ n − x| ≤ √x·log²x/(8π)` |

### 可复用的辅助引理

- `GrhProgressionErrorUnconditional_aux.zerosOnLine`：以 `0 < re s < 1` 形式打包的零点实部输入。
- `RhSchoenfeldPsiUnconditional_aux.zetaNonvanishing`：ζ 在 `re s > 1/2` 的非平凡非零点处的非零性。

（`ShortIntervalFourFifths` 直接使用 `Main.LFunction_ne_zero_of_half_lt_re`，无需额外引理。）

### 依赖与核验

- 依赖：`Main`、`Mathlib`，以及各自已有的条件型模块
  （`GrhProgressionError` / `ShortIntervalFourFifthsGrh` / `RhSchoenfeldPsi`）。
- 公理：仅 `[propext, Classical.choice, Quot.sound]`。
- 核验命令：

```sh
cd lean && lake build Conjectures.Goldbach.GrhProgressionErrorUnconditional \
  Conjectures.Goldbach.ShortIntervalFourFifths Conjectures.Goldbach.RhSchoenfeldPsiUnconditional
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.GrhProgressionErrorUnconditional --smoke
```

### 数学范围

三个模块都**不引入新数学**，只是消去假设；它们不独立减弱任何公开命题。
`ShortIntervalFourFifths` 的区间 `[4·10¹⁸, 10⁴⁴]` 仍受原模块的显式常数限制。

## English

### What these modules do

The repository's `Main` proves five core statements unconditionally: the Riemann Hypothesis
(`riemannHypothesis`), real parts of zeta zeros (`riemannZeta_eq_zero_re`), the half-plane
form of GRH (`LFunction_ne_zero_of_half_lt_re`), real parts of Dirichlet L zeros
(`LFunction_eq_zero_re`), and the primitive-character form
(`LFunction_eq_zero_re_of_isPrimitive`).

Several verified modules still carry those statements as hypotheses because they were
proved in conditional form. This batch discharges three commonly used hypotheses:

| Module | Hypothesis removed | Unconditional conclusion |
|---|---|---|
| `GrhProgressionErrorUnconditional` | strip zeros have real part 1/2 | `∃C>0, ∀q a X (q>0, (a,q)=1, 2≤X): |ψ(X;q,a) − X/φ(q)| ≤ C·√X·log²(2qX)` |
| `ShortIntervalFourFifths` | GRH half-plane form | for `4·10¹⁸ ≤ X ≤ 10⁴⁴` some even `n ∈ [X, X + (4/5)log²X]` is a sum of two primes |
| `RhSchoenfeldPsiUnconditional` | `∀s, 1/2 < re s → s ≠ 1 → ζ s ≠ 0` | for `x ≥ 73.2`: `|Σ_{n≤x} Λ n − x| ≤ √x·log²x/(8π)` |

### Reusable auxiliary lemmas

- `GrhProgressionErrorUnconditional_aux.zerosOnLine` packages the zero-real-part input in the
  `0 < re s < 1` form.
- `RhSchoenfeldPsiUnconditional_aux.zetaNonvanishing` gives zeta nonvanishing strictly right of
  the critical line.

### Scope

No new mathematics. The modules only remove hypotheses; they do not weaken any published
statement on their own. The range `[4·10¹⁸, 10⁴⁴]` of `ShortIntervalFourFifths` remains as
fixed by the original conditional module.
