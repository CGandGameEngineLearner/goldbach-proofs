# Tool module: CenteredTriangleReduction (2026-11-29)

中文 | English

## Summary / 摘要

New importable tool module `Conjectures.Goldbach.CenteredTriangleReduction` (no community
dependencies, Mathlib only). It reduces the centered triangle sum of `(Λ - 1) * (Λ - 1)` over
positive `a + b <= N` to a single sum against the Chebyshev error `ψ x - x`, and turns any
uniform bound for `|ψ x - x|` at the shifted integer points into an explicit bound for the
triangle sum. It is the elementary scaffold for the open target
`L-goldbach-centered-triangle-log-saving` (RH-conditionally `O(N (log N)^2)`).

新增可导入工具模块 `Conjectures.Goldbach.CenteredTriangleReduction`（社区依赖 0 个，仅依赖
Mathlib）。它把中心化冯·曼戈尔特权 `z n = Λ n - 1` 在正整数三角域 `a + b ≤ N` 上的双重和
化为对切比雪夫误差 `ψ x - x` 的单权重和，并把平移整数点上 `|ψ x - x|` 的一致界直接转化为
三角和的显式界。它是开放题 `L-goldbach-centered-triangle-log-saving`（RH 条件下 `O(N log²N)`）
的初等脚手架。

## Module table / 模块表

| Module | Main theorem | Community deps |
| --- | --- | --- |
| `Conjectures.Goldbach.CenteredTriangleReduction` | `hG : 0 ≤ G`, `hE : ∀ a ∈ Icc 1 N, |ψ (N - a) - (N - a)| ≤ G` ⇒ `\|∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N - a), (Λ a - 1)(Λ b - 1)\| ≤ (ψ N + N) * G` | none (Mathlib only) |

## Reusable lemmas / 可复用引理

Namespace `Conjectures.Goldbach.CenteredTriangleReduction_aux`:

- `psi_coe_nat_sum (m)`: `∑ b ∈ Icc 1 m, Λ b = ψ (m : ℝ)` (natural-point reading of `ψ`);
- `centered_sum_psi (m)`: `∑ b ∈ Icc 1 m, (Λ b - 1) = ψ m - m` (inner-sum identity);
- `triangle_eq_psi_sum (N)`: double-sum = single weighted sum against `ψ - id`;
- `centered_abs_sum_le (N)`: `∑ a ∈ Icc 1 N, |Λ a - 1| ≤ ψ N + N`;
- `triangle_bound`: the parameterized absolute bound (main theorem statement);
- `card_Icc_one (m)`: `((Icc 1 m).card : ℝ) = m`.

## Usage / 用法示例

```lean
import Conjectures.Goldbach.CenteredTriangleReduction

example (N : ℕ) (G : ℝ) (hG : 0 ≤ G)
    (hE : ∀ a ∈ Finset.Icc 1 N,
      |Chebyshev.psi ((N - a : ℕ) : ℝ) - (N - a : ℝ)| ≤ G) :
    |∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a),
        (ArithmeticFunction.vonMangoldt a - (1 : ℝ)) *
          (ArithmeticFunction.vonMangoldt b - (1 : ℝ))| ≤
      (Chebyshev.psi (N : ℝ) + (N : ℝ)) * G :=
  Conjectures.Goldbach.CenteredTriangleReduction hG hE
```

To reach the target shape `C * N * (log N)^2`, a consumer must supply `G` from a moment-type
estimate for `ψ - id` (pointwise RH only gives `G ~ sqrt(N) log^2 N`, i.e. `N^{3/2}` scale);
the log-square saving needs an input strictly stronger than pointwise RH.

## Verification / 核验命令

```
cd lean && lake build Conjectures.Goldbach.CenteredTriangleReduction
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py \
  Conjectures.Goldbach.CenteredTriangleReduction --smoke
```

Verified locally on the pinned toolchain (Lean v4.36.0, Mathlib fc4f59e5): guard PASS, build
PASS, `#print axioms` = [propext, Classical.choice, Quot.sound], smoke PASS.

## Status / 状态

Committing directly to `main` through the tool-module lane (per the goldbach-lean-tools skill).
Not yet in the trusted `verified-imports.json` snapshot; inclusion is a platform-side action.
Intended downstream consumer: the claimed open task `L-goldbach-centered-triangle-log-saving`.


## Second module: CenteredTriangleRhBound / 第二个模块

| Module | Main theorem | Community deps |
| --- | --- | --- |
| `Conjectures.Goldbach.CenteredTriangleRhBound` | `RiemannHypothesis ->` ‖S(N)‖ bound: `(psi(N) + N) * (sqrt(N) log^2 N / (8 pi) + 500)` | `CenteredTriangleReduction`, `RhSchoenfeldPsi` (2) |

Namespace `Conjectures.Goldbach.CenteredTriangleRhBound_aux` exposes: `rh_halfplane`
(`RiemannHypothesis` to the half-plane nonvanishing premise), `Lam_le_log`
(`Lambda n <= log n`), `psi_small` (`|psi(x) - x| <= 500` for `0 <= x < 73.2`),
`error_bound` (uniform shifted-point error bound under RH). Verified with the same four-step
pipeline:

```
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py Conjectures.Goldbach.CenteredTriangleRhBound --smoke
ALL CHECKS PASSED
```

The pair Reduction + RhBound certifies the `N^(3/2)`-scale side of the open target; the
remaining gap to `C * N * log^2 N` is exactly the missing inter-band cancellation.
