# `Conjectures.Goldbach.QuarticWindowQuantitative`（工具模块说明 / tool module note）

日期：2026-12-02。工具模块审核申请：Discussion #7304。
状态：已发布到 fork 分支 `tool/quartic-window-modules`（commit
`5bcd96ed2e6f1d16f15374d1f11e435305035c41`），等待维护者审核与受信模块登记；
本说明随工具模块 PR 一并提交。

## 模块

- 模块名：`Conjectures.Goldbach.QuarticWindowQuantitative`
- 文件：`lean/Conjectures/Goldbach/QuarticWindowQuantitative.lean`（1332 行）
- 依赖：`Conjectures.Goldbach.QuarticEighthMomentRestricted`（+ Mathlib）
- 社区依赖（直接 + 间接，含自身）：5 个（≤ 16）
- 公理：`#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`
- 静态守卫：通过（同受限模块的要求与检查方式；< 2 MiB）

## 主定理

```lean
theorem Conjectures.Goldbach.QuarticWindowQuantitative
    (P : Polynomial ℤ) (hP : P.natDegree = 4) (h4 : P.coeff 4 ≠ 0)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (A : Finset ℕ), 2 ≤ M → A ⊆ Finset.Icc 1 M →
      ∀ (X H : ℕ), A ⊆ Finset.Icc X (X + H) →
      Quartic8.thresholdSq P * (H + 1) ^ 2 ≤ X →
      QuarticWindowResearch.eighthMoment P A
        ≤ C * (M : ℝ) ^ eps * (A.card : ℝ) ^ 4 *
            (1 + ((H : ℝ) + 1) ^ 3 / (X : ℝ))
```

即 H² 定量短窗口八阶矩界 `E₈ ≤ C M^ε |A|⁴ (1+(H+1)³/X)`
（`X ≥ 100·S_P·(H+1)²`，`S_P = Σ|a_j|+1`）。

## 可复用内容（公开）

- `Quartic8.first_moment_eq_of_sq`：`X ≥ 100S_P(H+1)²` ⇒ 碰撞偏移
  `Δ₁ = 0`（一阶幂和相等）；
- `Quartic8H2.window_moment_quantitative`：整数形式 `X·|Δ₂| ≤ 24·S_P·(H+1)³`；
- `Quartic8H2.even_moment_two_sub`：`Δ₁=0` 时 `Δ₂` 必为偶数；
- `Quartic8H2.raw_moment_two_diff_eq_offset`：偏移与原始幂和差的一致性；
- `Quartic8H3.second_moment_eq_of_cube`、
  `Quartic8H3.H3_window_bound`：`X ≥ 100S_P(H+1)³` ⇒
  `E₈ ≤ C M^ε|A|⁴`（直接证明）；
- `Quartic8H2.H2_window_bound`：H² 主定理（内部形式）；
- `Quartic8H2.H3_window_bound_from_H2`：由 H² 定理推出 H³ 版本（常数 ×2）；
- `Quartic8H2.targetFiber_card_bound`：固定目标纤维
  `F(r₁,r₂,q) ≤ C(P,ε)M^ε`（常数与 `r₁,r₂,q,A,M` 无关）；
- `Quartic8.product_identity_general`：广义整数乘积恒等式
  （`Δ₁=0` 情形，与 `2(F_x−F_y)=e₂(x)²−e₂(y)²` 等价）。

## 方法概要

窗口内逐阶剥离幂和差：`Δ₁=0`；对 `Δ₂` 用
`B₂Δ₂ = −(B₃Δ₃+B₄Δ₄)`、`|B₂| ≥ X²` 得 `X|Δ₂| ≤ 24S_PK³`（`K=H+1`）。
按 `Δ₂ ∈ [−E,E]` 的 `2E+1` 个粗类别分类（`E=⌈24S_PK³/X⌉`；奇偶性另有定理，
主定理未用其缩减类别），每类用固定目标纤维统一界求和，并由
`2E+1 ≤ (48S_P+3)(1+K³/X)` 吸收常数。

## 用法

```lean
import Conjectures.Goldbach.QuarticWindowQuantitative
```

适合复用：窗口剥离引理、定量二阶矩估计、固定目标纤维界，以及
`product_identity_general`（第二类碰撞的代数工具，但不解决其总体计数）。

## 验证命令

```bash
cd lean
lake build Conjectures.Goldbach.QuarticWindowQuantitative
python ../.agents/skills/goldbach-lean-tools/scripts/verify_tool.py \
  Conjectures.Goldbach.QuarticWindowQuantitative --smoke
```

## 文献与重复研究

- H⁴ 短区间结果已由 `Task26b9405310c4ec0b408157f6` 给出（常数 256）；
  本模块把条件指数降到 H³（干净界）与 H²（带 `(1+(H+1)³/X)` 因子）。
- 未在项目讨论（#5542、#6991 等）与已验证模块中发现 H²/H³ 定量定理或
  固定目标纤维统一界的既有形式化；不主张文献原创性。
- 完整冻结命题（任意支撑、无窗口）**未解决**；本模块的 H² 因子
  `(1+(H+1)³/X)` 在 `K³ ≫ X` 时造成损失，不能推出冻结命题。
