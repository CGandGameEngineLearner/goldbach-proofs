/-
  Conjectures/Goldbach/TypeII/SiegelPole.lean
  ============================================
  去极点 + 圆盘界（Siegel 主链的装配件）。

  `F = ζ·G` 唯一直极点 `s = 1`、留数 `R = G 1`；本文件把
  `H = F - R/(s-1)` 在 `s = 1` 的 `0/0` 补成 `Hreg`，并给等式与圆盘界。

  关键：Mathlib 已把 `(s-1)ζ(s)` 在 1 的补全做成整函数 `riemannZeta₁`
  （`NumberTheory/Harmonic/ZetaAsymp.lean:566`：`riemannZeta₁ 1 = 1`、
  `Differentiable ℂ riemannZeta₁`），故 `Z` 不必自己啃可去奇点。
-/
import Mathlib

open DirichletCharacter

namespace SiegelPole

noncomputable section

/-! ## 1. `Z = (s−1)·ζ(s)`，在 `s = 1` 补真极限 `1` -/

/-- `Function.update` 形式的补全（任务书指定形）。 -/
def Z : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

@[simp] lemma Z_one : Z 1 = 1 := by simp [Z]

lemma Z_of_ne {s : ℂ} (hs : s ≠ 1) : Z s = (s - 1) * riemannZeta s := by
  rw [Z, Function.update_of_ne hs]

/-- `Z` 就是 Mathlib 的 `riemannZeta₁`。 -/
lemma Z_eq_riemannZeta₁ : Z = riemannZeta₁ := by
  funext s
  rcases eq_or_ne s 1 with rfl | hs
  · simp [Z]
  · rw [Z_of_ne hs, riemannZeta_eq_inv_sub_mul hs, ← mul_assoc,
      mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]

theorem differentiable_Z : Differentiable ℂ Z := by
  rw [Z_eq_riemannZeta₁]; exact differentiable_riemannZeta₁

theorem differentiableAt_Z (s : ℂ) : DifferentiableAt ℂ Z s := differentiable_Z s

/-! ## 2. `g = Z·G`、`R = G 1`、`Hreg` -/

variable {G : ℂ → ℂ}

/-- 留数侧的对象：`g 1 = R`（**不是** `0`）。 -/
def g (G : ℂ → ℂ) : ℂ → ℂ := fun s => Z s * G s

/-- 极点留数（`G` 在 `1` 的值）。 -/
def R (G : ℂ → ℂ) : ℂ := G 1

/-- `Hreg`：`(g - R)/(s-1)`，在 `s = 1` 补可去值 `deriv g 1`。 -/
def Hreg (G : ℂ → ℂ) : ℂ → ℂ :=
  Function.update (fun s => (g G s - R G) / (s - 1)) 1 (deriv (g G) 1)

lemma g_apply (s : ℂ) : g G s = Z s * G s := rfl

lemma g_apply_of_ne {s : ℂ} (hs : s ≠ 1) :
    g G s = (s - 1) * riemannZeta s * G s := by
  rw [g_apply, Z_of_ne hs]

@[simp] lemma g_one : g G 1 = R G := by simp [g_apply, R]

lemma differentiable_g (hG : Differentiable ℂ G) : Differentiable ℂ (g G) := by
  unfold g
  rw [Z_eq_riemannZeta₁]
  fun_prop

lemma Hreg_apply_of_ne {s : ℂ} (hs : s ≠ 1) :
    Hreg G s = (g G s - R G) / (s - 1) := by
  rw [Hreg, Function.update_of_ne hs]

@[simp] lemma Hreg_one : Hreg G 1 = deriv (g G) 1 := by simp [Hreg]

/-- 化成 `HasDerivAt.continuousAt_div` 认得的差商形状。 -/
lemma Hreg_eq_slope :
    Hreg G = Function.update (fun s => (g G s - g G 1) / (s - 1)) 1 (deriv (g G) 1) := by
  simp only [Hreg, ← g_one]

/-- **(c)** `Hreg` 在 `s = 1` 连续（可去值就是 `deriv g 1`）。 -/
theorem continuousAt_Hreg_one (hG : Differentiable ℂ G) : ContinuousAt (Hreg G) 1 := by
  rw [Hreg_eq_slope]
  exact (differentiable_g hG 1).hasDerivAt.continuousAt_div

/-! ## 3. `Hreg` 在 `s = 1` 的解析性（比连续更强） -/

/-- **(c')** `s ≠ 1` 处 `Hreg` 可微（差商是两可微函数之商）。 -/
theorem differentiableAt_Hreg_of_ne (hG : Differentiable ℂ G) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (Hreg G) s := by
  refine DifferentiableAt.congr_of_eventuallyEq
    (f := fun t : ℂ => (g G t - R G) / (t - 1)) (f₁ := Hreg G) ?_ ?_
  · exact (((differentiable_g hG).differentiableAt).sub_const (R G)).div
      (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hs)
  · filter_upwards [eventually_ne_nhds hs] with t ht
    rw [Hreg, Function.update_of_ne ht]

/-- **(c'')** `Hreg` 在 `s = 1` **解析**（可去奇点：开洞邻域内可微 + 该点连续）。 -/
theorem analyticAt_Hreg_one (hG : Differentiable ℂ G) : AnalyticAt ℂ (Hreg G) 1 :=
  Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (by filter_upwards [self_mem_nhdsWithin] with t ht
        exact differentiableAt_Hreg_of_ne hG ht)
    (continuousAt_Hreg_one hG)

/-- **(c''')** `Hreg` 在 `1` 处可微。 -/
theorem differentiableAt_Hreg_one (hG : Differentiable ℂ G) :
    DifferentiableAt ℂ (Hreg G) 1 := (analyticAt_Hreg_one hG).differentiableAt

/-- `Hreg` 处处连续（`s ≠ 1` 由可微，`s = 1` 由 `continuousAt_Hreg_one`）。 -/
theorem continuous_Hreg (hG : Differentiable ℂ G) : Continuous (Hreg G) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases eq_or_ne s 1 with rfl | hs
  · exact continuousAt_Hreg_one hG
  · exact (differentiableAt_Hreg_of_ne hG hs).continuousAt

/-! ## 4. **(d)** 与主对象的关系：`Hreg = ζ·G - R/(s-1)` -/

/-- **(d)** 装配真正要用的等式；`hs : s ≠ 1` 必须显式喂给 `field_simp`。 -/
theorem Hreg_eq_zeta_mul_sub (_hG : Differentiable ℂ G) {s : ℂ} (hs : s ≠ 1) :
    Hreg G s = riemannZeta s * G s - R G / (s - 1) := by
  rw [Hreg_apply_of_ne hs, g_apply_of_ne hs]
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp

/-! ## 5. **(e)** 圆盘 `‖s - 2‖ ≤ 3/2` 上的界（非构造 `∃B`）

  `Hreg` 连续 + 闭盘紧 ⇒ 像有界。**显式常数**才需要条带界：
  `-- ASSUMPTION(TODO) 由 SiegelStripBound 提供`（本文件不引、不假装证）。
-/

theorem exists_bound_disk (hG : Differentiable ℂ G) :
    ∃ B : ℝ, ∀ s : ℂ, ‖s - 2‖ ≤ 3 / 2 → ‖Hreg G s‖ ≤ B := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall (2 : ℂ) (3 / 2)).exists_isMaxOn
    ⟨2, Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 3 / 2)⟩
    (f := fun s => ‖Hreg G s‖) (continuous_Hreg hG).norm.continuousOn
  refine ⟨‖Hreg G x‖, fun s hs => hmax ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hs

/-! ## 6. 角色实例：三个**非主**特征之积（四因子支） -/

/-- 四因子支的 `G` 整函数：`χ₀、χ、χ₀χ` 皆非主（`χ₀χ ≠ 1` ⇔ `χ ≠ χ₀`）。 -/
theorem differentiable_charProduct {N : ℕ} [NeZero N]
    (χ₀ χ : DirichletCharacter ℂ N) (h₀ : χ₀ ≠ 1) (hχ : χ ≠ 1) (h : χ₀ * χ ≠ 1) :
    Differentiable ℂ (fun s => LFunction χ₀ s * LFunction χ s * LFunction (χ₀ * χ) s) :=
  ((differentiable_LFunction h₀).mul (differentiable_LFunction hχ)).mul
    (differentiable_LFunction h)

/-- 两因子支（`χ = χ₀`）的 `G := L χ₀` 也整；装配直接喂 `differentiable_LFunction h₀`。 -/
theorem differentiable_charSingle {N : ℕ} [NeZero N]
    (χ₀ : DirichletCharacter ℂ N) (h₀ : χ₀ ≠ 1) :
    Differentiable ℂ (fun s => LFunction χ₀ s) :=
  differentiable_LFunction h₀

/-- **主对象**：`F = ζ·G`（`H = F - R/(s-1)` 的 `F`，装配层命名）。 -/
def F (G : ℂ → ℂ) : ℂ → ℂ := fun s => riemannZeta s * G s

/-- **(d')** `Hreg = F - R/(s-1)`，由 (d) 一行推。 -/
theorem Hreg_eq_F_sub (_hG : Differentiable ℂ G) {s : ℂ} (hs : s ≠ 1) :
    Hreg G s = F G s - R G / (s - 1) := by
  rw [F]
  exact Hreg_eq_zeta_mul_sub _hG hs

/-- `Hreg` 处处可微（装配 Taylor 用的形态）。 -/
theorem differentiable_Hreg (hG : Differentiable ℂ G) : Differentiable ℂ (Hreg G) := by
  intro s
  rcases eq_or_ne s 1 with rfl | hs
  · exact differentiableAt_Hreg_one hG
  · exact differentiableAt_Hreg_of_ne hG hs

/-- **(e')** 装配要的解析形态：闭盘上的 `AnalyticOn`。 -/
theorem analyticOn_Hreg_closedBall (hG : Differentiable ℂ G) :
    AnalyticOn ℂ (Hreg G) (Metric.closedBall (2 : ℂ) (3 / 2)) := by
  intro s _
  have hs : AnalyticAt ℂ (Hreg G) s := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards with z
    exact differentiable_Hreg hG z
  exact hs.analyticWithinAt

end
end SiegelPole
