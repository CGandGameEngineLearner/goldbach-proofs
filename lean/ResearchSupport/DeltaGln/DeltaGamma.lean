import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The left edge of the strip follows from the functional equation on the
line Re s = -1/2. There the reflected gamma arguments differ by exactly two
after conjugation. Inverse gamma handles shifts equal to 1/2 at height zero. -/
set_option autoImplicit false
noncomputable section
open Finset Complex
open scoped Real ComplexConjugate
namespace GoldbachGL.DeltaGamma

variable {D : ℕ} {d : ℝ} {μ : Fin D → ℝ} {Ξ Ξ' : ℂ → ℂ} {η s : ℂ}

/-- The inverse archimedean factor after splitting complex gamma factors. -/
def arch (μ : Fin D → ℝ) (s : ℂ) : ℂ := ∏ j, (Gammaℝ (s + μ j))⁻¹

/-- Remove the gamma factors from the completion without conductor power. -/
def strip (Ξ : ℂ → ℂ) (μ : Fin D → ℝ) (s : ℂ) : ℂ := Ξ s * arch μ s

theorem arch_differentiable (μ : Fin D → ℝ) : Differentiable ℂ (arch μ) := by
  unfold arch
  exact Differentiable.fun_finsetProd fun j _ =>
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const (μ j : ℂ))

theorem strip_differentiable (hΞ : Differentiable ℂ Ξ) (μ : Fin D → ℝ) :
    Differentiable ℂ (strip Ξ μ) := hΞ.mul (arch_differentiable μ)

theorem arch_ne_zero (hμ : ∀ j, 0 ≤ μ j) (hs : 0 < s.re) : arch μ s ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j _
  refine inv_ne_zero (Gammaℝ_ne_zero_of_re_pos ?_)
  rw [add_re, ofReal_re]
  exact add_pos_of_pos_of_nonneg hs (hμ j)

theorem strip_ne_zero (hμ : ∀ j, 0 ≤ μ j)
    (hz : ∀ z : ℂ, Ξ z = 0 → z.re = 1/2) (hs : 1/2 < s.re) :
    strip Ξ μ s ≠ 0 :=
  mul_ne_zero (fun h => hs.ne (hz s h).symm) (arch_ne_zero hμ (by linarith))

-- Adapted from constantterm/gln, commit 9924a353, Apache-2.0.
-- ForMathlib/Analysis/SpecialFunctions/GammaBounds.lean, lines 258–264.
theorem inv_gamma_add_two (z : ℂ) :
    (Gammaℝ z)⁻¹ = z * ((Gammaℝ (z + 2))⁻¹ / (2 * π)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Gammaℝ_def]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Gammaℝ_add_two hz]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

theorem left_ratio (hs : s.re = -1/2) (u : ℝ) :
    ‖(Gammaℝ (s + u))⁻¹‖ =
      ‖s + u‖ * (‖(Gammaℝ (1 - s + u))⁻¹‖ / (2 * π)) := by
  have he : s + u + 2 = conj (1 - s + u) := by
    apply Complex.ext <;> simp
    linarith
  rw [inv_gamma_add_two, he, Gammaℝ_conj, norm_mul, norm_div, norm_inv,
    norm_conj, norm_inv, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]

theorem left_factor_le (hs : s.re = -1/2) {u : ℝ} (hu : 0 ≤ u)
    (hU : u ≤ 12 * D) :
    ‖(Gammaℝ (s + u))⁻¹‖ ≤ (12 * D + |s.im| + 1) * ‖(Gammaℝ (1 - s + u))⁻¹‖ := by
  have h : ‖s + u‖ ≤ 12 * D + |s.im| + 1 := by
    refine (norm_add_le ..).trans ?_
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hu]
    have h₁ := norm_le_abs_re_add_abs_im s
    rw [hs] at h₁
    norm_num at h₁
    linarith
  rw [left_ratio hs u]
  exact mul_le_mul h (div_le_self (norm_nonneg _) (by linarith [Real.two_le_pi]))
    (by positivity) (by positivity)

theorem arch_left_le (hμ : ∀ j, 0 ≤ μ j ∧ μ j ≤ 12 * D) (hs : s.re = -1/2) :
    ‖arch μ s‖ ≤ (12 * D + |s.im| + 1)^D * ‖arch μ (1-s)‖ := by
  unfold arch
  rw [norm_prod, norm_prod]
  calc
    _ ≤ ∏ j, ((12:ℝ)*D + |s.im| + 1) * ‖(Gammaℝ (1 - s + μ j))⁻¹‖ :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ =>
        left_factor_le hs (hμ j).1 (hμ j).2)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

theorem conductor_norm (D : ℕ) (hd : 0 < d) (hs : s.re = -1/2) :
    ‖((d^D : ℝ) : ℂ) ^ (1/2 - s)‖ = d^D := by
  have hr : ((1:ℂ)/2 - s).re = 1 := by
    rw [sub_re, div_ofNat_re, one_re, hs]
    norm_num
  rw [norm_cpow_eq_rpow_re_of_pos (pow_pos hd D), hr, Real.rpow_one]

theorem left_bound (hd : 0 < d) (hμ : ∀ j, 0 ≤ μ j ∧ μ j ≤ 12 * D)
    (hη : ‖η‖ = 1)
    (hfe : ∀ z, Ξ z = η * (((d^D : ℝ) : ℂ) ^ (1/2 - z)) * Ξ' (1-z))
    (hdual : ∀ z : ℂ, z.re = 3/2 → ‖strip Ξ' μ z‖ ≤ Real.exp (8 * D))
    (hs : s.re = -1/2) :
    ‖strip Ξ μ s‖ ≤ Real.exp (8 * D) * (d * (12 * D + |s.im| + 1))^D := by
  have hz : (1 - s).re = 3/2 := by rw [sub_re, one_re, hs]; norm_num
  rw [strip, hfe, norm_mul, norm_mul, norm_mul, hη, one_mul, conductor_norm D hd hs]
  calc
    _ ≤ d^D * ‖Ξ' (1-s)‖ * ((12 * D + |s.im| + 1)^D * ‖arch μ (1-s)‖) :=
      mul_le_mul_of_nonneg_left (arch_left_le hμ hs) (by positivity)
    _ = ‖strip Ξ' μ (1-s)‖ * (d * (12 * D + |s.im| + 1))^D := by
      rw [strip, norm_mul, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hdual _ hz) (by positivity)

end GoldbachGL.DeltaGamma
