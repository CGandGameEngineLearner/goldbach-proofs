import ResearchSupport.DeltaGln.CtrPerron
import Mathlib.Algebra.BigOperators.Intervals

/-!
Hard truncation from two first-order Riesz integrals at adjacent integers.
The left edge uses the first derivative of the kernel difference. The right tails
use the original quadratic decay of each summand. No short-interval estimate.
-/
set_option autoImplicit false
set_option linter.style.longLine false
namespace GoldbachGL.Perron
open Complex MeasureTheory
noncomputable section

def hinge (x : ℝ) (s : ℂ) : ℂ := (x : ℂ) * ((x : ℂ) ^ s * (1 / (s * (s + 1))))
def cutoff (x : ℝ) (s : ℂ) : ℂ := hinge (x + 1) s - hinge x s

lemma hinge_alt {x : ℝ} (hx : 0 < x) (s : ℂ) :
    hinge x s = (x : ℂ) ^ (s + 1) / (s + 1) / s := by
  rw [hinge, cpow_add _ _ (by exact_mod_cast hx.ne' : (x : ℂ) ≠ 0), cpow_one]
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma hinge_diffOn {x : ℝ} (hx : 0 < x) {S : Set ℂ} (hS : ∀ s ∈ S, 0 < s.re) :
    DifferentiableOn ℂ (hinge x) S := by
  refine DifferentiableOn.const_mul (DifferentiableOn.mul ?_ ?_) _
  · exact (differentiable_id.const_cpow (.inl (by exact_mod_cast hx.ne'))).differentiableOn
  · have h1 : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) S := differentiableOn_const _
    have h2 : DifferentiableOn ℂ (fun s : ℂ => s * (s + 1)) S := by fun_prop
    have hn : ∀ s ∈ S, s * (s + 1) ≠ 0 := fun s hs => ne_zero_of_re (hS s hs)
    exact h1.div h2 hn

lemma cutoff_diffOn {x : ℝ} (hx : 0 < x) {S : Set ℂ} (hS : ∀ s ∈ S, 0 < s.re) :
    DifferentiableOn ℂ (cutoff x) S :=
  (hinge_diffOn (by positivity : 0 < x + 1) hS).sub (hinge_diffOn hx hS)

lemma norm_cutoff {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖cutoff x s‖ ≤ 3 * (x + 1) ^ s.re * (1 + |s.im|)⁻¹ := by
  have hn : s ≠ -1 := by rintro rfl; simp at hs; linarith
  have hsd : (1 + |s.im|) / 3 ≤ ‖s‖ := by linarith [re_le_norm s, abs_im_le_norm s]
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' (a := x) (b := x + 1)
    (C := (x + 1) ^ s.re / ‖s‖) (f := fun u : ℝ => (u : ℂ) ^ (s + 1) / (s + 1) / s)
    (f' := fun u : ℝ => (u : ℂ) ^ s / s) (fun u hu => by
      exact ((hasDerivAt_ofReal_cpow_const' (x := u) (by linarith [hu.1]) hn).div_const s).hasDerivWithinAt)
    (fun u hu => by
      rw [norm_div, norm_cpow_eq_rpow_re_of_pos (by linarith [hu.1])]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (by linarith [hu.1]) hu.2.le (by linarith)) (norm_nonneg _))
    (x + 1) ⟨by linarith, le_rfl⟩
  rw [add_sub_cancel_left, mul_one] at hb
  rw [cutoff, hinge_alt (by positivity : 0 < x + 1), hinge_alt hx]
  refine hb.trans ?_
  calc
    _ ≤ (x + 1) ^ s.re / ((1 + |s.im|) / 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsd
    _ = _ := by rw [div_div_eq_mul_div, div_eq_mul_inv]; ring

lemma norm_hinge {x u : ℝ} (hx : 0 < x) (hu : 1 / 2 ≤ u) (t : ℝ) :
    ‖hinge x (u + t * I)‖ ≤ 4 * x * x ^ u * (1 + t ^ 2)⁻¹ := by
  rw [hinge, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hx, norm_mul, norm_cpow_line hx]
  calc
    _ ≤ x * (x ^ u * (4 * (1 + t ^ 2)⁻¹)) := by
      gcongr
      exact norm_inv_mul_add_one_le hu t
    _ = _ := by ring

lemma integrable_hinge {b : ℕ → ℂ} {σ x : ℝ}
    (hσ : 1 / 2 ≤ σ) (hb : LSeriesSummable b σ) (hx : 0 < x) :
    Integrable fun t : ℝ => hinge x (σ + t * I) * LSeries b (σ + t * I) := by
  have h := (integrable_mul_kernel hσ hx (continuous_LSeries_line hb) (norm_LSeries_line_le hb)).const_mul (x : ℂ)
  exact h.congr (.of_forall fun t => by simp only [hinge]; ring)

lemma integral_hinge {b : ℕ → ℂ} {σ : ℝ} {y : ℕ}
    (hσ : 1 / 2 ≤ σ) (hb : LSeriesSummable b σ) (hy : 1 ≤ y) :
    ∫ t : ℝ, hinge y (σ + t * I) * LSeries b (σ + t * I) =
      2 * Real.pi * ∑ k ∈ Finset.Icc 1 y, b k * ((y : ℂ) - k) := by
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
  have hny : (y : ℂ) ≠ 0 := by exact_mod_cast hy'.ne'
  calc
    _ = ((y : ℝ) : ℂ) * ∫ t : ℝ, ((y : ℝ) : ℂ) ^ (σ + t * I : ℂ) *
        LSeries b (σ + t * I) * (1 / ((σ + t * I) * (σ + t * I + 1))) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun t => by simp only [hinge]; ring)
    _ = _ := by
      rw [integral_LSeries_kernel hσ hb hy', Nat.floor_natCast, ofReal_natCast,
        mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp

lemma integrable_cutoff {b : ℕ → ℂ} {σ x : ℝ}
    (hσ : 1 / 2 ≤ σ) (hb : LSeriesSummable b σ) (hx : 0 < x) :
    Integrable fun t : ℝ => cutoff x (σ + t * I) * LSeries b (σ + t * I) := by
  simp only [cutoff, sub_mul]
  exact (integrable_hinge hσ hb (by positivity : 0 < x + 1)).sub (integrable_hinge hσ hb hx)

/-- Exact hard cutoff, including the right endpoint. -/
theorem integral_cutoff {b : ℕ → ℂ} {σ : ℝ} {y : ℕ}
    (hσ : 1 / 2 ≤ σ) (hb : LSeriesSummable b σ) (hy : 1 ≤ y) :
    ∫ t : ℝ, cutoff y (σ + t * I) * LSeries b (σ + t * I) =
      2 * Real.pi * ∑ k ∈ Finset.Icc 1 y, b k := by
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
  simp only [cutoff, sub_mul, ← Nat.cast_succ]
  rw [integral_sub (integrable_hinge hσ hb (by positivity : 0 < ((y+1 : ℕ) : ℝ)))
        (integrable_hinge hσ hb hy'),
      integral_hinge hσ hb (by omega : 1 ≤ y + 1), integral_hinge hσ hb hy,
      ← mul_sub, Finset.sum_Icc_succ_top (by omega), sub_self, mul_zero, add_zero,
      ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

end
end GoldbachGL.Perron
