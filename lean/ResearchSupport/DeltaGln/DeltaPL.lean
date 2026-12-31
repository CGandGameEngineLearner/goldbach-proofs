import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Propagate polynomial growth of the standard L-function across a fixed strip.
The exponent in the auxiliary polynomial is exactly the degree D. -/
set_option autoImplicit false
noncomputable section
open Complex Filter Set Asymptotics
open scoped Filter
namespace GoldbachGL

def VerticalGrowth (F : ℂ → ℂ) : Prop :=
  ∃ c < Real.pi / ((3/2:ℝ) - (-1/2)), ∃ B : ℝ,
    F =O[comap (abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo (-1/2) (3/2))]
      fun z => Real.exp (B * Real.exp (c * |z.im|))

theorem le_norm_shift {z : ℂ} (hz : -1/2 ≤ z.re) : 1 ≤ ‖z + 2‖ := by
  have h : (z+2).re = z.re + 2 := by simp
  exact le_trans (by linarith : 1 ≤ (z+2).re) (re_le_norm _)

theorem VerticalGrowth.divide {F : ℂ → ℂ} (hg : VerticalGrowth F) (D : ℕ) :
    VerticalGrowth (fun z => F z / (z+2)^D) := by
  obtain ⟨c,hc,B,hO⟩ := hg
  refine ⟨c,hc,B,IsBigO.trans ?_ hO⟩
  apply IsBigO.of_bound 1
  rw [Filter.eventually_inf_principal]
  refine Filter.Eventually.of_forall fun z hz => ?_
  rw [norm_div, norm_pow, one_mul]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ (le_norm_shift hz.1.le))

theorem vertical_polynomial {F : ℂ → ℂ} {D : ℕ} {A : ℝ}
    (hf : Differentiable ℂ F) (hg : VerticalGrowth F)
    (hl : ∀ z : ℂ, z.re = -1/2 → ‖F z‖ ≤ A * ‖z+2‖^D)
    (hr : ∀ z : ℂ, z.re = 3/2 → ‖F z‖ ≤ A * ‖z+2‖^D)
    {s : ℂ} (hs : -1/2 ≤ s.re) (hs' : s.re ≤ 3/2) :
    ‖F s‖ ≤ A * ‖s+2‖^D := by
  have hp (z : ℂ) (hz : -1/2 ≤ z.re) : 0 < ‖z+2‖^D :=
    pow_pos (zero_lt_one.trans_le (le_norm_shift hz)) D
  let g := fun z : ℂ => F z / (z+2)^D
  have hd : DiffContOnCl ℂ g (re ⁻¹' Ioo (-1/2) (3/2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_preimage_re, closure_Ioo (by norm_num : (-1/2:ℝ) ≠ 3/2)]
    apply hf.differentiableOn.div (by fun_prop)
    intro z hz
    exact pow_ne_zero D (norm_pos_iff.mp (zero_lt_one.trans_le (le_norm_shift hz.1)))
  have hl' (z : ℂ) (hz : z.re = -1/2) : ‖g z‖ ≤ A := by
    rw [show g z = F z / (z+2)^D from rfl, norm_div, norm_pow, div_le_iff₀ (hp z hz.ge)]
    exact hl z hz
  have hr' (z : ℂ) (hz : z.re = 3/2) : ‖g z‖ ≤ A := by
    rw [show g z = F z / (z+2)^D from rfl, norm_div, norm_pow, div_le_iff₀ (hp z (by linarith))]
    exact hr z hz
  have h := PhragmenLindelof.vertical_strip hd (hg.divide D) hl' hr' hs hs'
  rw [show g s = F s / (s+2)^D from rfl, norm_div, norm_pow, div_le_iff₀ (hp s hs)] at h
  exact h

theorem from_boundaries {F : ℂ → ℂ} {D : ℕ} {d : ℝ} (hd : 1 ≤ d)
    (hf : Differentiable ℂ F) (hg : VerticalGrowth F)
    (hl : ∀ z : ℂ, z.re = -1/2 →
      ‖F z‖ ≤ Real.exp (8 * D) * (d * (12 * D + |z.im| + 1))^D)
    (hr : ∀ z : ℂ, 3/2 ≤ z.re → ‖F z‖ ≤ Real.exp (8 * D))
    {s : ℂ} (hs : -1/2 ≤ s.re) :
    ‖F s‖ ≤ Real.exp (8 * D) * (d * (12 * D + 2) * ‖s+2‖)^D := by
  have hd' : 0 < d := by linarith
  have right (z : ℂ) (hz : 3/2 ≤ z.re) :
      ‖F z‖ ≤ Real.exp (8 * D) * (d * (12 * D + 2) * ‖z+2‖)^D := by
    refine (hr _ hz).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ?_))
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hd (by linarith [Nat.cast_nonneg (α:=ℝ) D]))
      (le_norm_shift (by linarith))
  rcases le_total (3/2:ℝ) s.re with h|h
  · exact right _ h
  rw [mul_pow (d * _), ← mul_assoc]
  apply vertical_polynomial hf hg _ _ hs h
  · intro z hz
    rw [mul_assoc, ← mul_pow]
    have h₁ := le_norm_shift hz.ge
    have h₂ : |z.im| ≤ ‖z+2‖ := by simpa using abs_im_le_norm (z+2)
    have h₃ : 12*(D:ℝ) + |z.im| + 1 ≤ (12 * D + 2) * ‖z+2‖ := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) D]
    refine (hl z hz).trans ?_
    rw [mul_assoc d]
    gcongr
  · intro z hz
    rw [mul_assoc, ← mul_pow]
    exact right z hz.ge

end GoldbachGL
