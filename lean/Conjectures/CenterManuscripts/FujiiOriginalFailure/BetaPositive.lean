import Conjectures.CenterManuscripts.FujiiOriginalFailure.ZeroResidues
import Conjectures.CenterManuscripts.FujiiOriginalFailure.Growth

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex MeasureTheory Set
open LeanLab.PNTPort.DirichletZF (A LFunction_eq_integral measurable_A)
namespace Fujii

private lemma chi4_sum_Icc (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, chi4 (k : ZMod 4) = (if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    change _ + ((ZMod.χ₄ ((n + 1 : ℕ) : ZMod 4) : ℤ) : ℂ) = _
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> norm_num <;> omega

private lemma beta_A_eq (t : ℝ) : A chi4 t =
    (if ⌊t⌋₊ % 4 = 1 ∨ ⌊t⌋₊ % 4 = 2 then (1 : ℂ) else 0) := chi4_sum_Icc _


theorem beta_re_pos_of_real_pos {σ : ℝ} (hσ : 0 < σ) : 0 < (chi4.LFunction (σ : ℂ)).re := by
  let density (t : ℝ) : ℝ := (A chi4 t).re * t ^ (-(σ+1))
  have hp {t : ℝ} (ht : 1 < t) : 0 ≤ density t := by
    dsimp [density]
    rw [beta_A_eq]
    split_ifs <;> simp [Real.rpow_nonneg (zero_lt_one.trans ht).le]
  have hmeas : Measurable density := (Complex.continuous_re.measurable.comp (measurable_A chi4)).mul
    (measurable_id.pow measurable_const)
  have hint : IntegrableOn density (Ioi (1 : ℝ)) := by
    apply (integrableOn_Ioi_rpow_of_lt (show -(σ+1) < -1 by linarith) zero_lt_one).mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hp ht)]
    dsimp [density]; rw [beta_A_eq]; split_ifs <;> simp [Real.rpow_nonneg (zero_lt_one.trans ht).le]
  have hon (t : ℝ) (ht : t ∈ Ioo (1:ℝ) 2) : 0 < density t := by
    have hf : ⌊t⌋₊ = 1 := (Nat.floor_eq_iff (zero_lt_one.trans ht.1).le).mpr ⟨by simpa using ht.1.le, by norm_num; exact ht.2⟩
    simp [density,beta_A_eq,hf, Real.rpow_pos_of_pos (zero_lt_one.trans ht.1)]
  have hi : 0 < ∫ t in Ioi (1 : ℝ), density t := by
    apply (integral_pos_iff_support_of_nonneg_ae _ hint).mpr
    · have hsub : Ioo (1 : ℝ) 2 ⊆ Function.support density := fun t ht => (hon t ht).ne'
      apply lt_of_lt_of_le _ (measure_mono (μ := volume.restrict (Ioi 1)) hsub)
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self, Real.volume_Ioo]
      norm_num
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht using hp ht
  rw [LFunction_eq_integral chi4_ne_one (by simpa)]
  have hcast : (∫ t in Ioi (1 : ℝ), A chi4 t * (t : ℂ)^(-((σ : ℂ)+1))) = (∫ t in Ioi (1 : ℝ), density t : ℝ) := by
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (f := density) (μ := volume.restrict (Ioi 1)))
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    change A chi4 t * (t : ℂ)^(-((σ : ℂ)+1)) = (density t : ℂ)
    simp only [density, Complex.ofReal_mul, Complex.ofReal_cpow (zero_lt_one.trans ht).le,
      Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one]
    rw [beta_A_eq]; split_ifs <;> simp
  rw [hcast, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos hσ hi


theorem stripZero_im_ne_zero (ρ : StripZero) : ρ.val.im ≠ 0 := by
  intro h
  have he : (ρ.val.re : ℂ) = ρ.val := Complex.ext rfl (by simp [h])
  have hp := beta_re_pos_of_real_pos ρ.property.1
  rw [he, ρ.property.2.2, Complex.zero_re] at hp
  exact lt_irrefl _ hp

end Fujii
