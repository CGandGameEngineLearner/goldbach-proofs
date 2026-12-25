import Mathlib
import Conjectures.Bsd.ClosureTransHwSweetSpotV1

namespace Conjectures.Cuts.RefuteNormKronAux

open Conjectures.Bsd.HwCoreMega.T

noncomputable def C2 : Tariff ℚ where
  abv := Rat.AbsoluteValue.padic 2
  arch := False
  ultra := fun _ a b => by
    simp only [Rat.AbsoluteValue.padic_eq_padicNorm]
    show ((padicNorm 2 (a + b) : ℚ) : ℝ) ≤ max ((padicNorm 2 a : ℚ) : ℝ) ((padicNorm 2 b : ℚ) : ℝ)
    rw [← Rat.cast_max]
    exact Rat.cast_le.mpr padicNorm.nonarchimedean
  lam := 1
  pos := one_pos

lemma half_norm : padicNorm 2 (1 / 2 : ℚ) = 2 := by
  rw [padicNorm.div, padicNorm.one]
  have : padicNorm 2 (2 : ℚ) = (2 : ℚ)⁻¹ := by
    have h := padicNorm.padicNorm_p_of_prime (p := 2)
    exact_mod_cast h
  rw [this]
  norm_num

lemma scalar_half : C2.scalar (1 / 2 : ℚ) = ((1 * Real.log 2 : ℝ) : WithBot ℝ) := by
  have h1 : C2.abv (1 / 2 : ℚ) = 2 := by
    show ((padicNorm 2 (1 / 2 : ℚ) : ℚ) : ℝ) = 2
    rw [half_norm]
    norm_num
  have h2 : ¬ ((2 : ℝ) ≤ 0) := by norm_num
  simp only [Tariff.scalar, Tariff.charge, h1, logBot, h2, if_false]
  rfl

lemma c_zero : C2.c = 0 := by
  simp [Tariff.c, C2]

end Conjectures.Cuts.RefuteNormKronAux

open Conjectures.Cuts.RefuteNormKronAux Conjectures.Bsd.HwCoreMega.T in
theorem Conjectures.Cuts.Refutecb5ef9c5f7debefd65d51186 : ¬ (Conjectures.Bsd.TransHwSweetSpotV1.HwTNormKronProp) := by
  intro h
  have key := h.2.2.1 (K := ℚ) (X := Unit) C2 (fun _ => (1 / 2 : ℚ))
  have hsum : (∑ x : Unit, (fun _ => (1 / 2 : ℚ)) x) = 1 / 2 := by simp
  rw [hsum, scalar_half, c_zero] at key
  have hne : ∃ i : Unit, (fun _ : Unit => (((1 * Real.log 2 : ℝ)) : WithBot ℝ)) i ≠ ⊥ :=
    ⟨(), WithBot.coe_ne_bot⟩
  have hsoft : Conjectures.Bsd.TransHwSweetSpotV1.HwNorm.soft (0 + 0)
      (fun _ : Unit => (((1 * Real.log 2 : ℝ)) : WithBot ℝ)) = ((0 : ℝ) : WithBot ℝ) := by
    show soft (0 + 0) (fun _ : Unit => (((1 * Real.log 2 : ℝ)) : WithBot ℝ)) = ((0 : ℝ) : WithBot ℝ)
    rw [soft, dif_pos hne]
    simp
  rw [hsoft] at key
  have k2 : 1 * Real.log 2 ≤ 0 := WithBot.coe_le_coe.mp key
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith
