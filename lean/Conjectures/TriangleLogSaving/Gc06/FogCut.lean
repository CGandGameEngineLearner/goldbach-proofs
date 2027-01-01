import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.Base

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Arithmetic cut tests as defined in the verified GreenTao Base module.
namespace TileC
open Finset GreenTao

private theorem fogMass {r N : ℕ} [NeZero N] (hr : 1 ≤ r) (f : ZMod N → ℝ) :
    (N:ℝ) * (∑ x : Fin r → ZMod N, f (∑ i, x i)) =
      (N:ℝ)^r * ∑ z, f z := by
  let j : Fin r := ⟨0, hr⟩
  let sh (z : ZMod N) : Fin r → ZMod N := fun i => if i = j then z else 0
  have ht (z : ZMod N) : (∑ x : Fin r → ZMod N, f ((∑ i, x i) + z)) =
      ∑ x : Fin r → ZMod N, f (∑ i, x i) := by
    simpa [sh, sum_add_distrib] using
      Equiv.sum_comp (Equiv.addRight (sh z)) (fun x => f (∑ i, x i))
  have hu (x : Fin r → ZMod N) :
      (∑ z, f ((∑ i, x i) + z)) = ∑ z, f z :=
    Equiv.sum_comp (Equiv.addLeft (∑ i, x i)) f
  have he := Finset.sum_comm (s := univ) (t := univ)
    (f := fun (z : ZMod N) (x : Fin r → ZMod N) => f ((∑ i, x i) + z))
  simpa only [ht, hu, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, nsmul_eq_mul, Nat.cast_pow] using he

theorem fogCut {r N : ℕ} [NeZero N] (hr : 1 ≤ r) (f v : ZMod N → ℝ)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ v x) (δ : ℝ) (hd : 0 < δ)
    (hv : CutSmall r N (fun x => v x - 1) δ)
    (hf : (1-δ)*(N:ℝ) ≤ ∑ x, f x) :
    CutSmall r N (fun x => f x - 1) (3*δ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hp : 0 < (N:ℝ)^r := by positivity
  have hc := (abs_le.mp (hv (fun _ _ => 1)
    ⟨fun _ _ => ⟨zero_le_one, le_rfl⟩, fun _ _ _ _ => rfl⟩)).2
  simp only [cutCorr, prod_const_one, mul_one, div_le_iff₀ hp] at hc
  have hf' : -δ * (N:ℝ)^r ≤ ∑ x : Fin r → ZMod N, (f (∑ i, x i) - 1) := by
    apply le_of_mul_le_mul_left _ hn
    rw [fogMass hr (fun z => f z - 1), sum_sub_distrib]
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    linarith [mul_le_mul_of_nonneg_left hf hp.le]
  intro u hu
  have ha := abs_le.mp (hv u hu)
  simp only [cutCorr, le_div_iff₀ hp, div_le_iff₀ hp] at ha
  have ht (x : Fin r → ZMod N) : 0 ≤ ∏ i, u i x ∧ (∏ i, u i x) ≤ 1 :=
    ⟨prod_nonneg fun i _ => (hu.1 i x).1,
      by simpa using (Finset.prod_le_prod₀ (s := univ) (f := fun i => u i x)
        (g := fun _ => (1:ℝ)) (fun i _ => (hu.1 i x).1) (fun i _ => (hu.1 i x).2))⟩
  simp only [cutCorr, abs_le, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · have hl : (∑ x : Fin r → ZMod N, (v (∑ i, x i) - 1) * ∏ i, u i x) -
        (∑ x : Fin r → ZMod N, (f (∑ i, x i) - 1) * ∏ i, u i x) ≤
        (∑ x : Fin r → ZMod N, (v (∑ i, x i) - 1)) -
        (∑ x : Fin r → ZMod N, (f (∑ i, x i) - 1)) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_le_sum
      intro x _
      rw [← sub_mul, sub_sub_sub_cancel_right]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (h _).2) (ht x).2
    linarith [ha.1]
  · refine le_trans (b := δ * (N:ℝ)^r) (le_trans ?_ ha.2) ?_
    · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
        (sub_le_sub (h _).2 le_rfl) (ht x).1
    · gcongr
      linarith

end TileC
