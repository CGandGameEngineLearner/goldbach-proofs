import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1AnalyticBase

open MeasureTheory Filter Topology Real
open scoped ContDiff

namespace GeoMV1

open GeoFreeBdy

lemma aWeight_le_16_add_two (k : ℕ) (hk1 : 1 ≤ k) :
    aWeight k ≤ 16 * aWeight (k + 2) := by
  unfold aWeight
  by_cases hk2 : k ≤ 2
  · have : k = 1 ∨ k = 2 := by omega
    rw [ite_eq_left hk2, ite_eq_right (by omega : ¬(k + 2 ≤ 2)), show k + 2 - 2 = k by omega]
    rcases this with rfl | rfl <;> norm_num
  · rw [ite_eq_right hk2, ite_eq_right (by omega : ¬(k + 2 ≤ 2)), show k + 2 - 2 = k by omega]
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    set n0 := k - 2
    have hk_eq : k = n0 + 2 := by omega
    have hnr : (n0 : ℝ) = (k : ℝ) - 2 := by
      have h1 : (n0 : ℝ) + 2 = (k : ℝ) := by exact_mod_cast hk_eq.symm
      linarith
    have hkf2 : (k.factorial : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * (n0.factorial : ℝ) := by
      have hfac : k.factorial = (n0 + 2) * (n0 + 1) * n0.factorial := by
        rw [hk_eq, Nat.factorial_succ, Nat.factorial_succ]; ring
      rw [hfac]; push_cast; rw [hnr]; ring
    have hden2 : ((k + 2 : ℕ) : ℝ) + 1 = (k : ℝ) + 3 := by push_cast; ring
    rw [hkf2, hden2, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : ((k : ℝ) + 3) ^ 2 ≤ 16 * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 1) ^ 2 := by
      have ht : (0 : ℝ) ≤ (k : ℝ) - 3 := by linarith
      rw [show (k : ℝ) = ((k : ℝ) - 3) + 3 by ring]
      nlinarith [sq_nonneg ((k : ℝ) - 3), pow_nonneg ht 3, pow_nonneg ht 4]
    have hm := mul_le_mul_of_nonneg_right hpoly (Nat.cast_nonneg (α := ℝ) n0.factorial)
    calc (n0.factorial : ℝ) * ((k : ℝ) + 3) ^ 2
        = ((k : ℝ) + 3) ^ 2 * (n0.factorial : ℝ) := by ring
      _ ≤ 16 * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 1) ^ 2 * (n0.factorial : ℝ) := hm
      _ = 16 * ((k : ℝ) * ((k : ℝ) - 1) * (n0.factorial : ℝ)) * ((k : ℝ) + 1) ^ 2 := by ring

lemma aWeight_succ_le_16 (k : ℕ) (hk1 : 1 ≤ k) :
    aWeight (k + 1) ≤ 16 * aWeight (k + 2) := by
  unfold aWeight
  by_cases hk1' : k + 1 ≤ 2
  · have : k = 1 := by omega
    subst this; norm_num
  · rw [ite_eq_right hk1', ite_eq_right (by omega : ¬(k + 2 ≤ 2)),
        show k + 1 - 2 = k - 1 by omega, show k + 2 - 2 = k by omega]
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    set n0 := k - 1
    have hk_eq : k = n0 + 1 := by omega
    have hkf : (k.factorial : ℝ) = (k : ℝ) * (n0.factorial : ℝ) := by
      have : k.factorial = (n0 + 1) * n0.factorial := by rw [hk_eq, Nat.factorial_succ]
      rw [this]; push_cast; rw [show (n0 : ℝ) + 1 = (k : ℝ) by exact_mod_cast hk_eq.symm]
    have hd1 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    have hd2 : ((k + 2 : ℕ) : ℝ) + 1 = (k : ℝ) + 3 := by push_cast; ring
    rw [hkf, hd1, hd2, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : ((k : ℝ) + 3) ^ 2 ≤ 16 * (k : ℝ) * ((k : ℝ) + 2) ^ 2 := by
      have ht : (0 : ℝ) ≤ (k : ℝ) - 2 := by linarith
      rw [show (k : ℝ) = ((k : ℝ) - 2) + 2 by ring]
      nlinarith [sq_nonneg ((k : ℝ) - 2), pow_nonneg ht 3]
    have hm := mul_le_mul_of_nonneg_right hpoly (Nat.cast_nonneg (α := ℝ) n0.factorial)
    calc (n0.factorial : ℝ) * ((k : ℝ) + 3) ^ 2 = ((k : ℝ) + 3) ^ 2 * (n0.factorial : ℝ) := by ring
      _ ≤ 16 * (k : ℝ) * ((k : ℝ) + 2) ^ 2 * (n0.factorial : ℝ) := hm
      _ = 16 * ((k : ℝ) * (n0.factorial : ℝ)) * ((k : ℝ) + 2) ^ 2 := by ring

lemma aWeight_succ_mul_le_16 (k : ℕ) (hk1 : 1 ≤ k) :
    ((k : ℝ) + 1) * aWeight k ≤ 16 * aWeight (k + 2) := by
  unfold aWeight
  by_cases hk2 : k ≤ 2
  · have : k = 1 ∨ k = 2 := by omega
    rw [ite_eq_left hk2, ite_eq_right (by omega : ¬(k + 2 ≤ 2)), show k + 2 - 2 = k by omega]
    rcases this with rfl | rfl <;> norm_num
  · rw [ite_eq_right hk2, ite_eq_right (by omega : ¬(k + 2 ≤ 2)), show k + 2 - 2 = k by omega]
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    set n0 := k - 2
    have hk_eq : k = n0 + 2 := by omega
    have hnr : (n0 : ℝ) = (k : ℝ) - 2 := by
      have h1 : (n0 : ℝ) + 2 = (k : ℝ) := by exact_mod_cast hk_eq.symm
      linarith
    have hkf2 : (k.factorial : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * (n0.factorial : ℝ) := by
      have : k.factorial = (n0 + 2) * (n0 + 1) * n0.factorial := by
        rw [hk_eq, Nat.factorial_succ, Nat.factorial_succ]; ring
      rw [this]; push_cast; rw [hnr]; ring
    have hd2 : ((k + 2 : ℕ) : ℝ) + 1 = (k : ℝ) + 3 := by push_cast; ring
    rw [hkf2, hd2, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : ((k : ℝ) + 3) ^ 2 ≤ 16 * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 1) := by
      have ht : (0 : ℝ) ≤ (k : ℝ) - 3 := by linarith
      rw [show (k : ℝ) = ((k : ℝ) - 3) + 3 by ring]
      nlinarith [sq_nonneg ((k : ℝ) - 3), pow_nonneg ht 3]
    have hm := mul_le_mul_of_nonneg_right hpoly (mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1) (Nat.cast_nonneg (α := ℝ) n0.factorial))
    calc ((k : ℝ) + 1) * (n0.factorial : ℝ) * ((k : ℝ) + 3) ^ 2
        = ((k : ℝ) + 3) ^ 2 * (((k : ℝ) + 1) * (n0.factorial : ℝ)) := by ring
      _ ≤ 16 * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 1) * (((k : ℝ) + 1) * (n0.factorial : ℝ)) := hm
      _ = 16 * ((k : ℝ) * ((k : ℝ) - 1) * (n0.factorial : ℝ)) * ((k : ℝ) + 1) ^ 2 := by ring

lemma aWeight_k_mul_pred (k : ℕ) (hk1 : 1 ≤ k) :
    (k : ℝ) * aWeight (k - 1) ≤ 16 * aWeight (k + 2) := by
  unfold aWeight
  by_cases hk3 : k - 1 ≤ 2
  · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rw [ite_eq_left hk3, ite_eq_right (by omega : ¬(k + 2 ≤ 2)), show k + 2 - 2 = k by omega]
    rcases hk_cases with h | h | h <;> rw [h] <;> norm_num
  · rw [ite_eq_right hk3, ite_eq_right (by omega : ¬(k + 2 ≤ 2)), show k + 2 - 2 = k by omega]
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
    set n0 := k - 1 - 2
    have hk_eq : k = n0 + 3 := by omega
    have hnr : (n0 : ℝ) = (k : ℝ) - 3 := by
      have h1 : (n0 : ℝ) + 3 = (k : ℝ) := by exact_mod_cast hk_eq.symm
      linarith
    have hkf3 : (k.factorial : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * (n0.factorial : ℝ) := by
      have hfac : k.factorial = (n0 + 3) * (n0 + 2) * (n0 + 1) * n0.factorial := by
        rw [hk_eq, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
      rw [hfac]
      push_cast
      rw [hnr]; ring
    have hden : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast (by omega : (k - 1) + 1 = k)
    have hden2 : ((k + 2 : ℕ) : ℝ) + 1 = (k : ℝ) + 3 := by
      push_cast; ring
    rw [hkf3, hden, hden2, mul_div_assoc', mul_div_assoc',
        div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly1 : ((k : ℝ) + 3) ^ 2 ≤ 16 * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
      have ht : (0 : ℝ) ≤ (k : ℝ) - 4 := by linarith
      rw [show (k : ℝ) = ((k : ℝ) - 4) + 4 by ring]; nlinarith [sq_nonneg ((k : ℝ) - 4)]
    have hm := mul_le_mul_of_nonneg_right hpoly1
      (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2 * (n0.factorial : ℝ))
    have hL : (k : ℝ) * (n0.factorial : ℝ) * ((k : ℝ) + 3) ^ 2 ≤
        (k : ℝ) ^ 2 * (n0.factorial : ℝ) * ((k : ℝ) + 3) ^ 2 := by
      have : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) (by positivity)
    have hR : 16 * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) ^ 2 * (n0.factorial : ℝ)) ≤
        16 * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) ^ 3 * (n0.factorial : ℝ)) := by
      have hk23 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
      have hfac_nn : 0 ≤ 16 * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by nlinarith
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk23 (by positivity)) hfac_nn
    calc (k : ℝ) * (n0.factorial : ℝ) * ((k : ℝ) + 3) ^ 2
        ≤ (k : ℝ) ^ 2 * (n0.factorial : ℝ) * ((k : ℝ) + 3) ^ 2 := hL
      _ = ((k : ℝ) + 3) ^ 2 * ((k : ℝ) ^ 2 * (n0.factorial : ℝ)) := by ring
      _ ≤ 16 * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) ^ 2 * (n0.factorial : ℝ)) := hm
      _ ≤ 16 * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) ^ 3 * (n0.factorial : ℝ)) := hR
      _ = 16 * ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * (n0.factorial : ℝ)) * (k : ℝ) ^ 2 := by ring

lemma aWeight_k_sq_pred (k : ℕ) (hk1 : 1 ≤ k) :
    (k : ℝ) ^ 2 * aWeight (k - 2) ≤ 16 * aWeight (k + 2) := by
  unfold aWeight
  by_cases hk4 : k - 2 ≤ 2
  · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rw [ite_eq_left hk4, ite_eq_right (by omega : ¬(k + 2 ≤ 2)), show k + 2 - 2 = k by omega]
    rcases hk_cases with h | h | h | h <;> rw [h] <;> norm_num
  · rw [ite_eq_right hk4, ite_eq_right (by omega : ¬(k + 2 ≤ 2)), show k + 2 - 2 = k by omega]
    have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
    set n0 := k - 2 - 2
    have hk_eq : k = n0 + 4 := by omega
    have hnr : (n0 : ℝ) = (k : ℝ) - 4 := by
      have h1 : (n0 : ℝ) + 4 = (k : ℝ) := by exact_mod_cast hk_eq.symm
      linarith
    have hkf4 : (k.factorial : ℝ) =
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * (n0.factorial : ℝ) := by
      have hfac : k.factorial = (n0 + 4) * (n0 + 3) * (n0 + 2) * (n0 + 1) * n0.factorial := by
        rw [hk_eq, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
      rw [hfac]
      push_cast
      rw [hnr]; ring
    have hden : ((k - 2 : ℕ) : ℝ) + 1 = (k : ℝ) - 1 := by
      have h1 : ((k - 2 : ℕ) : ℝ) + 2 = (k : ℝ) := by exact_mod_cast (by omega : (k - 2) + 2 = k)
      linarith
    have hden2 : ((k + 2 : ℕ) : ℝ) + 1 = (k : ℝ) + 3 := by
      push_cast; ring
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    rw [hkf4, hden, hden2, mul_div_assoc', mul_div_assoc',
        div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : (k : ℝ) * ((k : ℝ) + 3) ^ 2 ≤
        16 * ((k : ℝ) - 1) ^ 3 * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
      have ht : (0 : ℝ) ≤ (k : ℝ) - 5 := by linarith
      rw [show (k : ℝ) = ((k : ℝ) - 5) + 5 by ring]
      nlinarith [sq_nonneg ((k : ℝ) - 5), pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5]
    have hmul := mul_le_mul_of_nonneg_right hpoly
      (by positivity : (0 : ℝ) ≤ (k : ℝ) * (n0.factorial : ℝ))
    calc (k : ℝ) ^ 2 * (n0.factorial : ℝ) * ((k : ℝ) + 3) ^ 2
        = (k : ℝ) * ((k : ℝ) + 3) ^ 2 * ((k : ℝ) * (n0.factorial : ℝ)) := by ring
      _ ≤ 16 * ((k : ℝ) - 1) ^ 3 * ((k : ℝ) - 2) * ((k : ℝ) - 3) * ((k : ℝ) * (n0.factorial : ℝ)) := hmul
      _ = 16 * ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) * (n0.factorial : ℝ)) *
            ((k : ℝ) - 1) ^ 2 := by ring

lemma trig_phase_deriv_bound (z₀ : ℂ) (a b : ℕ) (w : ℂ) :
    let φ : ℂ → ℝ := fun y => (z₀.re * y.im - z₀.im * y.re) / 2
    |iterD a b (fun y => Real.cos (φ y)) w| ≤ (1 + |z₀.re| + |z₀.im|) ^ (a + b) ∧
    |iterD a b (fun y => Real.sin (φ y)) w| ≤ (1 + |z₀.re| + |z₀.im|) ^ (a + b) := by
  intro φ
  have hφ_cd : ContDiff ℝ sm φ :=
    ((contDiff_const.mul Complex.imCLM.contDiff).sub
      (contDiff_const.mul Complex.reCLM.contDiff)).div_const 2
  have hdx_cos : dx (fun y => Real.cos (φ y)) = fun y => (z₀.im / 2) * Real.sin (φ y) :=
    funext fun y => by
      have h1 : HasDerivAt (fun t : ℝ => (z₀.re * y.im - z₀.im * (y.re + t)) / 2) (-z₀.im / 2) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_add y.re).const_mul z₀.im).const_sub
          (z₀.re * y.im)).div_const 2 |>.congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => Real.cos ((z₀.re * y.im - z₀.im * (y.re + t)) / 2))
          (-Real.sin ((z₀.re * y.im - z₀.im * (y.re + 0)) / 2) * (-z₀.im / 2)) 0 :=
        HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_cos _) h1
      have h3 : HasDerivAt (fun t : ℝ => Real.cos (φ (y + (t : ℂ))))
          ((z₀.im / 2) * Real.sin (φ y)) 0 :=
        (h2.congr_deriv (by dsimp [φ]; simp only [add_zero]; ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun t : ℝ => by dsimp [φ]; simp)
      exact h3.deriv
  have hdy_cos : dy (fun y => Real.cos (φ y)) = fun y => (-z₀.re / 2) * Real.sin (φ y) :=
    funext fun y => by
      have h1 : HasDerivAt (fun t : ℝ => (z₀.re * (y.im + t) - z₀.im * y.re) / 2) (z₀.re / 2) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_add y.im).const_mul z₀.re).sub_const
          (z₀.im * y.re)).div_const 2 |>.congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => Real.cos ((z₀.re * (y.im + t) - z₀.im * y.re) / 2))
          (-Real.sin ((z₀.re * (y.im + 0) - z₀.im * y.re) / 2) * (z₀.re / 2)) 0 :=
        HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_cos _) h1
      have h3 : HasDerivAt (fun t : ℝ => Real.cos (φ (y + Complex.I * (t : ℂ))))
          ((-z₀.re / 2) * Real.sin (φ y)) 0 :=
        (h2.congr_deriv (by dsimp [φ]; simp only [add_zero]; ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun t : ℝ => by dsimp [φ]; simp)
      exact h3.deriv
  have hdx_sin : dx (fun y => Real.sin (φ y)) = fun y => (-z₀.im / 2) * Real.cos (φ y) :=
    funext fun y => by
      have h1 : HasDerivAt (fun t : ℝ => (z₀.re * y.im - z₀.im * (y.re + t)) / 2) (-z₀.im / 2) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_add y.re).const_mul z₀.im).const_sub
          (z₀.re * y.im)).div_const 2 |>.congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => Real.sin ((z₀.re * y.im - z₀.im * (y.re + t)) / 2))
          (Real.cos ((z₀.re * y.im - z₀.im * (y.re + 0)) / 2) * (-z₀.im / 2)) 0 :=
        HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_sin _) h1
      have h3 : HasDerivAt (fun t : ℝ => Real.sin (φ (y + (t : ℂ))))
          ((-z₀.im / 2) * Real.cos (φ y)) 0 :=
        (h2.congr_deriv (by dsimp [φ]; simp only [add_zero]; ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun t : ℝ => by dsimp [φ]; simp)
      exact h3.deriv
  have hdy_sin : dy (fun y => Real.sin (φ y)) = fun y => (z₀.re / 2) * Real.cos (φ y) :=
    funext fun y => by
      have h1 : HasDerivAt (fun t : ℝ => (z₀.re * (y.im + t) - z₀.im * y.re) / 2) (z₀.re / 2) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_add y.im).const_mul z₀.re).sub_const
          (z₀.im * y.re)).div_const 2 |>.congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => Real.sin ((z₀.re * (y.im + t) - z₀.im * y.re) / 2))
          (Real.cos ((z₀.re * (y.im + 0) - z₀.im * y.re) / 2) * (z₀.re / 2)) 0 :=
        HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_sin _) h1
      have h3 : HasDerivAt (fun t : ℝ => Real.sin (φ (y + Complex.I * (t : ℂ))))
          ((z₀.re / 2) * Real.cos (φ y)) 0 :=
        (h2.congr_deriv (by dsimp [φ]; simp only [add_zero]; ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun t : ℝ => by dsimp [φ]; simp)
      exact h3.deriv
  have hcos_cd : ContDiff ℝ sm (fun y => Real.cos (φ y)) :=
    (Real.contDiff_cos.of_le smTop_le_top).comp hφ_cd
  have hsin_cd : ContDiff ℝ sm (fun y => Real.sin (φ y)) :=
    (Real.contDiff_sin.of_le smTop_le_top).comp hφ_cd
  have htrig : ∀ (n : ℕ) (y : ℂ) (p q : ℕ), p + q = n →
      |iterD p q (fun u => Real.cos (φ u)) y| ≤ (1 + |z₀.re| + |z₀.im|) ^ n ∧
      |iterD p q (fun u => Real.sin (φ u)) y| ≤ (1 + |z₀.re| + |z₀.im|) ^ n := by
    intro n
    induction n with
    | zero =>
      intro y p q hpq
      have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst hp; subst hq
      exact ⟨by simpa [iterD] using Real.abs_cos_le_one (φ y),
             by simpa [iterD] using Real.abs_sin_le_one (φ y)⟩
    | succ n ih =>
      intro y p q hpq
      have hM1 : |z₀.im / 2| ≤ 1 + |z₀.re| + |z₀.im| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_nonneg z₀.re, abs_nonneg z₀.im]
      have hM2 : |-z₀.im / 2| ≤ 1 + |z₀.re| + |z₀.im| := by rwa [neg_div, abs_neg]
      have hM3 : |z₀.re / 2| ≤ 1 + |z₀.re| + |z₀.im| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_nonneg z₀.re, abs_nonneg z₀.im]
      have hM4 : |-z₀.re / 2| ≤ 1 + |z₀.re| + |z₀.im| := by rwa [neg_div, abs_neg]
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q =>
          have hc1 : iterD 0 (q + 1) (fun u => Real.cos (φ u)) y =
              (-z₀.re / 2) * iterD 0 q (fun u => Real.sin (φ u)) y := by
            rw [show iterD 0 (q + 1) (fun u => Real.cos (φ u)) =
              iterD 0 q (dy (fun u => Real.cos (φ u))) by
                clear * - hcos_cd; induction q with
                | zero => rfl
                | succ q ihq => funext u; change dy (iterD 0 (q + 1) _) u = _; rw [ihq]; rfl,
              hdy_cos, iterD_const_mul 0 q _ hsin_cd]
          have hs1 : iterD 0 (q + 1) (fun u => Real.sin (φ u)) y =
              (z₀.re / 2) * iterD 0 q (fun u => Real.cos (φ u)) y := by
            rw [show iterD 0 (q + 1) (fun u => Real.sin (φ u)) =
              iterD 0 q (dy (fun u => Real.sin (φ u))) by
                clear * - hsin_cd; induction q with
                | zero => rfl
                | succ q ihq => funext u; change dy (iterD 0 (q + 1) _) u = _; rw [ihq]; rfl,
              hdy_sin, iterD_const_mul 0 q _ hcos_cd]
          obtain ⟨ihc, ihs⟩ := ih y 0 q (by omega)
          exact ⟨by rw [hc1, abs_mul, pow_succ']; exact mul_le_mul hM4 ihs (abs_nonneg _) (by positivity),
                 by rw [hs1, abs_mul, pow_succ']; exact mul_le_mul hM3 ihc (abs_nonneg _) (by positivity)⟩
      | succ p =>
        have hc1 : iterD (p + 1) q (fun u => Real.cos (φ u)) y =
            (z₀.im / 2) * iterD p q (fun u => Real.sin (φ u)) y := by
          rw [iterD_dx_comm p q hcos_cd, hdx_cos, iterD_const_mul p q _ hsin_cd]
        have hs1 : iterD (p + 1) q (fun u => Real.sin (φ u)) y =
            (-z₀.im / 2) * iterD p q (fun u => Real.cos (φ u)) y := by
          rw [iterD_dx_comm p q hsin_cd, hdx_sin, iterD_const_mul p q _ hcos_cd]
        obtain ⟨ihc, ihs⟩ := ih y p q (by omega)
        exact ⟨by rw [hc1, abs_mul, pow_succ']; exact mul_le_mul hM1 ihs (abs_nonneg _) (by positivity),
               by rw [hs1, abs_mul, pow_succ']; exact mul_le_mul hM2 ihc (abs_nonneg _) (by positivity)⟩
  exact htrig (a + b) w a b rfl

lemma trip_num_bound {K A ρ : ℝ} (hK1 : 1 ≤ K) (hA1 : 1 ≤ A)
    (hd_pos : 0 < 2 - ρ) (hd_le1 : 2 - ρ ≤ 1)
    {m k r s t : ℕ} (hm3 : 3 ≤ m) (hkm : k + 2 = m) (hrst : r + s + t = k) :
    (32 * Real.exp 2 * K * A ^ (s - 1) * vWeight s / (2 - ρ) ^ (if s ≤ 2 then 0 else s + 1)) *
      (32 * Real.exp 2 * K * A ^ (t - 1) * vWeight t / (2 - ρ) ^ (if t ≤ 2 then 0 else t + 1)) *
      (Real.exp 1 * K * A ^ (r - 2) * aWeight r / (2 - ρ) ^ r) ≤
    (1024 * Real.exp 5 * K ^ 3 * A ^ (m - 3) / (2 - ρ) ^ m) *
      (aWeight r * vWeight s * vWeight t) := by
  have hK_nn : 0 ≤ K := le_trans zero_le_one hK1
  have hA_nn : 0 ≤ A := le_trans zero_le_one hA1
  have hAp : A ^ (r - 2) * A ^ (s - 1) * A ^ (t - 1) ≤ A ^ (m - 3) := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ hA1 (by omega)
  have hdp : 1 / ((2 - ρ) ^ r * (2 - ρ) ^ (if s ≤ 2 then 0 else s + 1) * (2 - ρ) ^ (if t ≤ 2 then 0 else t + 1)) ≤
      1 / (2 - ρ) ^ m := by
    rw [← pow_add, ← pow_add]
    refine div_le_div_of_nonneg_left zero_le_one (pow_pos hd_pos m)
      (pow_le_pow_of_le_one hd_pos.le hd_le1 ?_)
    split_ifs <;> omega
  have he5 : Real.exp 1 * Real.exp 2 * Real.exp 2 = Real.exp 5 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have hnn : 0 ≤ 1024 * Real.exp 5 * K ^ 3 * (aWeight r * vWeight s * vWeight t) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 5).le) (pow_nonneg hK_nn 3))
      (mul_nonneg (mul_nonneg (aWeight_pos r).le (vWeight_pos s).le) (vWeight_pos t).le)
  have hprod := mul_le_mul hAp hdp
    (div_nonneg zero_le_one (mul_nonneg (mul_nonneg (pow_nonneg hd_pos.le r)
      (pow_nonneg hd_pos.le _)) (pow_nonneg hd_pos.le _)))
    (pow_nonneg hA_nn (m - 3))
  calc (32 * Real.exp 2 * K * A ^ (s - 1) * vWeight s / (2 - ρ) ^ (if s ≤ 2 then 0 else s + 1)) *
        (32 * Real.exp 2 * K * A ^ (t - 1) * vWeight t / (2 - ρ) ^ (if t ≤ 2 then 0 else t + 1)) *
        (Real.exp 1 * K * A ^ (r - 2) * aWeight r / (2 - ρ) ^ r)
      = 1024 * (Real.exp 1 * Real.exp 2 * Real.exp 2) * K ^ 3 *
        (A ^ (r - 2) * A ^ (s - 1) * A ^ (t - 1)) *
        (aWeight r * vWeight s * vWeight t) *
        (1 / ((2 - ρ) ^ r * (2 - ρ) ^ (if s ≤ 2 then 0 else s + 1) * (2 - ρ) ^ (if t ≤ 2 then 0 else t + 1))) := by ring
    _ = 1024 * Real.exp 5 * K ^ 3 * (aWeight r * vWeight s * vWeight t) *
        ((A ^ (r - 2) * A ^ (s - 1) * A ^ (t - 1)) *
          (1 / ((2 - ρ) ^ r * (2 - ρ) ^ (if s ≤ 2 then 0 else s + 1) * (2 - ρ) ^ (if t ≤ 2 then 0 else t + 1)))) := by rw [he5]; ring
    _ ≤ 1024 * Real.exp 5 * K ^ 3 * (aWeight r * vWeight s * vWeight t) *
        (A ^ (m - 3) * (1 / (2 - ρ) ^ m)) := mul_le_mul_of_nonneg_left hprod hnn
    _ = (1024 * Real.exp 5 * K ^ 3 * A ^ (m - 3) / (2 - ρ) ^ m) *
        (aWeight r * vWeight s * vWeight t) := by ring

lemma trip_finish_bound {K A ρ : ℝ} (hK1 : 1 ≤ K) (hA1 : 1 ≤ A)
    (hd_pos : 0 < 2 - ρ) {m k : ℕ} (hmk : m = k + 2) {X : ℝ}
    (hX : X ≤ (1024 * Real.exp 5 * K ^ 3 * A ^ (m - 3) / (2 - ρ) ^ m) *
      (2 * 10 ^ 6 * aWeight (k + 2))) :
    X ≤ 10 ^ 11 * Real.exp 3 * K ^ 3 * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m := by
  have he5_le : Real.exp 5 ≤ 10 * Real.exp 3 := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 ≤ 9 := by
      rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      exact (mul_le_mul he1.le he1.le (Real.exp_pos 1).le (by norm_num)).trans_eq (by norm_num)
    rw [show Real.exp 5 = Real.exp 2 * Real.exp 3 by rw [← Real.exp_add]; norm_num]
    exact mul_le_mul_of_nonneg_right (he2.trans (by norm_num)) (Real.exp_pos 3).le
  have hcoeff : (2048 * 10 ^ 6 : ℝ) * Real.exp 5 ≤ 10 ^ 11 * Real.exp 3 := by
    linarith [he5_le, Real.exp_pos 3]
  have hnn : 0 ≤ K ^ 3 * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (le_trans zero_le_one hK1) 3)
      (pow_nonneg (le_trans zero_le_one hA1) (m - 3))) (aWeight_pos m).le) (pow_nonneg hd_pos.le m)
  calc X ≤ (1024 * Real.exp 5 * K ^ 3 * A ^ (m - 3) / (2 - ρ) ^ m) * (2 * 10 ^ 6 * aWeight (k + 2)) := hX
    _ = ((2048 * 10 ^ 6 : ℝ) * Real.exp 5) * (K ^ 3 * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m) := by rw [hmk]; ring
    _ ≤ ((10 ^ 11 : ℝ) * Real.exp 3) * (K ^ 3 * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m) :=
        mul_le_mul_of_nonneg_right hcoeff hnn
    _ = 10 ^ 11 * Real.exp 3 * K ^ 3 * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m := by ring

lemma quad_step_bound {K A ρ ρ' : ℝ} (hK1 : 1 ≤ K) (hA1 : 1 ≤ A)
    (hd_pos : 0 < 2 - ρ) (hd_le1 : 2 - ρ ≤ 1) (hρ'_lt : ρ' < 2)
    {m k : ℕ} (hk1 : 1 ≤ k) (hmk : m = k + 2)
    {f : ℂ → ℝ} (hf : ContDiff ℝ sm f)
    (hL2_ρ' : ∀ s : ℕ, s < m → ∀ a b : ℕ, a + b = s →
      l2Norm (Metric.ball 0 ρ') (iterD a b f) ≤
        Real.exp 1 * K * A ^ (s - 2) * aWeight s / (2 - ρ) ^ s)
    (a b : ℕ) (hab : a + b = k) :
    l2Norm (Metric.ball 0 ρ') (iterD a b (fun z => z.re * (z.re * f z))) ≤
      400 * Real.exp 1 * K * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m ∧
    l2Norm (Metric.ball 0 ρ') (iterD a b (fun z => z.im * (z.im * f z))) ≤
      400 * Real.exp 1 * K * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m := by
  have hre_bd : ∀ w ∈ Metric.ball (0 : ℂ) 2, |w.re| ≤ 2 ∧ |w.im| ≤ 2 := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact ⟨(Complex.abs_re_le_norm w).trans hw.le, (Complex.abs_im_le_norm w).trans hw.le⟩
  have hK_nn : 0 ≤ K := le_trans zero_le_one hK1
  have hA_nn : 0 ≤ A := le_trans zero_le_one hA1
  have hAw0 : aWeight k ≤ 16 * aWeight m := by rw [hmk]; exact aWeight_le_16_add_two k hk1
  have hAw1 : (k : ℝ) * aWeight (k - 1) ≤ 16 * aWeight m := by rw [hmk]; exact aWeight_k_mul_pred k hk1
  have hAw2 : (k : ℝ) ^ 2 * aWeight (k - 2) ≤ 16 * aWeight m := by rw [hmk]; exact aWeight_k_sq_pred k hk1
  have hbase_bd : ∀ j a' b' : ℕ, a' + b' = j → j ≤ k →
      l2Norm (Metric.ball 0 ρ') (iterD a' b' f) ≤
        Real.exp 1 * K * A ^ (m - 3) * aWeight j / (2 - ρ) ^ m := fun j a' b' hjeq hjk => by
    have h0 := hL2_ρ' j (by omega) a' b' hjeq
    have hAp : A ^ (j - 2) ≤ A ^ (m - 3) := pow_le_pow_right₀ hA1 (by omega)
    have hdp : 1 / (2 - ρ) ^ j ≤ 1 / (2 - ρ) ^ m :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos hd_pos m)
        (pow_le_pow_of_le_one hd_pos.le hd_le1 (by omega))
    have hprod := mul_le_mul hAp hdp (div_nonneg zero_le_one (pow_nonneg hd_pos.le j))
      (pow_nonneg hA_nn (m - 3))
    calc l2Norm (Metric.ball 0 ρ') (iterD a' b' f)
        ≤ (Real.exp 1 * K * aWeight j) * (A ^ (j - 2) * (1 / (2 - ρ) ^ j)) := h0.trans_eq (by ring)
      _ ≤ (Real.exp 1 * K * aWeight j) * (A ^ (m - 3) * (1 / (2 - ρ) ^ m)) :=
          mul_le_mul_of_nonneg_left hprod (mul_nonneg (mul_nonneg (Real.exp_pos 1).le hK_nn) (aWeight_pos j).le)
      _ = Real.exp 1 * K * A ^ (m - 3) * aWeight j / (2 - ρ) ^ m := by ring
  set Q := Real.exp 1 * K * A ^ (m - 3) / (2 - ρ) ^ m
  have hQ_nn : 0 ≤ Q :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 1).le hK_nn) (pow_nonneg hA_nn (m - 3))) (pow_nonneg hd_pos.le m)
  have hW0 : Q * aWeight k ≤ 16 * Q * aWeight m := (mul_le_mul_of_nonneg_left hAw0 hQ_nn).trans_eq (by ring)
  have hW1 : Q * ((k : ℝ) * aWeight (k - 1)) ≤ 16 * Q * aWeight m := (mul_le_mul_of_nonneg_left hAw1 hQ_nn).trans_eq (by ring)
  have hW2 : Q * ((k : ℝ) ^ 2 * aWeight (k - 2)) ≤ 16 * Q * aWeight m := (mul_le_mul_of_nonneg_left hAw2 hQ_nn).trans_eq (by ring)
  have hrf_cd : ContDiff ℝ sm (fun w : ℂ => w.re * f w) := Complex.reCLM.contDiff.mul hf
  have hif_cd : ContDiff ℝ sm (fun w : ℂ => w.im * f w) := Complex.imCLM.contDiff.mul hf
  have hQm_nn : 0 ≤ Q * aWeight m := mul_nonneg hQ_nn (aWeight_pos m).le
  have hQk_nn : 0 ≤ Q * aWeight k := mul_nonneg hQ_nn (aWeight_pos k).le
  have hQk1_nn : 0 ≤ Q * ((k : ℝ) * aWeight (k - 1)) := mul_nonneg hQ_nn (mul_nonneg (Nat.cast_nonneg k) (aWeight_pos (k - 1)).le)
  have hQk2_nn : 0 ≤ Q * ((k : ℝ) ^ 2 * aWeight (k - 2)) := mul_nonneg hQ_nn (mul_nonneg (sq_nonneg (k : ℝ)) (aWeight_pos (k - 2)).le)
  have hre_branch : l2Norm (Metric.ball 0 ρ') (iterD a b (fun z => z.re * (z.re * f z))) ≤ 400 * Q * aWeight m := by
    rw [funext fun z => iterD_re_mul a b hrf_cd z]
    have ht1 : l2Norm (Metric.ball 0 ρ') (fun z => z.re * iterD a b (fun w => w.re * f w) z) ≤
        2 * (2 * (Q * aWeight k) + 2 * (Q * ((k : ℝ) * aWeight (k - 1)))) := by
      have hsub := l2Norm_mul_le_sup (by norm_num : (0 : ℝ) ≤ 2) (contDiff_iterD a b hrf_cd)
        Complex.reCLM.contDiff (fun w hw => (hre_bd w (Metric.ball_subset_ball hρ'_lt.le hw)).1)
      rw [show (fun z : ℂ => z.re * iterD a b (fun w => w.re * f w) z) =
          fun z => iterD a b (fun w => w.re * f w) z * Complex.reCLM z from funext fun _ => mul_comm _ _]
      refine hsub.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [funext fun z => iterD_re_mul a b hf z]
      have h1 := (l2Norm_mul_le_sup (by norm_num : (0 : ℝ) ≤ 2) (contDiff_iterD a b hf)
        Complex.reCLM.contDiff (fun w hw => (hre_bd w (Metric.ball_subset_ball hρ'_lt.le hw)).1)).trans
        (mul_le_mul_of_nonneg_left (hbase_bd k a b hab le_rfl) (by norm_num))
      have h1' : l2Norm (Metric.ball 0 ρ') (fun z => z.re * iterD a b f z) ≤ 2 * (Q * aWeight k) := by
        rw [show (fun z : ℂ => z.re * iterD a b f z) = fun z => iterD a b f z * Complex.reCLM z from funext fun _ => mul_comm _ _]
        exact h1.trans_eq (by dsimp only [Q]; ring)
      by_cases ha : 1 ≤ a
      · simp only [ha, ↓reduceIte]
        have hadd := l2Norm_add_le (z₀ := 0) (R := ρ')
          (f := fun z : ℂ => z.re * iterD a b f z)
          (g := fun z : ℂ => (a : ℝ) * iterD (a - 1) b f z) (Complex.reCLM.contDiff.mul (contDiff_iterD a b hf))
          (contDiff_const.mul (contDiff_iterD (a - 1) b hf))
        have h2' : (a : ℝ) * l2Norm (Metric.ball 0 ρ') (iterD (a - 1) b f) ≤ Q * ((k : ℝ) * aWeight (k - 1)) := by
          have h2 := hbase_bd (k - 1) (a - 1) b (by omega) (by omega)
          have ha_le : (a : ℝ) ≤ k := by exact_mod_cast (show a ≤ k by omega)
          have hm := mul_le_mul ha_le h2 (l2Norm_nonneg _ _) (Nat.cast_nonneg k)
          exact hm.trans_eq (by dsimp only [Q]; ring)
        refine hadd.trans ?_
        rw [l2Norm_const_mul, abs_of_nonneg (Nat.cast_nonneg a)]
        linarith
      · simp only [ha, ↓reduceIte, add_zero]
        linarith
    by_cases ha : 1 ≤ a
    · simp only [ha, ↓reduceIte]
      have hadd := l2Norm_add_le (z₀ := 0) (R := ρ')
        (f := fun z : ℂ => z.re * iterD a b (fun w => w.re * f w) z)
        (g := fun z : ℂ => (a : ℝ) * iterD (a - 1) b (fun w => w.re * f w) z)
        (Complex.reCLM.contDiff.mul (contDiff_iterD a b hrf_cd))
        (contDiff_const.mul (contDiff_iterD (a - 1) b hrf_cd))
      have ht2 : (a : ℝ) * l2Norm (Metric.ball 0 ρ') (iterD (a - 1) b (fun w => w.re * f w)) ≤
          2 * (Q * ((k : ℝ) * aWeight (k - 1))) + Q * ((k : ℝ) ^ 2 * aWeight (k - 2)) := by
        rw [show iterD (a - 1) b (fun w => w.re * f w) =
          fun z => z.re * iterD (a - 1) b f z + if 1 ≤ a - 1 then ((a - 1 : ℕ) : ℝ) * iterD (a - 1 - 1) b f z else 0 from
          funext fun z => iterD_re_mul (a - 1) b hf z]
        have h1 := (l2Norm_mul_le_sup (by norm_num : (0 : ℝ) ≤ 2) (contDiff_iterD (a - 1) b hf)
          Complex.reCLM.contDiff (fun w hw => (hre_bd w (Metric.ball_subset_ball hρ'_lt.le hw)).1)).trans
          (mul_le_mul_of_nonneg_left (hbase_bd (k - 1) (a - 1) b (by omega) (by omega)) (by norm_num))
        have h1e : l2Norm (Metric.ball 0 ρ') (fun z => z.re * iterD (a - 1) b f z) ≤ 2 * (Q * aWeight (k - 1)) := by
          rw [show (fun z : ℂ => z.re * iterD (a - 1) b f z) = fun z => iterD (a - 1) b f z * Complex.reCLM z from funext fun _ => mul_comm _ _]
          exact h1.trans_eq (by dsimp only [Q]; ring)
        have ha_le : (a : ℝ) ≤ k := by exact_mod_cast (show a ≤ k by omega)
        by_cases ha2 : 1 ≤ a - 1
        · simp only [ha2, ↓reduceIte]
          have hadd2 := l2Norm_add_le (z₀ := 0) (R := ρ')
            (f := fun z : ℂ => z.re * iterD (a - 1) b f z)
            (g := fun z : ℂ => ((a - 1 : ℕ) : ℝ) * iterD (a - 1 - 1) b f z)
            (Complex.reCLM.contDiff.mul (contDiff_iterD (a - 1) b hf))
            (contDiff_const.mul (contDiff_iterD (a - 1 - 1) b hf))
          have h2e : (a : ℝ) * (((a - 1 : ℕ) : ℝ) * l2Norm (Metric.ball 0 ρ') (iterD (a - 1 - 1) b f)) ≤
              Q * ((k : ℝ) ^ 2 * aWeight (k - 2)) := by
            have h2 := hbase_bd (k - 2) (a - 1 - 1) b (by omega) (by omega)
            have ha1_le : ((a - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (show a - 1 ≤ k by omega)
            have hm := mul_le_mul ha_le (mul_le_mul ha1_le h2 (l2Norm_nonneg _ _) (Nat.cast_nonneg k))
              (mul_nonneg (Nat.cast_nonneg _) (l2Norm_nonneg _ _)) (Nat.cast_nonneg k)
            exact hm.trans_eq (by dsimp only [Q]; ring)
          have hm1 : (a : ℝ) * l2Norm (Metric.ball 0 ρ') (fun z => z.re * iterD (a - 1) b f z) ≤
              2 * (Q * ((k : ℝ) * aWeight (k - 1))) := by
            have := mul_le_mul ha_le h1e (l2Norm_nonneg _ _) (Nat.cast_nonneg k)
            linarith
          refine (mul_le_mul_of_nonneg_left hadd2 (Nat.cast_nonneg a)).trans ?_
          rw [l2Norm_const_mul, abs_of_nonneg (Nat.cast_nonneg (a - 1))]; linarith
        · simp only [ha2, ↓reduceIte, add_zero]
          have hm1 : (a : ℝ) * l2Norm (Metric.ball 0 ρ') (fun z => z.re * iterD (a - 1) b f z) ≤
              2 * (Q * ((k : ℝ) * aWeight (k - 1))) := by
            have := mul_le_mul ha_le h1e (l2Norm_nonneg _ _) (Nat.cast_nonneg k)
            linarith
          linarith
      refine hadd.trans ?_; rw [l2Norm_const_mul, abs_of_nonneg (Nat.cast_nonneg a)]
      linarith
    · simp only [ha, ↓reduceIte, add_zero]; linarith
  have him_branch : l2Norm (Metric.ball 0 ρ') (iterD a b (fun z => z.im * (z.im * f z))) ≤ 400 * Q * aWeight m := by
    rw [funext fun z => iterD_im_mul a b hif_cd z]
    have ht1 : l2Norm (Metric.ball 0 ρ') (fun z => z.im * iterD a b (fun w => w.im * f w) z) ≤
        2 * (2 * (Q * aWeight k) + 2 * (Q * ((k : ℝ) * aWeight (k - 1)))) := by
      have hsub := l2Norm_mul_le_sup (by norm_num : (0 : ℝ) ≤ 2) (contDiff_iterD a b hif_cd)
        Complex.imCLM.contDiff (fun w hw => (hre_bd w (Metric.ball_subset_ball hρ'_lt.le hw)).2)
      rw [show (fun z : ℂ => z.im * iterD a b (fun w => w.im * f w) z) =
          fun z => iterD a b (fun w => w.im * f w) z * Complex.imCLM z from funext fun _ => mul_comm _ _]
      refine hsub.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [funext fun z => iterD_im_mul a b hf z]
      have h1 := (l2Norm_mul_le_sup (by norm_num : (0 : ℝ) ≤ 2) (contDiff_iterD a b hf)
        Complex.imCLM.contDiff (fun w hw => (hre_bd w (Metric.ball_subset_ball hρ'_lt.le hw)).2)).trans
        (mul_le_mul_of_nonneg_left (hbase_bd k a b hab le_rfl) (by norm_num))
      have h1' : l2Norm (Metric.ball 0 ρ') (fun z => z.im * iterD a b f z) ≤ 2 * (Q * aWeight k) := by
        rw [show (fun z : ℂ => z.im * iterD a b f z) = fun z => iterD a b f z * Complex.imCLM z from funext fun _ => mul_comm _ _]
        exact h1.trans_eq (by dsimp only [Q]; ring)
      by_cases hb : 1 ≤ b
      · simp only [hb, ↓reduceIte]
        have hadd := l2Norm_add_le (z₀ := 0) (R := ρ')
          (f := fun z : ℂ => z.im * iterD a b f z)
          (g := fun z : ℂ => (b : ℝ) * iterD a (b - 1) f z) (Complex.imCLM.contDiff.mul (contDiff_iterD a b hf))
          (contDiff_const.mul (contDiff_iterD a (b - 1) hf))
        have h2' : (b : ℝ) * l2Norm (Metric.ball 0 ρ') (iterD a (b - 1) f) ≤ Q * ((k : ℝ) * aWeight (k - 1)) := by
          have h2 := hbase_bd (k - 1) a (b - 1) (by omega) (by omega)
          have hb_le : (b : ℝ) ≤ k := by exact_mod_cast (show b ≤ k by omega)
          have hm := mul_le_mul hb_le h2 (l2Norm_nonneg _ _) (Nat.cast_nonneg k)
          exact hm.trans_eq (by dsimp only [Q]; ring)
        refine hadd.trans ?_
        rw [l2Norm_const_mul, abs_of_nonneg (Nat.cast_nonneg b)]
        linarith
      · simp only [hb, ↓reduceIte, add_zero]
        linarith
    by_cases hb : 1 ≤ b
    · simp only [hb, ↓reduceIte]
      have hadd := l2Norm_add_le (z₀ := 0) (R := ρ')
        (f := fun z : ℂ => z.im * iterD a b (fun w => w.im * f w) z)
        (g := fun z : ℂ => (b : ℝ) * iterD a (b - 1) (fun w => w.im * f w) z)
        (Complex.imCLM.contDiff.mul (contDiff_iterD a b hif_cd))
        (contDiff_const.mul (contDiff_iterD a (b - 1) hif_cd))
      have ht2 : (b : ℝ) * l2Norm (Metric.ball 0 ρ') (iterD a (b - 1) (fun w => w.im * f w)) ≤
          2 * (Q * ((k : ℝ) * aWeight (k - 1))) + Q * ((k : ℝ) ^ 2 * aWeight (k - 2)) := by
        rw [show iterD a (b - 1) (fun w => w.im * f w) =
          fun z => z.im * iterD a (b - 1) f z + if 1 ≤ b - 1 then ((b - 1 : ℕ) : ℝ) * iterD a (b - 1 - 1) f z else 0 from
          funext fun z => iterD_im_mul a (b - 1) hf z]
        have h1 := (l2Norm_mul_le_sup (by norm_num : (0 : ℝ) ≤ 2) (contDiff_iterD a (b - 1) hf)
          Complex.imCLM.contDiff (fun w hw => (hre_bd w (Metric.ball_subset_ball hρ'_lt.le hw)).2)).trans
          (mul_le_mul_of_nonneg_left (hbase_bd (k - 1) a (b - 1) (by omega) (by omega)) (by norm_num))
        have h1e : l2Norm (Metric.ball 0 ρ') (fun z => z.im * iterD a (b - 1) f z) ≤ 2 * (Q * aWeight (k - 1)) := by
          rw [show (fun z : ℂ => z.im * iterD a (b - 1) f z) = fun z => iterD a (b - 1) f z * Complex.imCLM z from funext fun _ => mul_comm _ _]
          exact h1.trans_eq (by dsimp only [Q]; ring)
        have hb_le : (b : ℝ) ≤ k := by exact_mod_cast (show b ≤ k by omega)
        by_cases hb2 : 1 ≤ b - 1
        · simp only [hb2, ↓reduceIte]
          have hadd2 := l2Norm_add_le (z₀ := 0) (R := ρ')
            (f := fun z : ℂ => z.im * iterD a (b - 1) f z)
            (g := fun z : ℂ => ((b - 1 : ℕ) : ℝ) * iterD a (b - 1 - 1) f z)
            (Complex.imCLM.contDiff.mul (contDiff_iterD a (b - 1) hf))
            (contDiff_const.mul (contDiff_iterD a (b - 1 - 1) hf))
          have h2e : (b : ℝ) * (((b - 1 : ℕ) : ℝ) * l2Norm (Metric.ball 0 ρ') (iterD a (b - 1 - 1) f)) ≤
              Q * ((k : ℝ) ^ 2 * aWeight (k - 2)) := by
            have h2 := hbase_bd (k - 2) a (b - 1 - 1) (by omega) (by omega)
            have hb1_le : ((b - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (show b - 1 ≤ k by omega)
            have hm := mul_le_mul hb_le (mul_le_mul hb1_le h2 (l2Norm_nonneg _ _) (Nat.cast_nonneg k))
              (mul_nonneg (Nat.cast_nonneg _) (l2Norm_nonneg _ _)) (Nat.cast_nonneg k)
            exact hm.trans_eq (by dsimp only [Q]; ring)
          have hm1 : (b : ℝ) * l2Norm (Metric.ball 0 ρ') (fun z => z.im * iterD a (b - 1) f z) ≤
              2 * (Q * ((k : ℝ) * aWeight (k - 1))) := by
            have := mul_le_mul hb_le h1e (l2Norm_nonneg _ _) (Nat.cast_nonneg k)
            linarith
          refine (mul_le_mul_of_nonneg_left hadd2 (Nat.cast_nonneg b)).trans ?_
          rw [l2Norm_const_mul, abs_of_nonneg (Nat.cast_nonneg (b - 1))]; linarith
        · simp only [hb2, ↓reduceIte, add_zero]
          have hm1 : (b : ℝ) * l2Norm (Metric.ball 0 ρ') (fun z => z.im * iterD a (b - 1) f z) ≤
              2 * (Q * ((k : ℝ) * aWeight (k - 1))) := by
            have := mul_le_mul hb_le h1e (l2Norm_nonneg _ _) (Nat.cast_nonneg k)
            linarith
          linarith
      refine hadd.trans ?_; rw [l2Norm_const_mul, abs_of_nonneg (Nat.cast_nonneg b)]
      linarith
    · simp only [hb, ↓reduceIte, add_zero]; linarith
  have hrew_goal : 400 * Real.exp 1 * K * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m = 400 * Q * aWeight m := by
    dsimp only [Q]; ring
  rw [hrew_goal]; exact ⟨hre_branch, him_branch⟩

lemma lin_grad_step_bound {K A ρ ρ' : ℝ} (hK1 : 1 ≤ K) (hA1 : 1 ≤ A)
    (hd_pos : 0 < 2 - ρ) (hd_le1 : 2 - ρ ≤ 1) (hρ'_lt : ρ' < 2)
    {m k : ℕ} (hk1 : 1 ≤ k) (hmk : m = k + 2)
    {g : ℂ → ℝ} (hg : ContDiff ℝ sm g)
    (hL2 : ∀ s : ℕ, s < m → ∀ a' b' : ℕ, a' + b' = s →
      l2Norm (Metric.ball 0 ρ') (iterD a' b' g) ≤
        Real.exp 1 * K * A ^ (s - 2) * aWeight s / (2 - ρ) ^ s)
    (a b : ℕ) (hab : a + b = k) :
    let M := Real.exp 3 * K ^ 3 * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m
    l2Norm (Metric.ball 0 ρ') (iterD a b (fun w => w.im * dx g w)) ≤ 100 * M ∧
    l2Norm (Metric.ball 0 ρ') (iterD a b (fun w => w.re * dy g w)) ≤ 100 * M := by
  intro M
  have hre_bd : ∀ w ∈ Metric.ball (0 : ℂ) 2, |w.re| ≤ 2 ∧ |w.im| ≤ 2 := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact ⟨(Complex.abs_re_le_norm w).trans hw.le, (Complex.abs_im_le_norm w).trans hw.le⟩
  have hK_nn : 0 ≤ K := le_trans zero_le_one hK1
  have hK_le : K ≤ K ^ 3 := by nlinarith [sq_nonneg K]
  have he_le : Real.exp 1 ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
  have heK : Real.exp 1 * K ≤ Real.exp 3 * K ^ 3 :=
    mul_le_mul he_le hK_le hK_nn (Real.exp_pos 3).le
  have hA_nn : 0 ≤ A := le_trans zero_le_one hA1
  have hM_nn : 0 ≤ M :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 3).le (pow_nonneg hK_nn 3))
      (pow_nonneg hA_nn (m - 3))) (aWeight_pos m).le) (pow_nonneg hd_pos.le m)
  have hAw1' : aWeight (k + 1) ≤ 16 * aWeight m := by rw [hmk]; exact aWeight_succ_le_16 k hk1
  have hAw2' : ((k : ℝ) + 1) * aWeight k ≤ 16 * aWeight m := by rw [hmk]; exact aWeight_succ_mul_le_16 k hk1
  have hAp1 : A ^ (k + 1 - 2) = A ^ (m - 3) := by congr 1; omega
  have hdp1 : 1 / (2 - ρ) ^ (k + 1) ≤ 1 / (2 - ρ) ^ m :=
    div_le_div_of_nonneg_left zero_le_one (pow_pos hd_pos m)
      (pow_le_pow_of_le_one hd_pos.le hd_le1 (by omega))
  have hAp2 : A ^ (k - 2) ≤ A ^ (m - 3) := pow_le_pow_right₀ hA1 (by omega)
  have hdp2 : 1 / (2 - ρ) ^ k ≤ 1 / (2 - ρ) ^ m :=
    div_le_div_of_nonneg_left zero_le_one (pow_pos hd_pos m)
      (pow_le_pow_of_le_one hd_pos.le hd_le1 (by omega))
  have hbd1 : ∀ X : ℝ, X ≤ 2 * (Real.exp 1 * K * A ^ (k + 1 - 2) * aWeight (k + 1) / (2 - ρ) ^ (k + 1)) →
      X ≤ 32 * M := fun X hX => by
    have h1 : Real.exp 1 * K * A ^ (k + 1 - 2) * aWeight (k + 1) / (2 - ρ) ^ (k + 1) =
        (Real.exp 1 * K) * A ^ (m - 3) * aWeight (k + 1) * (1 / (2 - ρ) ^ (k + 1)) := by
      rw [hAp1]; ring
    have h2 : (Real.exp 1 * K) * A ^ (m - 3) * aWeight (k + 1) * (1 / (2 - ρ) ^ (k + 1)) ≤
        (Real.exp 3 * K ^ 3) * A ^ (m - 3) * (16 * aWeight m) * (1 / (2 - ρ) ^ m) := by
      have ha1 := mul_le_mul_of_nonneg_right heK (pow_nonneg hA_nn (m - 3))
      have ha2 := mul_le_mul ha1 hAw1' (aWeight_pos (k + 1)).le (mul_nonneg (mul_nonneg (Real.exp_pos 3).le (pow_nonneg hK_nn 3)) (pow_nonneg hA_nn (m - 3)))
      exact mul_le_mul ha2 hdp1 (div_nonneg zero_le_one (pow_nonneg hd_pos.le _))
        (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 3).le (pow_nonneg hK_nn 3)) (pow_nonneg hA_nn (m - 3))) (mul_nonneg (by norm_num) (aWeight_pos m).le))
    have h3 : 2 * ((Real.exp 3 * K ^ 3) * A ^ (m - 3) * (16 * aWeight m) * (1 / (2 - ρ) ^ m)) = 32 * M := by
      dsimp only [M]; ring
    linarith
  have hbd2 : ∀ X : ℝ, X ≤ ((k : ℝ) + 1) * (Real.exp 1 * K * A ^ (k - 2) * aWeight k / (2 - ρ) ^ k) →
      X ≤ 16 * M := fun X hX => by
    have h1 : ((k : ℝ) + 1) * (Real.exp 1 * K * A ^ (k - 2) * aWeight k / (2 - ρ) ^ k) =
        (Real.exp 1 * K) * A ^ (k - 2) * (((k : ℝ) + 1) * aWeight k) * (1 / (2 - ρ) ^ k) := by ring
    have h2 : (Real.exp 1 * K) * A ^ (k - 2) * (((k : ℝ) + 1) * aWeight k) * (1 / (2 - ρ) ^ k) ≤
        (Real.exp 3 * K ^ 3) * A ^ (m - 3) * (16 * aWeight m) * (1 / (2 - ρ) ^ m) := by
      have ha1 := mul_le_mul heK hAp2 (pow_nonneg hA_nn (k - 2)) (mul_nonneg (Real.exp_pos 3).le (pow_nonneg hK_nn 3))
      have ha2 := mul_le_mul ha1 hAw2' (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) (aWeight_pos k).le)
        (mul_nonneg (mul_nonneg (Real.exp_pos 3).le (pow_nonneg hK_nn 3)) (pow_nonneg hA_nn (m - 3)))
      exact mul_le_mul ha2 hdp2 (div_nonneg zero_le_one (pow_nonneg hd_pos.le _))
        (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 3).le (pow_nonneg hK_nn 3)) (pow_nonneg hA_nn (m - 3))) (mul_nonneg (by norm_num) (aWeight_pos m).le))
    have h3 : (Real.exp 3 * K ^ 3) * A ^ (m - 3) * (16 * aWeight m) * (1 / (2 - ρ) ^ m) = 16 * M := by
      dsimp only [M]; ring
    linarith
  have hdy_eq : ∀ a' b' : ℕ, iterD a' b' (dy g) = iterD a' (b' + 1) g := fun a' b' => by
    induction a' generalizing b' with
    | zero =>
      induction b' with
      | zero => rfl
      | succ b' ihb =>
        funext z; change dy (iterD 0 b' (dy g)) z = dy (iterD 0 (b' + 1) g) z; rw [ihb]
    | succ a' iha => funext z; change dx (iterD a' b' (dy g)) z = dx (iterD a' (b' + 1) g) z; rw [iha b']
  constructor
  · rw [funext fun z => iterD_im_mul a b (contDiff_dx hg) z]
    have h1_raw := hL2 (k + 1) (by omega) (a + 1) b (by omega)
    rw [iterD_dx_comm a b hg] at h1_raw
    have h1e : l2Norm (Metric.ball 0 ρ') (fun z => z.im * iterD a b (dx g) z) ≤ 32 * M := by
      rw [show (fun z : ℂ => z.im * iterD a b (dx g) z) = fun z => iterD a b (dx g) z * Complex.imCLM z from
        funext fun _ => mul_comm _ _]
      exact hbd1 _ ((l2Norm_mul_le_sup (by norm_num : (0 : ℝ) ≤ 2) (contDiff_iterD a b (contDiff_dx hg))
        Complex.imCLM.contDiff (fun w hw => (hre_bd w (Metric.ball_subset_ball hρ'_lt.le hw)).2)).trans
        (mul_le_mul_of_nonneg_left h1_raw (by norm_num)))
    by_cases hb : 1 ≤ b
    · simp only [hb, ↓reduceIte]
      have hadd := l2Norm_add_le (z₀ := 0) (R := ρ')
        (f := fun z : ℂ => z.im * iterD a b (dx g) z)
        (g := fun z : ℂ => (b : ℝ) * iterD a (b - 1) (dx g) z)
        (Complex.imCLM.contDiff.mul (contDiff_iterD a b (contDiff_dx hg)))
        (contDiff_const.mul (contDiff_iterD a (b - 1) (contDiff_dx hg)))
      have h2 := hL2 k (by omega) (a + 1) (b - 1) (by omega)
      rw [iterD_dx_comm a (b - 1) hg] at h2
      have hb_le : (b : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show b ≤ k + 1 by omega)
      have h2e := hbd2 _ (mul_le_mul hb_le h2 (l2Norm_nonneg _ _) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      refine hadd.trans ?_; rw [l2Norm_const_mul, abs_of_nonneg (Nat.cast_nonneg b)]; linarith
    · simp only [hb, ↓reduceIte, add_zero]; linarith
  · rw [funext fun z => iterD_re_mul a b (contDiff_dy hg) z]
    have h1_raw := hL2 (k + 1) (by omega) a (b + 1) (by omega)
    rw [← hdy_eq a b] at h1_raw
    have h1e : l2Norm (Metric.ball 0 ρ') (fun z => z.re * iterD a b (dy g) z) ≤ 32 * M := by
      rw [show (fun z : ℂ => z.re * iterD a b (dy g) z) = fun z => iterD a b (dy g) z * Complex.reCLM z from
        funext fun _ => mul_comm _ _]
      exact hbd1 _ ((l2Norm_mul_le_sup (by norm_num : (0 : ℝ) ≤ 2) (contDiff_iterD a b (contDiff_dy hg))
        Complex.reCLM.contDiff (fun w hw => (hre_bd w (Metric.ball_subset_ball hρ'_lt.le hw)).1)).trans
        (mul_le_mul_of_nonneg_left h1_raw (by norm_num)))
    by_cases ha : 1 ≤ a
    · simp only [ha, ↓reduceIte]
      have hadd := l2Norm_add_le (z₀ := 0) (R := ρ')
        (f := fun z : ℂ => z.re * iterD a b (dy g) z)
        (g := fun z : ℂ => (a : ℝ) * iterD (a - 1) b (dy g) z)
        (Complex.reCLM.contDiff.mul (contDiff_iterD a b (contDiff_dy hg)))
        (contDiff_const.mul (contDiff_iterD (a - 1) b (contDiff_dy hg)))
      have h2 := hL2 k (by omega) (a - 1) (b + 1) (by omega)
      rw [← hdy_eq (a - 1) b] at h2
      have ha_le : (a : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show a ≤ k + 1 by omega)
      have h2e := hbd2 _ (mul_le_mul ha_le h2 (l2Norm_nonneg _ _) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      refine hadd.trans ?_; rw [l2Norm_const_mul, abs_of_nonneg (Nat.cast_nonneg a)]; linarith
    · simp only [ha, ↓reduceIte, add_zero]; linarith

lemma lap_rhs_step_bound {c_pot K A ρ ρ' σ : ℝ} (hc_pos : 0 < c_pot)
    (hK1 : 1 ≤ K) (hA1 : 1 ≤ A) (hd_pos : 0 < 2 - ρ) (hd_le1 : 2 - ρ ≤ 1)
    (hρ'_lt : ρ' < 2) (hσ : |σ| = 1) {m k : ℕ} (hk1 : 1 ≤ k) (hmk : m = k + 2)
    {f g : ℂ → ℝ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g)
    (hL2f : ∀ s : ℕ, s < m → ∀ a' b' : ℕ, a' + b' = s →
      l2Norm (Metric.ball 0 ρ') (iterD a' b' f) ≤
        Real.exp 1 * K * A ^ (s - 2) * aWeight s / (2 - ρ) ^ s)
    (hL2g : ∀ s : ℕ, s < m → ∀ a' b' : ℕ, a' + b' = s →
      l2Norm (Metric.ball 0 ρ') (iterD a' b' g) ≤
        Real.exp 1 * K * A ^ (s - 2) * aWeight s / (2 - ρ) ^ s)
    (hlap : ∀ z, lap f z =
      (σ * (z.im * dx g z) - σ * (z.re * dy g z)) +
      ((1 / 4 : ℝ) * (z.re * (z.re * f z)) + (1 / 4 : ℝ) * (z.im * (z.im * f z))) -
      c_pot * f z + c_pot * (f z * (f z * f z) + f z * (g z * g z)))
    (a b : ℕ) (hab : a + b = k)
    (hB_t6 : l2Norm (Metric.ball 0 ρ') (iterD a b (fun z => f z * (f z * f z))) ≤
      10 ^ 11 * Real.exp 3 * K ^ 3 * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m)
    (hB_t7 : l2Norm (Metric.ball 0 ρ') (iterD a b (fun z => f z * (g z * g z))) ≤
      10 ^ 11 * Real.exp 3 * K ^ 3 * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m) :
    l2Norm (Metric.ball 0 ρ') (lap (iterD a b f)) ≤
      (10 ^ 12 * (1 + c_pot) * K ^ 3 * Real.exp 3) * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m := by
  rw [iterD_lap_comm a b hf, funext hlap]
  have hcd1 : ContDiff ℝ sm (fun z => σ * (z.im * dx g z)) :=
    contDiff_const.mul (Complex.imCLM.contDiff.mul (contDiff_dx hg))
  have hcd2 : ContDiff ℝ sm (fun z => σ * (z.re * dy g z)) :=
    contDiff_const.mul (Complex.reCLM.contDiff.mul (contDiff_dy hg))
  have hcd3 : ContDiff ℝ sm (fun z => (1 / 4 : ℝ) * (z.re * (z.re * f z))) :=
    contDiff_const.mul (Complex.reCLM.contDiff.mul (Complex.reCLM.contDiff.mul hf))
  have hcd4 : ContDiff ℝ sm (fun z => (1 / 4 : ℝ) * (z.im * (z.im * f z))) :=
    contDiff_const.mul (Complex.imCLM.contDiff.mul (Complex.imCLM.contDiff.mul hf))
  have hcd5 : ContDiff ℝ sm (fun z => c_pot * f z) := contDiff_const.mul hf
  have hcd6 : ContDiff ℝ sm (fun z => f z * (f z * f z)) := hf.mul (hf.mul hf)
  have hcd7 : ContDiff ℝ sm (fun z => f z * (g z * g z)) := hf.mul (hg.mul hg)
  have hcd1_i : ContDiff ℝ sm (fun z => z.im * dx g z) := Complex.imCLM.contDiff.mul (contDiff_dx hg)
  have hcd2_i : ContDiff ℝ sm (fun z => z.re * dy g z) := Complex.reCLM.contDiff.mul (contDiff_dy hg)
  have hcd3_i : ContDiff ℝ sm (fun z => z.re * (z.re * f z)) := Complex.reCLM.contDiff.mul (Complex.reCLM.contDiff.mul hf)
  have hcd4_i : ContDiff ℝ sm (fun z => z.im * (z.im * f z)) := Complex.imCLM.contDiff.mul (Complex.imCLM.contDiff.mul hf)
  rw [iterD_add a b (((hcd1.sub hcd2).add (hcd3.add hcd4)).sub hcd5) (contDiff_const.mul (hcd6.add hcd7)),
      iterD_sub a b ((hcd1.sub hcd2).add (hcd3.add hcd4)) hcd5,
      iterD_add a b (hcd1.sub hcd2) (hcd3.add hcd4),
      iterD_sub a b hcd1 hcd2, iterD_add a b hcd3 hcd4,
      iterD_const_mul a b c_pot (hcd6.add hcd7), iterD_add a b hcd6 hcd7,
      iterD_const_mul a b σ hcd1_i, iterD_const_mul a b σ hcd2_i,
      iterD_const_mul a b (1 / 4) hcd3_i, iterD_const_mul a b (1 / 4) hcd4_i,
      iterD_const_mul a b c_pot hf]
  set M := Real.exp 3 * K ^ 3 * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m
  have hK_nn : 0 ≤ K := le_trans zero_le_one hK1
  have hA_nn : 0 ≤ A := le_trans zero_le_one hA1
  have hM_nn : 0 ≤ M :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 3).le (pow_nonneg hK_nn 3))
      (pow_nonneg hA_nn (m - 3))) (aWeight_pos m).le) (pow_nonneg hd_pos.le m)
  have heK : Real.exp 1 * K ≤ Real.exp 3 * K ^ 3 :=
    mul_le_mul (Real.exp_le_exp.mpr (by norm_num)) (by nlinarith [sq_nonneg K]) hK_nn (Real.exp_pos 3).le
  obtain ⟨hl1, hl2⟩ := lin_grad_step_bound hK1 hA1 hd_pos hd_le1 hρ'_lt hk1 hmk hg hL2g a b hab
  have hB_t1 : l2Norm (Metric.ball 0 ρ') (fun z => σ * iterD a b (fun w => w.im * dx g w) z) ≤ 100 * M := by
    rw [l2Norm_const_mul, hσ, one_mul]; exact hl1
  have hB_t2 : l2Norm (Metric.ball 0 ρ') (fun z => σ * iterD a b (fun w => w.re * dy g w) z) ≤ 100 * M := by
    rw [l2Norm_const_mul, hσ, one_mul]; exact hl2
  obtain ⟨hq1, hq2⟩ := quad_step_bound hK1 hA1 hd_pos hd_le1 hρ'_lt hk1 hmk hf hL2f a b hab
  have hfac_q : 0 ≤ A ^ (m - 3) * aWeight m / (2 - ρ) ^ m :=
    div_nonneg (mul_nonneg (pow_nonneg hA_nn (m - 3)) (aWeight_pos m).le) (pow_nonneg hd_pos.le m)
  have hq_le : 400 * Real.exp 1 * K * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m ≤ 400 * M := by
    calc 400 * Real.exp 1 * K * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m
        = 400 * (Real.exp 1 * K) * (A ^ (m - 3) * aWeight m / (2 - ρ) ^ m) := by ring
      _ ≤ 400 * (Real.exp 3 * K ^ 3) * (A ^ (m - 3) * aWeight m / (2 - ρ) ^ m) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heK (by norm_num)) hfac_q
      _ = 400 * M := by dsimp only [M]; ring
  have hB_t3 : l2Norm (Metric.ball 0 ρ') (fun z => (1 / 4 : ℝ) * iterD a b (fun w => w.re * (w.re * f w)) z) ≤ 100 * M := by
    rw [l2Norm_const_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; linarith [hq1, hq_le]
  have hB_t4 : l2Norm (Metric.ball 0 ρ') (fun z => (1 / 4 : ℝ) * iterD a b (fun w => w.im * (w.im * f w)) z) ≤ 100 * M := by
    rw [l2Norm_const_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; linarith [hq2, hq_le]
  have hB_t5 : l2Norm (Metric.ball 0 ρ') (fun z => c_pot * iterD a b f z) ≤ 16 * c_pot * M := by
    rw [l2Norm_const_mul, abs_of_nonneg hc_pos.le]
    have h0 := hL2f k (by omega) a b hab
    have hAp : A ^ (k - 2) ≤ A ^ (m - 3) := pow_le_pow_right₀ hA1 (by omega)
    have hdp : 1 / (2 - ρ) ^ k ≤ 1 / (2 - ρ) ^ m :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos hd_pos m)
        (pow_le_pow_of_le_one hd_pos.le hd_le1 (by omega))
    have hAw0' : aWeight k ≤ 16 * aWeight m := by rw [hmk]; exact aWeight_le_16_add_two k hk1
    have h0' : l2Norm (Metric.ball 0 ρ') (iterD a b f) ≤ 16 * M := by
      have ha1 := mul_le_mul heK hAp (pow_nonneg hA_nn (k - 2)) (mul_nonneg (Real.exp_pos 3).le (pow_nonneg hK_nn 3))
      have ha2 := mul_le_mul ha1 hAw0' (aWeight_pos k).le (mul_nonneg (mul_nonneg (Real.exp_pos 3).le (pow_nonneg hK_nn 3)) (pow_nonneg hA_nn (m - 3)))
      have ha3 := mul_le_mul ha2 hdp (div_nonneg zero_le_one (pow_nonneg hd_pos.le _))
        (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 3).le (pow_nonneg hK_nn 3)) (pow_nonneg hA_nn (m - 3))) (mul_nonneg (by norm_num) (aWeight_pos m).le))
      calc l2Norm (Metric.ball 0 ρ') (iterD a b f)
          ≤ (Real.exp 1 * K) * A ^ (k - 2) * aWeight k * (1 / (2 - ρ) ^ k) := h0.trans_eq (by ring)
        _ ≤ (Real.exp 3 * K ^ 3) * A ^ (m - 3) * (16 * aWeight m) * (1 / (2 - ρ) ^ m) := ha3
        _ = 16 * M := by dsimp only [M]; ring
    nlinarith
  have hc1 : ContDiff ℝ sm (fun z => σ * iterD a b (fun w => w.im * dx g w) z) :=
    contDiff_const.mul (contDiff_iterD a b (Complex.imCLM.contDiff.mul (contDiff_dx hg)))
  have hc2 : ContDiff ℝ sm (fun z => σ * iterD a b (fun w => w.re * dy g w) z) :=
    contDiff_const.mul (contDiff_iterD a b (Complex.reCLM.contDiff.mul (contDiff_dy hg)))
  have hc3 : ContDiff ℝ sm (fun z => (1 / 4 : ℝ) * iterD a b (fun w => w.re * (w.re * f w)) z) :=
    contDiff_const.mul (contDiff_iterD a b (Complex.reCLM.contDiff.mul (Complex.reCLM.contDiff.mul hf)))
  have hc4 : ContDiff ℝ sm (fun z => (1 / 4 : ℝ) * iterD a b (fun w => w.im * (w.im * f w)) z) :=
    contDiff_const.mul (contDiff_iterD a b (Complex.imCLM.contDiff.mul (Complex.imCLM.contDiff.mul hf)))
  have hc5 : ContDiff ℝ sm (fun z => c_pot * iterD a b f z) := contDiff_const.mul (contDiff_iterD a b hf)
  have hc6 : ContDiff ℝ sm (iterD a b (fun z => f z * (f z * f z))) := contDiff_iterD a b hcd6
  have hc7 : ContDiff ℝ sm (iterD a b (fun z => f z * (g z * g z))) := contDiff_iterD a b hcd7
  have htri := l2Norm_add_le (z₀ := 0) (R := ρ') (((hc1.sub hc2).add (hc3.add hc4)).sub hc5)
    ((contDiff_const (c := c_pot)).mul (hc6.add hc7))
  have htri2 := l2Norm_sub_le (z₀ := 0) (R := ρ') ((hc1.sub hc2).add (hc3.add hc4)) hc5
  have htri3 := l2Norm_add_le (z₀ := 0) (R := ρ') (hc1.sub hc2) (hc3.add hc4)
  have htri4 := l2Norm_sub_le (z₀ := 0) (R := ρ') hc1 hc2
  have htri5 := l2Norm_add_le (z₀ := 0) (R := ρ') hc3 hc4
  have htri6 := l2Norm_add_le (z₀ := 0) (R := ρ') hc6 hc7
  rw [l2Norm_const_mul, abs_of_nonneg hc_pos.le] at htri
  have h6' : l2Norm (Metric.ball 0 ρ') (iterD a b (fun z => f z * (f z * f z))) ≤ 10 ^ 11 * M :=
    hB_t6.trans_eq (by dsimp only [M]; ring)
  have h7' : l2Norm (Metric.ball 0 ρ') (iterD a b (fun z => f z * (g z * g z))) ≤ 10 ^ 11 * M :=
    hB_t7.trans_eq (by dsimp only [M]; ring)
  have hgoal_eq : (10 ^ 12 * (1 + c_pot) * K ^ 3 * Real.exp 3) * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m =
      10 ^ 12 * (1 + c_pot) * M := by dsimp only [M]; ring
  rw [hgoal_eq]; nlinarith

lemma cacc_finish_step {c_pot C_c K A ρ ρ' δ : ℝ}
    (hc_pos : 0 < c_pot) (hCc1 : 1 ≤ C_c) (hK1 : 1 ≤ K) (hA1 : 1 ≤ A)
    (hA_big : 10 ^ 13 * (1 + C_c + c_pot) * K ^ 2 * Real.exp 3 ≤ A)
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < ρ') (hδ_eq : ρ' - ρ = δ)
    (hd_pos : 0 < 2 - ρ) (_hd_le1 : 2 - ρ ≤ 1)
    {m k : ℕ} (hk1 : 1 ≤ k) (hmk : m = k + 2) (hδ_def : δ = (2 - ρ) / (m + 1 : ℝ))
    (hcacc : ∀ {z₀ : ℂ} {r R : ℝ} (_hr : 0 ≤ r) (_h : r < R) {g : ℂ → ℝ}, ContDiff ℝ sm g →
      l2Norm (Metric.ball z₀ r) (dx (dx g)) ≤
        2 * l2Norm (Metric.ball z₀ R) (lap g) +
        C_c / (R - r) * (l2Norm (Metric.ball z₀ R) (dx g) + l2Norm (Metric.ball z₀ R) (dy g)) +
        C_c / (R - r) ^ 2 * l2Norm (Metric.ball z₀ R) g ∧
      l2Norm (Metric.ball z₀ r) (dx (dy g)) ≤
        2 * l2Norm (Metric.ball z₀ R) (lap g) +
        C_c / (R - r) * (l2Norm (Metric.ball z₀ R) (dx g) + l2Norm (Metric.ball z₀ R) (dy g)) +
        C_c / (R - r) ^ 2 * l2Norm (Metric.ball z₀ R) g ∧
      l2Norm (Metric.ball z₀ r) (dy (dy g)) ≤
        2 * l2Norm (Metric.ball z₀ R) (lap g) +
        C_c / (R - r) * (l2Norm (Metric.ball z₀ R) (dx g) + l2Norm (Metric.ball z₀ R) (dy g)) +
        C_c / (R - r) ^ 2 * l2Norm (Metric.ball z₀ R) g)
    {f : ℂ → ℝ} (hf : ContDiff ℝ sm f)
    (hL2f : ∀ s : ℕ, s < m → ∀ a' b' : ℕ, a' + b' = s →
      l2Norm (Metric.ball 0 ρ') (iterD a' b' f) ≤
        Real.exp 1 * K * A ^ (s - 2) * aWeight s / (2 - ρ) ^ s)
    (a b : ℕ) (hab : a + b = k)
    (hT_lap : l2Norm (Metric.ball 0 ρ') (lap (iterD a b f)) ≤
      (10 ^ 12 * (1 + c_pot) * K ^ 3 * Real.exp 3) * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m)
    (φ : ℂ → ℝ)
    (hφ : φ = dx (dx (iterD a b f)) ∨ φ = dx (dy (iterD a b f)) ∨ φ = dy (dy (iterD a b f))) :
    l2Norm (Metric.ball 0 ρ) φ ≤ K * A ^ k * aWeight m / (2 - ρ) ^ m := by
  have hcc := hcacc (z₀ := 0) hρ_pos.le hρ_lt (contDiff_iterD a b hf)
  rw [hδ_eq] at hcc
  have hle_rhs : l2Norm (Metric.ball 0 ρ) φ ≤
      2 * l2Norm (Metric.ball 0 ρ') (lap (iterD a b f)) +
      C_c / δ * (l2Norm (Metric.ball 0 ρ') (dx (iterD a b f)) +
        l2Norm (Metric.ball 0 ρ') (dy (iterD a b f))) +
      C_c / δ ^ 2 * l2Norm (Metric.ball 0 ρ') (iterD a b f) := by
    rcases hφ with rfl | rfl | rfl
    · exact hcc.1
    · exact hcc.2.1
    · exact hcc.2.2
  have hK_nn : 0 ≤ K := le_trans zero_le_one hK1
  have hA_nn : 0 ≤ A := le_trans zero_le_one hA1
  have hCc_nn : 0 ≤ C_c := le_trans zero_le_one hCc1
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hT_grad : C_c / δ * (l2Norm (Metric.ball 0 ρ') (dx (iterD a b f)) +
      l2Norm (Metric.ball 0 ρ') (dy (iterD a b f))) ≤
      64 * C_c * Real.exp 1 * K * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m := by
    rw [show dx (iterD a b f) = iterD (a + 1) b f from rfl, iterD_dy_comm a b hf]
    have h1 := hL2f (k + 1) (by omega) (a + 1) b (by omega)
    have h2 := hL2f (k + 1) (by omega) a (b + 1) (by omega)
    have hδi : C_c / δ = C_c * (m + 1 : ℝ) / (2 - ρ) := by rw [hδ_def]; field_simp [hd_pos.ne']
    rw [hδi]
    have hm_le : (m + 1 : ℝ) * aWeight (k + 1) ≤ 32 * aWeight m := by
      rw [hmk]
      have hsr : ((k : ℝ) + 1 + 1) * aWeight (k + 1) ≤ 16 * aWeight (k + 2) := by
        simpa [add_assoc] using aWeight_step_ratio (k + 1)
      have hlt : ((k + 2 : ℕ) : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1 + 1) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      push_cast at hlt ⊢; nlinarith [aWeight_pos (k + 1)]
    have hsub : k + 1 - 2 = k - 1 := by omega
    have hdp : 1 / (2 - ρ) * (1 / (2 - ρ) ^ (k + 1)) = 1 / (2 - ρ) ^ m := by
      rw [hmk, pow_succ (2 - ρ) (k + 1)]; field_simp [hd_pos.ne']
    have hAp : A ^ (k - 1) = A ^ (m - 3) := by congr 1; omega
    rw [hsub] at h1 h2
    have hpref_nn : 0 ≤ 2 * C_c * Real.exp 1 * K * A ^ (m - 3) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCc_nn) (Real.exp_pos 1).le) hK_nn)
        (pow_nonneg hA_nn (m - 3))
    calc (C_c * (m + 1 : ℝ) / (2 - ρ)) * (l2Norm (Metric.ball 0 ρ') (iterD (a + 1) b f) +
            l2Norm (Metric.ball 0 ρ') (iterD a (b + 1) f))
        ≤ (C_c * (m + 1 : ℝ) / (2 - ρ)) *
            (2 * (Real.exp 1 * K * A ^ (k - 1) * aWeight (k + 1) / (2 - ρ) ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (mul_nonneg hCc_nn hm1_pos.le) hd_pos.le)
      _ = 2 * C_c * Real.exp 1 * K * A ^ (m - 3) * ((m + 1 : ℝ) * aWeight (k + 1)) * (1 / (2 - ρ) * (1 / (2 - ρ) ^ (k + 1))) := by
          rw [← hAp]; ring
      _ = 2 * C_c * Real.exp 1 * K * A ^ (m - 3) * ((m + 1 : ℝ) * aWeight (k + 1)) * (1 / (2 - ρ) ^ m) := by
          rw [hdp]
      _ ≤ 2 * C_c * Real.exp 1 * K * A ^ (m - 3) * (32 * aWeight m) * (1 / (2 - ρ) ^ m) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le hpref_nn)
            (div_nonneg zero_le_one (pow_nonneg hd_pos.le m))
      _ = 64 * C_c * Real.exp 1 * K * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m := by ring
  have hT_0 : C_c / δ ^ 2 * l2Norm (Metric.ball 0 ρ') (iterD a b f) ≤
      64 * C_c * Real.exp 1 * K * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m := by
    have h0 := hL2f k (by omega) a b hab
    have hδ2 : C_c / δ ^ 2 = C_c * (m + 1 : ℝ) ^ 2 / (2 - ρ) ^ 2 := by rw [hδ_def]; field_simp [hd_pos.ne']
    rw [hδ2]
    have hm_le : (m + 1 : ℝ) ^ 2 * aWeight k ≤ 64 * aWeight m := by
      rw [hmk]
      have hws := aWeight_sum_le k
      have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hsq : (k + 2 + 1 : ℝ) ^ 2 ≤ 4 * (k + 1 : ℝ) ^ 2 := by nlinarith
      push_cast; nlinarith [aWeight_pos k]
    have hdp : 1 / (2 - ρ) ^ 2 * (1 / (2 - ρ) ^ k) ≤ 1 / (2 - ρ) ^ m := by
      rw [hmk, ← mul_div_mul_comm, one_mul, ← pow_add, show 2 + k = k + 2 by omega]
    have hAp : A ^ (k - 2) ≤ A ^ (m - 3) := pow_le_pow_right₀ hA1 (by omega)
    have hpref_nn : 0 ≤ C_c * Real.exp 1 * K := mul_nonneg (mul_nonneg hCc_nn (Real.exp_pos 1).le) hK_nn
    calc (C_c * (m + 1 : ℝ) ^ 2 / (2 - ρ) ^ 2) * l2Norm (Metric.ball 0 ρ') (iterD a b f)
        ≤ (C_c * (m + 1 : ℝ) ^ 2 / (2 - ρ) ^ 2) *
            (Real.exp 1 * K * A ^ (k - 2) * aWeight k / (2 - ρ) ^ k) :=
          mul_le_mul_of_nonneg_left h0 (div_nonneg (mul_nonneg hCc_nn (sq_nonneg _)) (sq_nonneg _))
      _ = (C_c * Real.exp 1 * K) * A ^ (k - 2) * ((m + 1 : ℝ) ^ 2 * aWeight k) *
            (1 / (2 - ρ) ^ 2 * (1 / (2 - ρ) ^ k)) := by ring
      _ ≤ (C_c * Real.exp 1 * K) * A ^ (m - 3) * (64 * aWeight m) * (1 / (2 - ρ) ^ m) := by
          have ha1 := mul_le_mul_of_nonneg_left hAp hpref_nn
          have ha2 := mul_le_mul ha1 hm_le (mul_nonneg (sq_nonneg _) (aWeight_pos k).le)
            (mul_nonneg hpref_nn (pow_nonneg hA_nn (m - 3)))
          exact mul_le_mul ha2 hdp
            (mul_nonneg (div_nonneg zero_le_one (sq_nonneg _)) (div_nonneg zero_le_one (pow_nonneg hd_pos.le k)))
            (mul_nonneg (mul_nonneg hpref_nn (pow_nonneg hA_nn (m - 3))) (mul_nonneg (by norm_num) (aWeight_pos m).le))
      _ = 64 * C_c * Real.exp 1 * K * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m := by ring
  set F := K * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m
  have hF_nn : 0 ≤ F :=
    div_nonneg (mul_nonneg (mul_nonneg hK_nn (pow_nonneg hA_nn (m - 3))) (aWeight_pos m).le) (pow_nonneg hd_pos.le m)
  have hK2 : (1 : ℝ) ≤ K ^ 2 := by nlinarith
  have he13 : Real.exp 1 ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
  have h1' : 2 * l2Norm (Metric.ball 0 ρ') (lap (iterD a b f)) ≤
      2 * 10 ^ 12 * (1 + c_pot) * K ^ 2 * Real.exp 3 * F := by
    have : (10 ^ 12 * (1 + c_pot) * K ^ 3 * Real.exp 3) * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m =
        10 ^ 12 * (1 + c_pot) * K ^ 2 * Real.exp 3 * F := by dsimp only [F]; ring
    linarith
  have h2' : 64 * C_c * Real.exp 1 * K * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m ≤
      64 * C_c * K ^ 2 * Real.exp 3 * F := by
    have hre : 64 * C_c * Real.exp 1 * K * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m =
        64 * C_c * Real.exp 1 * F := by dsimp only [F]; ring
    rw [hre]
    have hcmp : Real.exp 1 ≤ K ^ 2 * Real.exp 3 := by nlinarith [Real.exp_pos 3]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcmp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) hCc_nn)) hF_nn).trans_eq' (by ring) |>.trans_eq (by ring)
  have hsum_le : l2Norm (Metric.ball 0 ρ) φ ≤ (10 ^ 13 * (1 + C_c + c_pot) * K ^ 2 * Real.exp 3) * F := by
    have hK2e : 0 ≤ K ^ 2 * Real.exp 3 * F := mul_nonneg (mul_nonneg (sq_nonneg K) (Real.exp_pos 3).le) hF_nn
    have hsum1 : l2Norm (Metric.ball 0 ρ) φ ≤
        (2 * 10 ^ 12 * (1 + c_pot) + 128 * C_c) * (K ^ 2 * Real.exp 3 * F) := by linarith
    have hcoeff : 2 * 10 ^ 12 * (1 + c_pot) + 128 * C_c ≤ 10 ^ 13 * (1 + C_c + c_pot) := by linarith
    calc l2Norm (Metric.ball 0 ρ) φ
        ≤ (2 * 10 ^ 12 * (1 + c_pot) + 128 * C_c) * (K ^ 2 * Real.exp 3 * F) := hsum1
      _ ≤ (10 ^ 13 * (1 + C_c + c_pot)) * (K ^ 2 * Real.exp 3 * F) := mul_le_mul_of_nonneg_right hcoeff hK2e
      _ = (10 ^ 13 * (1 + C_c + c_pot) * K ^ 2 * Real.exp 3) * F := by ring
  refine hsum_le.trans ?_
  rw [show K * A ^ k * aWeight m / (2 - ρ) ^ m = A * F by
        dsimp only [F]; rw [show A ^ k = A * A ^ (m - 3) by rw [← pow_succ']; congr 1; omega]; ring]
  exact mul_le_mul_of_nonneg_right hA_big hF_nn


end GeoMV1
