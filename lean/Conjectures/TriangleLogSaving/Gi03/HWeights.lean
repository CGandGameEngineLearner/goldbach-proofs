import Conjectures.TriangleLogSaving.Gi03.HOrtho

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach Proofs, Goldbach.SingleNGallagherMajorArcGrh,
   at 133b0fd6fb. Modularized for GI03 and changed the input on zeros
   to unit interval estimates and compact finiteness. -/

namespace GIB.Harmonic
open MeasureTheory

/-! ### Group B: passage to the primitive character and to von Mangoldt weights -/

/-- A continuous function supported in a compact interval is bounded. -/
theorem B_weight_bounded (W : ℝ → ℝ) (hW : Continuous W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |W x| ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 / 5 : ℝ)) (b := 4 / 5)).exists_bound_of_continuousOn
    hW.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x
  by_cases hx : W x = 0
  · rw [hx, abs_zero]
    exact le_max_right _ _
  · have hmem := hsupp (Function.mem_support.mpr hx)
    have h := hC x hmem
    rw [Real.norm_eq_abs] at h
    exact le_trans h (le_max_left _ _)

theorem B_norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  exact Complex.norm_exp_ofReal_mul_I _

/-- A prime in the support of the dilated weight is coprime to the modulus. -/
theorem B_prime_coprime (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (N q n : ℕ) (hq0 : 0 < q)
    (hq : q ^ 4 ≤ N) (hNpos : (0 : ℝ) < (N : ℝ)) (hp : Nat.Prime n)
    (hW0 : W ((n : ℝ) / (N : ℝ)) ≠ 0) : Nat.Coprime n q := by
  have hmem := hsupp (Function.mem_support.mpr hW0)
  have h5 : (N : ℝ) ≤ 5 * (n : ℝ) := by
    have h := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hNpos).mp hmem.1
    linarith
  have h5' : N ≤ 5 * n := by exact_mod_cast h5
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hdvd
  have hnq : n ≤ q := Nat.le_of_dvd hq0 hdvd
  have hq1 : q = 1 := by
    by_contra hne1
    have hq2 : 2 ≤ q := by omega
    have h8 : 8 * q ≤ q ^ 4 := by
      have h3 : 2 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq2 3
      calc 8 * q = 2 ^ 3 * q := by norm_num
        _ ≤ q ^ 3 * q := Nat.mul_le_mul_right q h3
        _ = q ^ 4 := by ring
    omega
  rw [hq1] at hnq
  have := hp.two_le
  omega

/-- Termwise comparison of the two twisted sums. -/
theorem B_term_bound (W : ℝ → ℝ)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) (B : ℝ)
    (hB : ∀ x : ℝ, |W x| ≤ B) (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ)
    (hq : q ^ 4 ≤ N) (hNpos : (0 : ℝ) < (N : ℝ)) (n : ℕ) :
    ‖χ (n : ZMod q) *
        (((W ((n : ℝ) / (N : ℝ)) * (if Nat.Prime n then Real.log (n : ℝ) else 0) : ℝ) : ℂ) *
          ee ((n : ℝ) * β)) -
      χ.primitiveCharacter (n : ZMod χ.conductor) *
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((W ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
          ee ((n : ℝ) * β)‖ ≤
      B * (if Nat.Prime n then 0 else ArithmeticFunction.vonMangoldt n) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  by_cases hp : Nat.Prime n
  · simp only [hp, ite_true, mul_zero]
    apply le_of_eq
    rw [norm_eq_zero]
    by_cases hW0 : W ((n : ℝ) / (N : ℝ)) = 0
    · rw [hW0]
      simp
    · have hcop : Nat.Coprime n q := B_prime_coprime W hsupp N q n hq0 hq hNpos hp hW0
      have hic : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have hχ := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ hic
      rw [Int.cast_natCast, Int.cast_natCast] at hχ
      rw [hχ, ArithmeticFunction.vonMangoldt_apply_prime hp]
      push_cast
      ring
  · simp only [hp, ite_false, mul_zero]
    have h0 : χ (n : ZMod q) * (((0 : ℝ) : ℂ) * ee ((n : ℝ) * β)) = 0 := by simp
    rw [h0, zero_sub, norm_neg, norm_mul, norm_mul, norm_mul, B_norm_ee, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 : ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ ≤ 1 :=
      DirichletCharacter.norm_le_one _ _
    have h2 := hB ((n : ℝ) / (N : ℝ))
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) h2
    calc ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ * ArithmeticFunction.vonMangoldt n *
          |W ((n : ℝ) / (N : ℝ))|
        ≤ 1 * ArithmeticFunction.vonMangoldt n * B := by
          apply mul_le_mul _ h2 (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right h1 hΛ
      _ = B * ArithmeticFunction.vonMangoldt n := by ring

theorem charSum_sub_primitive_bound (W : ℝ → ℝ) (hW : Continuous W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ),
      16 ≤ N → q ^ 4 ≤ N →
      ‖charSum χ W N β - (mangoldtExpSum χ.primitiveCharacter W N β -
        (if χ.conductor = 1 then smoothSum W N β else 0))‖ ≤
        C * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  obtain ⟨B, hB0, hB⟩ := B_weight_bounded W hW hsupp
  refine ⟨2 * B, by positivity, ?_⟩
  intro N q _ χ β hN hq
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hdiff : charSum χ W N β - (mangoldtExpSum χ.primitiveCharacter W N β -
      (if χ.conductor = 1 then smoothSum W N β else 0)) =
      Finset.sum (Finset.Icc 1 N) (fun n => χ (n : ZMod q) *
        (((W ((n : ℝ) / (N : ℝ)) * (if Nat.Prime n then Real.log (n : ℝ) else 0) : ℝ) : ℂ) *
          ee ((n : ℝ) * β)) -
        χ.primitiveCharacter (n : ZMod χ.conductor) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((W ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            ee ((n : ℝ) * β)) := by
    unfold charSum mangoldtExpSum
    rw [Finset.sum_sub_distrib]
    ring
  have hsum : Finset.sum (Finset.Icc 1 N)
      (fun n => B * (if Nat.Prime n then 0 else ArithmeticFunction.vonMangoldt n)) =
      B * (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter,
      Finset.mul_sum]
    have hI : Finset.Ioc 0 N = Finset.Icc 1 N := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    rw [hI]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases hp : Nat.Prime n
    · simp [hp]
    · simp [hp]
  rw [hdiff]
  calc ‖Finset.sum (Finset.Icc 1 N) (fun n => χ (n : ZMod q) *
        (((W ((n : ℝ) / (N : ℝ)) * (if Nat.Prime n then Real.log (n : ℝ) else 0) : ℝ) : ℂ) *
          ee ((n : ℝ) * β)) -
        χ.primitiveCharacter (n : ZMod χ.conductor) *
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((W ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            ee ((n : ℝ) * β))‖
      ≤ Finset.sum (Finset.Icc 1 N)
          (fun n => B * (if Nat.Prime n then 0 else ArithmeticFunction.vonMangoldt n)) :=
        norm_sum_le_of_le _ (fun n _ => B_term_bound W hsupp B hB N q χ β hq hNpos n)
    _ = B * (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ)) := hsum
    _ ≤ B * (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hN1) hB0
    _ = 2 * B * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring

end GIB.Harmonic
