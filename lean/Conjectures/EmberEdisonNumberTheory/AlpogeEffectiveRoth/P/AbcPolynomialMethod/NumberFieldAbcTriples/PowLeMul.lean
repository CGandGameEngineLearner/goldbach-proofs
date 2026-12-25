import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.Arithmetic
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.ProdEqNorm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm

section

noncomputable section

namespace ExplicitBounds.AbsNormFinrankPosTheory

open _root_.NumberField Module

variable {F : Type} [Field F] [NumberField F]

theorem mulLeAdd_3 (x y : 𝓞 F) : Arithmetic.modularFormCard.varLocalHeight (x * y) ≤ Arithmetic.modularFormCard.varLocalHeight x + Arithmetic.modularFormCard.varLocalHeight y := by
  rw [Arithmetic.modularFormCard.varLocalHeight, Arithmetic.modularFormCard.varLocalHeight, Arithmetic.modularFormCard.varLocalHeight, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · push_cast
    exact (house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem addLeMax_5 (x y : 𝓞 F) : Arithmetic.modularFormCard.varLocalHeight (x + y) ≤ max (Arithmetic.modularFormCard.varLocalHeight x) (Arithmetic.modularFormCard.varLocalHeight y) + 1 := by
  wlog hxy : house (x : F) ≤ house (y : F) generalizing x y
  · rw [add_comm, max_comm]
    exact this y x (not_le.1 hxy).le
  have h : max 1 (house ((x + y : 𝓞 F) : F)) ≤ 2 * max 1 (house (y : F)) := by
    have := le_max_left 1 (house (y : F))
    refine max_le (by linarith) ?_
    push_cast
    linarith [house_add_le (x : F) y, le_max_right 1 (house (y : F))]
  calc Arithmetic.modularFormCard.varLocalHeight (x + y) ≤ Real.log (2 * max 1 (house (y : F))) :=
        Real.log_le_log (by positivity) h
    _ = Real.log 2 + Arithmetic.modularFormCard.varLocalHeight y := Real.log_mul two_ne_zero (by positivity)
    _ ≤ max (Arithmetic.modularFormCard.varLocalHeight x) (Arithmetic.modularFormCard.varLocalHeight y) + 1 :=
        by linarith [le_max_right (Arithmetic.modularFormCard.varLocalHeight x) (Arithmetic.modularFormCard.varLocalHeight y), Real.log_two_lt_d9]

theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : Arithmetic.modularFormCard.varLocalHeight (-x) = Arithmetic.modularFormCard.varLocalHeight x := by
  simp [Arithmetic.modularFormCard.varLocalHeight, house]

theorem arithmeticBound_3 (x y : 𝓞 F) (hy : y ≠ 0) :
    Arithmetic.modularFormCard.varLocalHeight x ≤ Arithmetic.modularFormCard.varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * Arithmetic.modularFormCard.varLocalHeight y := by
  set M := max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1)
  have hN : 1 ≤ ‖Algebra.norm ℚ (y : F)‖ := by
    rw [← Algebra.coe_norm_int]
    simpa [Int.norm_eq_abs] using NormEmbeddingLeHousePowerBasisTheory.normBoundInProof_11 hy
  have hM : house (x : F) ≤ M := by
    refine NormEmbeddingLeHousePowerBasisTheory.houseLeB_5 _ (by positivity) fun σ => ?_
    calc ‖σ x‖ ≤ ‖σ x‖ * (‖σ y‖ * house (y : F) ^ (finrank ℚ F - 1)) :=
          le_mul_of_one_le_right (norm_nonneg _) (hN.trans (norm_norm_le_norm_mul_house_pow _ σ))
      _ = ‖σ ((x * y : 𝓞 F) : F)‖ * house (y : F) ^ (finrank ℚ F - 1) := by
          push_cast
          rw [map_mul, norm_mul, mul_assoc]
      _ ≤ M := mul_le_mul ((norm_embedding_le_house _ σ).trans (le_max_right _ _))
          (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _) (pow_nonneg (house_nonneg _) _)
          (by positivity)
  rw [Arithmetic.modularFormCard.varLocalHeight, Arithmetic.modularFormCard.varLocalHeight, Arithmetic.modularFormCard.varLocalHeight, ← Nat.cast_pred finrank_pos, ← Real.log_pow,
    ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (le_max_left _ _))) hM)

theorem endInProof_5 : Arithmetic.modularFormCard.varLocalHeight (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [Arithmetic.modularFormCard.varLocalHeight, h]

theorem powLeMul (x : 𝓞 F) (k : ℕ) : Arithmetic.modularFormCard.varLocalHeight (x ^ k) ≤ k * Arithmetic.modularFormCard.varLocalHeight x := by
  rw [Arithmetic.modularFormCard.varLocalHeight, Arithmetic.modularFormCard.varLocalHeight, ← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  push_cast
  rw [house_pow]
  exact pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _

theorem arithmeticBound_12 {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    Arithmetic.modularFormCard.varLocalHeight (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * Arithmetic.modularFormCard.varLocalHeight (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, endInProof_5]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [mulLeAdd_3 (u a ^ k a) (∏ j ∈ s, u j ^ k j), powLeMul (u a) (k a)]

theorem arithmeticLeS (x : 𝓞 F) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp s) : Arithmetic.modularFormCard.varLocalHeight x ≤ s := by
  rw [Arithmetic.modularFormCard.varLocalHeight, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hs)
    (NormEmbeddingLeHousePowerBasisTheory.houseLeC _ _ (Real.exp_pos s).le h)

theorem logLeArithmetic_2 (x : 𝓞 F) (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ Arithmetic.modularFormCard.varLocalHeight x :=
  Real.log_le_log (w.pos_iff.2 (by exact_mod_cast hx))
    ((NormEmbeddingLeHousePowerBasisTheory.houseBound_2 w _).trans (le_max_right _ _))

theorem infinitePlaceEqNormFinrank_2 (x : 𝓞 F) (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = normFinrank x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [normFinrank, ← Rat.cast_intCast, Algebra.coe_norm_int, ← Rat.cast_abs,
    ← InfinitePlace.prod_eq_abs_norm, Real.log_prod fun w _ => pow_ne_zero _ (w.pos_iff.2 hx').ne']
  simp [Real.log_pow]

theorem normFinrankNonneg (x : 𝓞 F) (hx : x ≠ 0) :
    0 ≤ normFinrank x ∧ normFinrank x ≤ finrank ℚ F * Arithmetic.modularFormCard.varLocalHeight x := by
  refine ⟨Real.log_nonneg (NormEmbeddingLeHousePowerBasisTheory.normBoundInProof_11 hx), ?_⟩
  rw [← infinitePlaceEqNormFinrank_2 x hx, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (logLeArithmetic_2 x hx w) (Nat.cast_nonneg _)

theorem normFinrankEqLog_2 (x : 𝓞 F) :
    normFinrank x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  rw [normFinrank, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem mulEqAdd_7 (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) :
    normFinrank (x * y) = normFinrank x + normFinrank y := by
  have h1 := NormEmbeddingLeHousePowerBasisTheory.normBoundInProof_11 hx
  have h2 := NormEmbeddingLeHousePowerBasisTheory.normBoundInProof_11 hy
  rw [normFinrank, map_mul, Int.cast_mul, abs_mul, Real.log_mul (by positivity) (by positivity),
    normFinrank, normFinrank]

theorem normFinrankIdentity_2 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    normFinrank (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * normFinrank (u j) := by
  have h j := NormEmbeddingLeHousePowerBasisTheory.normBoundInProof_11 (hu j)
  simp only [normFinrank, map_prod, map_pow, Int.cast_prod, Int.cast_pow, Finset.abs_prod, abs_pow]
  rw [Real.log_prod fun j _ => by have := h j; positivity]
  simp [Real.log_pow]

theorem arithmeticEqLog (n : ℤ) : Arithmetic.modularFormCard.varLocalHeight (n : 𝓞 F) = Arithmetic.intLogHeight n := by
  simp [Arithmetic.modularFormCard.varLocalHeight, Arithmetic.intLogHeight, house_intCast]

theorem normFinrankEqFinrank (n : ℤ) : normFinrank (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  rw [normFinrank, ← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.cast_pow, abs_pow, Real.log_pow]

theorem logIdentity_9 (n : ℤ) (hn : n ≠ 0) : Arithmetic.intLogHeight n = Real.log |(n : ℝ)| := by
  rw [Arithmetic.intLogHeight, max_eq_right]
  exact_mod_cast Int.one_le_abs hn

theorem logBound_61 (n : ℤ) : Real.log |(n : ℝ)| ≤ Arithmetic.intLogHeight n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Arithmetic.intLogHeight]
  · rw [logIdentity_9 n hn]

theorem powLeMul_5 (x : ℤ) (k : ℕ) : Arithmetic.intLogHeight (x ^ k) ≤ k * Arithmetic.intLogHeight x := by
  rw [Arithmetic.intLogHeight, Arithmetic.intLogHeight, ← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  push_cast
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _

end ExplicitBounds.AbsNormFinrankPosTheory
