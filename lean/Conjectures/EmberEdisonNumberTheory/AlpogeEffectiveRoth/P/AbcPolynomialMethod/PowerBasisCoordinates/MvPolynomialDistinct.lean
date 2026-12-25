import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.ArithmeticNullCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.ProdEqNorm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.PowerBasis
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.DimBound

section

noncomputable section

namespace ExplicitBounds.DiscrNeZeroZsmulEqMulTheory

open NumberField ExplicitBounds.NormEmbeddingLeHousePowerBasisTheory Polynomial

variable {F : Type} [Field F] [NumberField F]

private theorem oneLeLogDiscr_3 : 1 ≤ Arithmetic.modularFormCard.logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold Arithmetic.modularFormCard.logDiscr
  linarith [Real.log_nonneg h]

private theorem normHouse (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  rw [← NormEmbeddingLeHousePowerBasisTheory.prodEqNorm_2, ← NormEmbeddingLeHousePowerBasisTheory.cardEqFinrank_6,
    ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

private theorem coeffLeB {d : ℕ} (hd : Module.finrank ℚ F = d) (θ : F) (f : ℤ[X])
    (hminImpl : minpoly ℚ θ = f.map (algebraMap ℤ ℚ)) (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ max 1 (house θ) ^ d * 2 ^ d := by
  have hc := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := θ)
    (fun φ => (canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  have e : ‖algebraMap ℤ ℚ (f.coeff i)‖ = |(f.coeff i : ℝ)| := by simp [Int.norm_eq_abs]
  rw [hminImpl, coeff_map, e, hd, max_comm] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_two_pow d (d / 2))
    (by positivity))

private theorem houseLePow_5 (θ : F) (f : ℤ[X]) {d : ℕ} (hdegImpl : f.natDegree = d)
    (hd : 0 < d) {M H : ℝ} (hc : ∀ i, |(f.coeff i : ℝ)| ≤ M) (hH : 1 ≤ H) (hθ : house θ ≤ H) :
    house (aeval θ (derivative f)) ≤ d * (d * M * H ^ (d - 1)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  have hlt : (derivative f).natDegree < d := by
    have := natDegree_derivative_lt (p := f) (by omega)
    omega
  rw [aeval_eq_sum_range' hlt]
  refine (house_sum_le_sum_house _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_).trans
    (by rw [Finset.card_range, nsmul_eq_mul])
  rw [Finset.mem_range] at hi
  rw [zsmul_eq_mul]
  refine (house_mul_le _ _).trans (mul_le_mul ?_ ?_ (house_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hM))
  · rw [house_intCast, coeff_derivative]
    push_cast
    rw [abs_mul, mul_comm, abs_of_nonneg (by positivity : (0 : ℝ) ≤ i + 1)]
    exact mul_le_mul (by exact_mod_cast Nat.succ_le_of_lt hi) (hc _) (abs_nonneg _) (by positivity)
  · rw [house_pow]
    exact (pow_le_pow_left₀ (house_nonneg _) hθ _).trans (pow_le_pow_right₀ hH (by omega))

private theorem arithmeticLePow_3 {d : ℕ} (hd : 0 < d) {N : ℤ} {H L : ℝ} (hH : 1 ≤ H)
    (hL : 1 ≤ L) (differentiableOnEqExp : Real.log H ≤ 2 * (d + 1) * L)
    (hN : |(N : ℝ)| ≤ (d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) :
    Arithmetic.intLogHeight N ≤ 4 * (d + 1) ^ 3 * L := by
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hB : (1 : ℝ) ≤ d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1)) :=
    one_le_mul_of_one_le_of_one_le hd1Impl (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hd1Impl (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH)
        (one_le_pow₀ one_le_two))) (one_le_pow₀ hH))
  have hLogBound_43 : Real.log ((d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) =
      d * (2 * Real.log d + d * Real.log 2 + (2 * d - 1) * Real.log H) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Nat.cast_sub hd, Nat.cast_one]
    ring
  have hLdNonneg : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hl2Impl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hReduceOrderEqRange : 2 * Real.log d + d * Real.log 2 + (2 * d - 1) * Real.log H ≤
      (4 * (d : ℝ) ^ 2 + 5 * d - 2) * L := by
    nlinarith [mul_le_mul_of_nonneg_left differentiableOnEqExp (by linarith : (0 : ℝ) ≤ 2 * d - 1),
      mul_le_mul_of_nonneg_left hl2Impl (by positivity : (0 : ℝ) ≤ d)]
  calc Arithmetic.intLogHeight N ≤ Real.log ((d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) :=
        Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB) hN)
    _ ≤ d * ((4 * (d : ℝ) ^ 2 + 5 * d - 2) * L) := by
        rw [hLogBound_43]
        exact mul_le_mul_of_nonneg_left hReduceOrderEqRange (by positivity)
    _ ≤ 4 * (d + 1) ^ 3 * L := by nlinarith

theorem mvPolynomialDistinct_2 (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (hd : Module.finrank ℚ F = d) (hmonImpl : f.Monic) (hdegImpl : f.natDegree = d)
    (oneLeExpExp : Polynomial.aeval θ f = 0) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)))
    (hθ : Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * Arithmetic.modularFormCard.logDiscr F) :
    ∃ Δ : ℤ, Δ ≠ 0 ∧
      (∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ) ∧
      Arithmetic.intLogHeight Δ ≤ 4 * (d + 1) ^ 3 * Arithmetic.modularFormCard.logDiscr F ∧
      ∀ x : 𝓞 F, ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have hdpImpl : 0 < d := hd ▸ Module.finrank_pos
  have hAlgebraicIndependentEqRestrict := NormEmbeddingLeHousePowerBasisTheory.linearIndependentGtPow_3 d θ hind
  have hFMemIntermediateField : aeval (θ : F) f = 0 := by rw [← NormEmbeddingLeHousePowerBasisTheory.polynomialIdentity_6, oneLeExpExp]; rfl
  obtain ⟨N, hN, A, B, hAB⟩ :=
    NormEmbeddingLeHousePowerBasisTheory.normIdentity_68 d (θ : F) hAlgebraicIndependentEqRestrict hd hdpImpl f hmonImpl hdegImpl hFMemIntermediateField
  have hOneGt : (((-1) ^ (d * (d - 1) / 2) * N : ℤ) : ℚ) =
      Algebra.discr ℚ (NormEmbeddingLeHousePowerBasisTheory.powerBasisInProof d (θ : F) hAlgebraicIndependentEqRestrict hd hdpImpl).basis := by
    rw [NormEmbeddingLeHousePowerBasisTheory.discrEqNorm d (θ : F) hAlgebraicIndependentEqRestrict hd hdpImpl f hmonImpl hdegImpl hFMemIntermediateField, ← hN]
    push_cast
    rfl
  refine ⟨(-1) ^ (d * (d - 1) / 2) * N, ?_, ⟨C ((-1) ^ (d * (d - 1) / 2)) * A,
    C ((-1) ^ (d * (d - 1) / 2)) * B, by rw [C_mul, ← hAB]; ring⟩, ?_,
    NormEmbeddingLeHousePowerBasisTheory.mulEqSum_13 d θ hAlgebraicIndependentEqRestrict hd hdpImpl f hmonImpl hdegImpl oneLeExpExp _ hOneGt⟩
  · have := Algebra.discr_not_zero_of_basis ℚ
      (NormEmbeddingLeHousePowerBasisTheory.powerBasisInProof d (θ : F) hAlgebraicIndependentEqRestrict hd hdpImpl).basis
    rw [← hOneGt] at this
    exact_mod_cast this
  · have hH := le_max_left 1 (house (θ : F))
    have logMax_18 := houseLePow_5 (θ : F) f hdegImpl hdpImpl
      (coeffLeB hd _ f (NormEmbeddingLeHousePowerBasisTheory.finiteDimensionalEqMinpoly d (θ : F) hAlgebraicIndependentEqRestrict f hmonImpl hdegImpl hFMemIntermediateField)) hH
      (le_max_right _ _)
    have hnorm : ((Algebra.norm ℤ (aeval θ (derivative f)) : ℤ) : ℚ) = N := by
      rw [Algebra.coe_norm_int, NormEmbeddingLeHousePowerBasisTheory.polynomialIdentity_6, hN]
    have hN' := normHouse (aeval θ (derivative f))
    rw [Int.cast_injective hnorm, NormEmbeddingLeHousePowerBasisTheory.polynomialIdentity_6, hd] at hN'
    replace hN' := hN'.trans (pow_le_pow_left₀ (house_nonneg _) logMax_18 _)
    have hLtInProof_10 : Arithmetic.intLogHeight ((-1) ^ (d * (d - 1) / 2) * N) = Arithmetic.intLogHeight N := by
      simp only [Arithmetic.intLogHeight, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul]
    rw [hLtInProof_10]
    exact arithmeticLePow_3 hdpImpl hH oneLeLogDiscr_3 hθ hN'

end ExplicitBounds.DiscrNeZeroZsmulEqMulTheory
