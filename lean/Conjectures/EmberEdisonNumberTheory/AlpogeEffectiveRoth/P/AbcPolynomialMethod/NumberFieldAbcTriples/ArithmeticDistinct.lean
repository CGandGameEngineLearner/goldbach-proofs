import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.PosMatrixSubData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.PowLeMul
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.CanonicalEmbeddingHouse

section

noncomputable section

namespace ExplicitBounds.AbsNormFinrankPosTheory

open _root_.NumberField Module
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

private theorem arithmeticLeB {n : ℤ} (hn : n ≠ 0) {B : ℝ} (h : Real.log |(n : ℝ)| ≤ B) :
    Arithmetic.intLogHeight n ≤ B :=
  (logIdentity_9 n hn).trans_le h

private theorem arithmeticBound_36 (a b c e f : ℤ) :
    Arithmetic.intLogHeight (a * b * c * e * f) ≤ Arithmetic.intLogHeight a + Arithmetic.intLogHeight b + Arithmetic.intLogHeight c + Arithmetic.intLogHeight e + Arithmetic.intLogHeight f := by
  linarith [arithmeticBound_4 (a * b * c * e) f, arithmeticBound_4 (a * b * c) e, arithmeticBound_4 (a * b)
      c,
    arithmeticBound_4 a b]

private theorem prodNeZero_14 {F : Type} [Field F] [NumberField F] {r : ℕ}
    {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) : ∏ j, u j ^ (ex r j - 1) ≠ 0 := by
  simp only [ne_eq, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, pow_eq_zero_iff',
    not_exists, not_and_or, not_not] at h ⊢
  exact fun j => (h j).imp id fun hj => by omega

theorem arithmeticDistinct_2 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (δ : ℝ)
    (X : F) (R : NumberFieldSubmoduleMulBoundData F r) (hR : R.PosMatrixSubData X)
    (hMatrixBound : δ * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X)
    (hbig : (arithmeticInProof_8 (finrank ℚ F) r : ℝ) * Arithmetic.modularFormCard.logDiscr F ≤ AbcStatement.ht X) :
    totalDegreeMul R Arithmetic.modularFormCard.LtImpl.c ≠ 0 ∧ totalDegreeMul R Arithmetic.modularFormCard.LtImpl.m ≠ 0 ∧
      finrank ℚ F * (AbcStatement.ht X - arithmeticInProof_8 (finrank ℚ F) r * Arithmetic.modularFormCard.logDiscr F) ≤
        Arithmetic.intLogHeight (Algebra.norm ℤ (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.c)) ∧
      finrank ℚ F * (Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.aevalEqCoeff) + Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R
          Arithmetic.modularFormCard.LtImpl.b0Impl) + AbcStatement.ht X * (δ - 6 / r) -
          arithmeticInProof_8 (finrank ℚ F) r * Arithmetic.modularFormCard.logDiscr F) ≤ Arithmetic.intLogHeight (Algebra.norm ℤ (totalDegreeMul R
              Arithmetic.modularFormCard.LtImpl.maxLeRange)) ∧
      Arithmetic.intLogHeight (Algebra.norm ℤ (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.maxLeRange)) ≤ 10 * finrank ℚ F * AbcStatement.ht
          X := by
  obtain ⟨hna, hnb, hnc, hsa, hsbImpl, hOneBound_23⟩ := R.hn
  have hL : 1 ≤ Arithmetic.modularFormCard.logDiscr F := oneLeArithmetic F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hAevalEqBy_3 : 2 * (r : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hr'
  have hLsb : 0 ≤ (r : ℝ)⁻¹ := by positivity
  have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have hD3EqAdd : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have hE : (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp [arithmeticAbelianHeights_7]
  have hC : (arithmeticInProof_8 (finrank ℚ F) r : ℝ) =
      100 * ((arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp [arithmeticInProof_8]
  have hFinrankBound_5 : (r : ℝ) * (finrank ℚ F * Arithmetic.modularFormCard.logDiscr F) ≤ (r : ℝ) ^ 4 * (finrank ℚ F *
      Arithmetic.modularFormCard.logDiscr F) :=
    mul_le_mul_of_nonneg_right hr4 (by positivity)
  have hArithmeticEqLeMulOfOneLeRight : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * Arithmetic.modularFormCard.logDiscr F := le_mul_of_one_le_right
      (by positivity) hL
  have algebraMapInProof_150 : (finrank ℚ F : ℝ) ≤ finrank ℚ F * Arithmetic.modularFormCard.logDiscr F := le_mul_of_one_le_right
      (by positivity) hL
  have hFinrankIdentity_74 : 0 ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * Arithmetic.modularFormCard.logDiscr F) := by positivity
  have hAevalDistinct : (r : ℝ) * Arithmetic.modularFormCard.logDiscr F ≤ (r : ℝ) ^ 4 * Arithmetic.modularFormCard.logDiscr F :=
      mul_le_mul_of_nonneg_right hr4 (by positivity)
  have hFinrankBound_7 : 100 * ((finrank ℚ F : ℝ) + 1) * Arithmetic.modularFormCard.logDiscr F ≤ arithmeticAbelianHeights_7 (finrank ℚ F) *
      Arithmetic.modularFormCard.logDiscr F :=
    mul_le_mul_of_nonneg_right (by rw [hE]; linarith) (by linarith)
  have extInProof_5 : (arithmeticInProof_8 (finrank ℚ F) r : ℝ) * Arithmetic.modularFormCard.logDiscr F = 100 * (arithmeticAbelianHeights_7 (finrank ℚ
      F) * Arithmetic.modularFormCard.logDiscr F) +
      100 * (finrank ℚ F * ((r : ℝ) ^ 4 * Arithmetic.modularFormCard.logDiscr F)) + 100 * ((r : ℝ) ^ 4 *
          Arithmetic.modularFormCard.logDiscr F) := by
    rw [hC]; ring
  have hM₁ : R.mulBoundInProof_121 ≠ 0 := by
    simp only [NumberFieldSubmoduleMulBoundData.mulBoundInProof_121]; positivity
  have hμ : (R.evalIff : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero hOneBound_23 hM₁)
  have hEvalIffNeMulNeZero : (R.evalIff : 𝓞 F) * R.mulBoundInProof_121 ≠ 0 := mul_ne_zero hμ (Int.cast_ne_zero.mpr hM₁)
  have zc : totalDegreeMul R Arithmetic.modularFormCard.LtImpl.c = (R.evalIff : 𝓞 F) * R.mulBoundInProof_121 * R.c := rfl
  have matrixInProof_62 : totalDegreeMul R Arithmetic.modularFormCard.LtImpl.aevalEqCoeff =
      ((R.evalIff * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have singleIdentity : (R.sumLeMul : 𝓞 F) * R.a = R.finrankInProof_5 * R.a₂ := R.singleIdentity
    change (R.evalIff : 𝓞 F) * R.finrankInProof_5 * R.finrankInProof_9 = _
    simp only [NumberFieldSubmoduleMulBoundData.finrankInProof_9]; push_cast
    linear_combination (-((R.evalIff : 𝓞 F) * R.ζ ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable)) * singleIdentity
  have subringInProof_19 : totalDegreeMul R Arithmetic.modularFormCard.LtImpl.b0Impl =
      ((R.evalIff * R.mulBoundInProof ^ r * R.sumLeMul * R.nb * R.notBallCountable : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have evalIdentity : (R.nb : 𝓞 F) * (R.c - R.a) = R.monoMulLeMulOfNonnegRight * R.b₂ := R.evalIdentity
    change (R.evalIff : 𝓞 F) * R.monoMulLeMulOfNonnegRight * R.mulBoundInProof_130 = _
    simp only [NumberFieldSubmoduleMulBoundData.mulBoundInProof_130]; push_cast
    linear_combination (-((R.evalIff : 𝓞 F) * R.ξ ^ r * (R.mulBoundInProof : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable)) * evalIdentity
  have hArithmeticLeFinrank : Arithmetic.intLogHeight R.M₀ ≤ ((finrank ℚ F : ℝ) + arithmeticAbelianHeights_7 (finrank ℚ F)) * Arithmetic.modularFormCard.logDiscr
      F :=
    arithmeticLeB hOneBound_23 (by linarith [hR.hLogBound_16, hR.gcd])
  have hFinrankEqBBound_4 := arithmeticLeB hsa hR.mulBoundInProof_39.1
  have lsb := arithmeticLeB hsbImpl hR.finrankInProof_3.1
  have hFinrankEqBBound_2 := arithmeticLeB hna hR.mulBoundInProof.1
  have hFinrankEqBBound := arithmeticLeB hnb hR.constantCoeffEqAdd.1
  have hFinrankEqBBound_3 := arithmeticLeB hnc hR.sc.1
  have submoduleIdentity_74 := mul_le_mul_of_nonneg_left hFinrankEqBBound_4 (Nat.cast_nonneg r)
  have hFinrankEqMulLeMulOfNonnegLeft_2 := mul_le_mul_of_nonneg_left lsb (Nat.cast_nonneg r)
  have hAddEqArithmeticBound : Arithmetic.intLogHeight R.evalIff ≤
      Arithmetic.intLogHeight R.M₀ + Arithmetic.intLogHeight (R.mulBoundInProof ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable) :=
    arithmeticBound_4 _ _
  have hArithmeticBoundIdentity := arithmeticBound_36 (R.mulBoundInProof ^ r) (R.constantCoeffEqAdd ^ r) R.sumLeMul R.nb R.notBallCountable
  have hMulBoundIdentity_12 := powLeMul_5 R.mulBoundInProof r
  have hLmul := powLeMul_5 R.constantCoeffEqAdd r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + arithmeticAbelianHeights_7 (finrank ℚ F)) * Arithmetic.modularFormCard.logDiscr
      F +
      3 * r * finrank ℚ F * Arithmetic.modularFormCard.logDiscr F + 6 * (r : ℝ) ^ 4 * finrank ℚ F *
          Arithmetic.modularFormCard.logDiscr F := ⟨_, rfl⟩
  have adjugateMatrix : Arithmetic.intLogHeight (R.evalIff * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable) ≤ K := by
    have := arithmeticBound_36 R.evalIff (R.constantCoeffEqAdd ^ r) R.sumLeMul R.nb R.notBallCountable
    linarith
  have subfieldInProof : Arithmetic.intLogHeight (R.evalIff * R.mulBoundInProof ^ r * R.sumLeMul * R.nb * R.notBallCountable) ≤ K := by
    have := arithmeticBound_36 R.evalIff (R.mulBoundInProof ^ r) R.sumLeMul R.nb R.notBallCountable
    linarith
  have ha₀ : Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.aevalEqCoeff) ≤ K + Arithmetic.modularFormCard.varLocalHeight (R.a * R.ζ ^ r) := by
    rw [matrixInProof_62]; linarith [mulLeAdd_3 ((R.evalIff * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable : ℤ) : 𝓞 F)
      (R.a * R.ζ ^ r), arithmeticEqLog (F := F) (R.evalIff * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable)]
  have hb₀ : Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.b0Impl) ≤ K + Arithmetic.modularFormCard.varLocalHeight ((R.c - R.a) * R.ξ ^ r) :=
      by
    rw [subringInProof_19]; linarith [mulLeAdd_3 ((R.evalIff * R.mulBoundInProof ^ r * R.sumLeMul * R.nb * R.notBallCountable : ℤ) : 𝓞 F)
      ((R.c - R.a) * R.ξ ^ r), arithmeticEqLog (F := F) (R.evalIff * R.mulBoundInProof ^ r * R.sumLeMul * R.nb * R.notBallCountable)]
  have hd0Impl : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have hLocalHeightEstimate : (finrank ℚ F : ℝ) * Arithmetic.modularFormCard.varLocalHeight (R.a * R.ζ ^ r) ≤ normFinrank R.a + finrank ℚ F * (r *
      Arithmetic.modularFormCard.logDiscr F) := by
    have := mul_le_mul_of_nonneg_left hR.mulBoundInProof_39.2.1 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    rwa [mul_add, mul_div_cancel₀ _ hd0Impl] at this
  have powBoundInProof_14 : (finrank ℚ F : ℝ) * Arithmetic.modularFormCard.varLocalHeight ((R.c - R.a) * R.ξ ^ r) ≤
      normFinrank (R.c - R.a) + finrank ℚ F * (r * Arithmetic.modularFormCard.logDiscr F) := by
    have := mul_le_mul_of_nonneg_left hR.finrankInProof_3.2.1 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    rwa [mul_add, mul_div_cancel₀ _ hd0Impl] at this
  have arithmeticActionDistBound : normFinrank R.a ≤ finrank ℚ F * (AbcStatement.ht X + Arithmetic.modularFormCard.logDiscr F + (3 * finrank ℚ F +
      1)) :=
    (normFinrankNonneg _ hR.ha).2.trans (by gcongr; exact hR.boundedDegreePolynomial)
  have ub : normFinrank (R.c - R.a) ≤
      finrank ℚ F * (AbcStatement.ht X + Arithmetic.modularFormCard.logDiscr F + (3 * finrank ℚ F + 1) + 1) :=
    (normFinrankNonneg _ hR.hb).2.trans (by gcongr; exact hR.bbImpl)
  have submoduleInProof_54 : normFinrank R.c ≤ finrank ℚ F * (AbcStatement.ht X + Arithmetic.modularFormCard.logDiscr F) :=
    (normFinrankNonneg _ R.hc).2.trans (by gcongr; exact hR.toAffinePoint)
  have hU : R.finrankInProof_5 ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.a₂) ?_
    rw [NumberFieldSubmoduleMulBoundData.finrankInProof_5, ← R.singleIdentity]; exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hR.ha
  have hV : R.monoMulLeMulOfNonnegRight ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.b₂) ?_
    rw [NumberFieldSubmoduleMulBoundData.monoMulLeMulOfNonnegRight, ← R.evalIdentity]; exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hR.hb
  have hW : R.submoduleInProof_350 ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.c₂) ?_
    rw [NumberFieldSubmoduleMulBoundData.submoduleInProof_350, ← R.polynomialEqMvPolynomial]; exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc
  have hga := prodNeZero_14 hU
  have hgb := prodNeZero_14 hV
  have hgcImpl := prodNeZero_14 hW
  have hφ : normFinrank R.submoduleInProof_333 = normFinrank (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) +
      normFinrank (∏ j, R.ub j ^ (ex r j - 1)) + normFinrank (∏ j, R.submoduleInProof_54 j ^ (ex r j - 1)) := by
    rw [NumberFieldSubmoduleMulBoundData.submoduleInProof_333, mulEqAdd_7 _ _ (mul_ne_zero hga hgb) hgcImpl,
      mulEqAdd_7 _ _ hga hgb]
  have hψ : totalDegreeMul R Arithmetic.modularFormCard.LtImpl.maxLeRange = R.submoduleInProof_333 := rfl
  refine ⟨by rw [zc]; exact mul_ne_zero hEvalIffNeMulNeZero R.hc, pow_ne_zero _ hμ, ?_, ?_, ?_⟩
  ·
    have h1 := logBound_61 (Algebra.norm ℤ (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.c))
    change normFinrank _ ≤ _ at h1
    rw [zc, mulEqAdd_7 _ _ hEvalIffNeMulNeZero R.hc] at h1
    rw [zc]
    have h2 : 3 * (finrank ℚ F : ℝ) + 1 ≤ arithmeticInProof_8 (finrank ℚ F) r * Arithmetic.modularFormCard.logDiscr F :=
        by linarith
    linarith [(normFinrankNonneg _ hEvalIffNeMulNeZero).1, hR.notBallCountable, mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ finrank ℚ F)]
  ·
    have h1 := logBound_61 (Algebra.norm ℤ (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.maxLeRange))
    change normFinrank _ ≤ _ at h1
    rw [hψ] at h1 ⊢
    have sAImpl := hR.mulBoundInProof.2.2
    have sBImpl := hR.constantCoeffEqAdd.2.2
    have intermediateFieldSubmatrix := hR.sc.2.2
    rw [div_eq_mul_inv] at sAImpl sBImpl intermediateFieldSubmatrix ⊢
    generalize (r : ℝ)⁻¹ = t at sAImpl sBImpl intermediateFieldSubmatrix hAevalEqBy_3 hLsb ⊢
    have hradImpl := hR.idealMembership
    have hLsb_2 := hR.notBallCountable
    have hMulLeMulOfNonnegLeftIdentity_56 := mul_le_mul_of_nonneg_left hMatrixBound (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have AdjoinRangeCondition := mul_le_mul_of_nonneg_left ha₀ (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have IsIntegralIsIntegralAlgebraMap := mul_le_mul_of_nonneg_left hb₀ (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have ta := mul_le_mul_of_nonneg_left arithmeticActionDistBound hLsb
    have tb := mul_le_mul_of_nonneg_left ub hLsb
    have algebraMapIdentity_3 := mul_le_mul_of_nonneg_left submoduleInProof_54 hLsb
    obtain ⟨NormedFieldValuationMaxPadicAlgCl, realInProof_64⟩ : ∃ NormedFieldValuationMaxPadicAlgCl : ℝ, NormedFieldValuationMaxPadicAlgCl = 2 * K + 2 * r * Arithmetic.modularFormCard.logDiscr F + 10 * finrank ℚ F +
        6 +
        t * (6 * Arithmetic.modularFormCard.logDiscr F + 12 * finrank ℚ F + 6) + 3 * Arithmetic.modularFormCard.logDiscr F := ⟨_, rfl⟩
    have main : (finrank ℚ F : ℝ) * (Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.aevalEqCoeff) + Arithmetic.modularFormCard.varLocalHeight
        (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.b0Impl)) +
        finrank ℚ F * (δ * AbcStatement.ht X) - 6 * t * (finrank ℚ F * AbcStatement.ht X) -
        finrank ℚ F * NormedFieldValuationMaxPadicAlgCl ≤ normFinrank R.submoduleInProof_333 := by
      rw [realInProof_64]; linarith
    have tX : 0 ≤ (1 - 2 * t) * (6 * Arithmetic.modularFormCard.logDiscr F + 12 * finrank ℚ F + 6) :=
      mul_nonneg (sub_nonneg.2 hAevalEqBy_3) (by positivity)
    have hFinrankIdentity_43 : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * Arithmetic.modularFormCard.logDiscr F :=
      le_mul_of_one_le_right (by positivity) hL
    have hFinrankIdentity_30 : NormedFieldValuationMaxPadicAlgCl ≤ arithmeticInProof_8 (finrank ℚ F) r * Arithmetic.modularFormCard.logDiscr F := by
      rw [realInProof_64, hK]; linarith
    linarith [mul_le_mul_of_nonneg_left hFinrankIdentity_30 (by positivity : (0 : ℝ) ≤ finrank ℚ F)]
  ·
    have h1 : Arithmetic.intLogHeight (Algebra.norm ℤ (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.maxLeRange)) ≤ finrank ℚ F * Arithmetic.modularFormCard.varLocalHeight
        R.submoduleInProof_333 :=
      arithmeticLeFinrank _
    have h2 : Arithmetic.modularFormCard.varLocalHeight R.submoduleInProof_333 ≤ Arithmetic.modularFormCard.varLocalHeight (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) +
        Arithmetic.modularFormCard.varLocalHeight (∏ j, R.ub j ^ (ex r j - 1)) + Arithmetic.modularFormCard.varLocalHeight (∏ j, R.submoduleInProof_54 j ^ (ex r j - 1)) := by
      rw [NumberFieldSubmoduleMulBoundData.submoduleInProof_333]
      linarith [mulLeAdd_3 ((∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)))
        (∏ j, R.submoduleInProof_54 j ^ (ex r j - 1)), mulLeAdd_3 (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1))
        (∏ j, R.ub j ^ (ex r j - 1))]
    have gAImpl := hR.mulBoundInProof.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have gBImpl := hR.constantCoeffEqAdd.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have maxInProof_7 := hR.sc.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have Q : Arithmetic.modularFormCard.varLocalHeight R.submoduleInProof_333 ≤ 10 * AbcStatement.ht X := by
      linarith [hR.boundedDegreePolynomial, hR.bbImpl, hR.toAffinePoint]
    calc _ ≤ finrank ℚ F * Arithmetic.modularFormCard.varLocalHeight R.submoduleInProof_333 := h1
      _ ≤ finrank ℚ F * (10 * AbcStatement.ht X) := by gcongr
      _ = _ := by ring

end ExplicitBounds.AbsNormFinrankPosTheory
