import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.PosMatrixSubData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.LogDistinct
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.ArithmeticDistinct
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.ArithmeticLeFinrank
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.SNeLog
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.XNeInfinitePlace
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.IdealLeFinrank
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.CNeArithmetic
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.FEqCoeff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.CanonicalEmbeddingHouse

section

noncomputable section

namespace ExplicitBounds.AbsNormFinrankPosTheory

open NumberField Module

private theorem existsFinrankMulNeZero {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    {X : F} (hClosedBallMembership : X ≠ 0) (hX1 : X ≠ 1)
    (hX : ∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) :
    ∃ R : NumberFieldSubmoduleMulBoundData F r, R.PosMatrixSubData X := by
  obtain ⟨a, c, hc, hac, toAffinePoint, boundedDegreePolynomial, bbImpl, hnc, hgcd⟩ :=
    cNeArithmetic X (3 * finrank ℚ F + 1) (by positivity) hX
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hc
  have ha : a ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hClosedBallMembership hcF (by simpa using hac.symm)
  have hb : c - a ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    exact hX1 (mul_right_cancel₀ hcF (by rw [← hac, one_mul]))
  have hradImpl := idealLeFinrank_3 a c ha hc hb
  rw [hac, mul_div_cancel_right₀ _ hcF] at hradImpl
  obtain ⟨arithmeticActionDistBound, sumLeMul, a₂, hna, hSingleIdentity_28, singleIdentity, hSingleIdentity_26, hSingleIdentity_27⟩ := fEqCoeff r hr a ha
  obtain ⟨ub, nb, b₂, hnb, hEvalIdentity_83, evalIdentity, hEvalIdentity_86, hEvalIdentity_85⟩ := fEqCoeff r hr (c - a) hb
  obtain ⟨submoduleInProof_54, notBallCountable, c₂, hAlgebraMapIdentity_26, sc₁, polynomialEqMvPolynomial, sc₂, sc₃⟩ := fEqCoeff r hr c hc
  obtain ⟨ζ, α, mulBoundInProof, hsa, eα, mulBoundInProof_39⟩ := sNeLog r (by omega) a ha
  obtain ⟨ξ, β, constantCoeffEqAdd, hsbImpl, eβ, finrankInProof_3⟩ := sNeLog r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, mulBoundInProof_3, hLogBound_16, hFinrankBound⟩ := logDistinct a c hc
  exact ⟨⟨a, c, arithmeticActionDistBound, ub, submoduleInProof_54, sumLeMul, nb, notBallCountable, a₂, b₂, c₂, ζ, α, ξ, β, mulBoundInProof, constantCoeffEqAdd, s₀, t₀, M₀, singleIdentity, evalIdentity, polynomialEqMvPolynomial, eα,
      eβ, mulBoundInProof_3, hc, hna, hnb, hAlgebraMapIdentity_26, hsa, hsbImpl, hM⟩,
    { hX := hac, ha, hb, toAffinePoint, boundedDegreePolynomial, bbImpl, notBallCountable := hnc, gcd := hgcd, idealMembership := hradImpl.trans (by gcongr)
      mulBoundInProof := ⟨hSingleIdentity_28, hSingleIdentity_26, hSingleIdentity_27⟩, constantCoeffEqAdd := ⟨hEvalIdentity_83, hEvalIdentity_86, hEvalIdentity_85⟩, sc := ⟨sc₁, sc₂, sc₃⟩, mulBoundInProof_39, finrankInProof_3, hLogBound_16, hFinrankBound }⟩

private theorem arithmeticFinrank {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    (δ : ℝ) (X : F) (R : NumberFieldSubmoduleMulBoundData F r) (hR : R.PosMatrixSubData X)
    (hMatrixBound : δ * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X)
    (hbig : (arithmeticInProof_8 (finrank ℚ F) r : ℝ) * Arithmetic.modularFormCard.logDiscr F ≤ AbcStatement.ht X) :
    Arithmetic.modularFormCard.RelAevalAllRelData (finrank ℚ F) r δ (AbcStatement.ht X) (arithmeticInProof_8 (finrank ℚ F) r * Arithmetic.modularFormCard.logDiscr F)
        (totalDegreeMul R) := by
  obtain ⟨hallImpl, hCardEqBy_7, hunit, finsuppSingle_53⟩ := arithmeticLeFinrank_2 r hr X R hR hbig
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := arithmeticDistinct_2 r hr δ X R hR hMatrixBound hbig
  exact ⟨mvPolynomialEqZero_47 R, ⟨hc, hm⟩, hallImpl, hCardEqBy_7, hunit, finsuppSingle_53, hnc, hlo, hhi⟩

private theorem oneLePowSuccPosLe (d r : ℕ) : 5 ≤ arithmeticInProof_8 d r := by
  have := Nat.one_le_pow 3 (d + 1) d.succ_pos
  unfold arithmeticInProof_8 arithmeticAbelianHeights_7
  linarith [Nat.zero_le ((d + 1) * r ^ 4)]

theorem arithmeticInProof_249 : Arithmetic.modularFormCard.NumberFieldLmulCharpolyCondition arithmeticInProof_8 := by
  intro F _ _ d r hd hr δ x hValueNonneg hδ1 _ _ hradImpl hbig
  subst hd
  have h5 : (5 : ℝ) ≤ arithmeticInProof_8 (finrank ℚ F) r * Arithmetic.modularFormCard.logDiscr F :=
    (Nat.cast_le.2 (oneLePowSuccPosLe _ r)).trans
      (le_mul_of_one_le_right (by positivity) (oneLeArithmetic F))
  obtain ⟨X, hClosedBallMembership, hX1, hX, hAddLeX, hMatrixBound⟩ :=
    xNeInfinitePlace_2 x δ hValueNonneg.le hδ1 hradImpl (h5.trans hbig)
  obtain ⟨R, hR⟩ := existsFinrankMulNeZero r hr hClosedBallMembership hX1 hX
  exact ⟨AbcStatement.ht X, totalDegreeMul R, hAddLeX, arithmeticFinrank r hr _ X R hR hMatrixBound (hbig.trans hAddLeX)⟩

end ExplicitBounds.AbsNormFinrankPosTheory
