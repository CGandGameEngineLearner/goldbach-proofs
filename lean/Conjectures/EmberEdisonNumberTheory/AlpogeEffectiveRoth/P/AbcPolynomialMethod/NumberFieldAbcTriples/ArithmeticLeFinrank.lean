import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.PosMatrixSubData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.PowLeMul
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.CanonicalEmbeddingHouse

section

noncomputable section

namespace ExplicitBounds.AbsNormFinrankPosTheory

open NumberField Module
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

variable {F : Type} [Field F] [NumberField F]

private def logFinrank_3 (F : Type) [Field F] [NumberField F] (r : ℕ) : ℝ :=
  ((arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4) * Arithmetic.modularFormCard.logDiscr F

private theorem finrankEqLogFinrank (r : ℕ) :
    (arithmeticInProof_8 (finrank ℚ F) r : ℝ) * Arithmetic.modularFormCard.logDiscr F = 100 * logFinrank_3 F r := by
  have h : (arithmeticInProof_8 (finrank ℚ F) r : ℝ) =
      100 * ((arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4) := by
    simp only [arithmeticInProof_8]
    push_cast
    ring
  rw [logFinrank_3, h, mul_assoc]

private theorem finrankBound_31 : (1 : ℝ) ≤ finrank ℚ F :=
  Nat.one_le_cast.mpr Module.finrank_pos

private theorem arithmeticLeLogFinrank_2 {r : ℕ} (hr : 2 ≤ r) :
    Arithmetic.modularFormCard.logDiscr F ≤ logFinrank_3 F r ∧ finrank ℚ F * Arithmetic.modularFormCard.logDiscr F ≤ logFinrank_3 F r ∧
      r * Arithmetic.modularFormCard.logDiscr F ≤ logFinrank_3 F r ∧
      r * finrank ℚ F * Arithmetic.modularFormCard.logDiscr F ≤ logFinrank_3 F r ∧
      (r : ℝ) ^ 4 * finrank ℚ F * Arithmetic.modularFormCard.logDiscr F ≤ logFinrank_3 F r ∧
      (r : ℝ) ^ 4 * Arithmetic.modularFormCard.logDiscr F ≤ logFinrank_3 F r ∧
      arithmeticAbelianHeights_7 (finrank ℚ F) * Arithmetic.modularFormCard.logDiscr F ≤ logFinrank_3 F r := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ hr1 (by norm_num)
  have h1 : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    mul_le_mul_of_nonneg_right hr4 (by linarith)
  have h2 : (finrank ℚ F : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    le_mul_of_one_le_left (by linarith) (hr1.trans hr4)
  have key : ∀ c : ℝ, c ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) + (finrank ℚ F + 1) * (r : ℝ) ^ 4 →
      c * Arithmetic.modularFormCard.logDiscr F ≤ logFinrank_3 F r :=
    fun c hc => mul_le_mul_of_nonneg_right hc (by linarith [oneLeArithmetic F])
  have hEvalEqBy := key 1 (by linarith)
  rw [one_mul] at hEvalEqBy
  refine ⟨hEvalEqBy, key _ (by linarith), key _ (by linarith),
    key _ (by linarith), key _ (by linarith), key _ (by linarith), key _ (by linarith)⟩

private theorem oneBound_19 {r : ℕ} (hr : 2 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j := by
  unfold ex
  split_ifs with h
  · omega
  · have : (j : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega

private theorem arithmeticBound_26 (n : ℤ) (y : 𝓞 F) :
    Arithmetic.modularFormCard.varLocalHeight ((n : 𝓞 F) * y) ≤ Arithmetic.intLogHeight n + Arithmetic.modularFormCard.varLocalHeight y := by
  have := mulLeAdd_3 (n : 𝓞 F) y
  rwa [arithmeticEqLog] at this

private theorem arithmeticBound_34 {r : ℕ} (hr : 2 ≤ r) {u : Fin (r ^ 2 + 1) → 𝓞 F} {n : ℤ}
    {y : 𝓞 F} (h : LogFinrankCondition_2 r u n y) :
    Arithmetic.modularFormCard.varLocalHeight (∏ j, u j ^ ex r j) ≤ Arithmetic.modularFormCard.varLocalHeight y + (r : ℝ) ^ 4 * Arithmetic.modularFormCard.logDiscr F ∧
      Arithmetic.modularFormCard.varLocalHeight (∏ j, u j ^ (ex r j - 1)) ≤ Arithmetic.modularFormCard.varLocalHeight y + (r : ℝ) ^ 4 * Arithmetic.modularFormCard.logDiscr F ∧
      ∀ j, Arithmetic.modularFormCard.varLocalHeight (u j) ≤ Arithmetic.modularFormCard.varLocalHeight y + (r : ℝ) ^ 4 * Arithmetic.modularFormCard.logDiscr F := by
  refine ⟨h.2.1 _ fun _ => le_rfl, h.2.1 _ fun _ => Nat.sub_le _ _, fun j => ?_⟩
  have := h.2.1 (Pi.single j 1) fun i => by
    rcases eq_or_ne i j with rfl | hij
    · simpa using oneBound_19 hr i
    · simp [hij]
  rwa [show ∏ i, u i ^ (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i = u j by
    simp [Pi.single_apply, pow_ite]] at this

private theorem arithmeticBound_27 {r : ℕ} {ζ α y : 𝓞 F} {s : ℤ}
    (h : LogFinrankCondition_3 r ζ α s y) (hy : y ≠ 0) :
    Arithmetic.modularFormCard.varLocalHeight (y * ζ ^ r) ≤ Arithmetic.modularFormCard.varLocalHeight y + r * Arithmetic.modularFormCard.logDiscr F := by
  have : normFinrank y / finrank ℚ F ≤ Arithmetic.modularFormCard.varLocalHeight y := by
    rw [div_le_iff₀ (by linarith [finrankBound_31 (F := F)]), mul_comm]
    exact (normFinrankNonneg y hy).2
  exact h.2.1.trans (add_le_add_left this _)

section RedData

variable {r : ℕ} {X : F} {R : NumberFieldSubmoduleMulBoundData F r}

private theorem arithmeticLeAbcStatement_3 (hr : 2 ≤ r) (hR : R.PosMatrixSubData X) :
    Arithmetic.modularFormCard.varLocalHeight R.a ≤ AbcStatement.ht X + 6 * logFinrank_3 F r ∧
      Arithmetic.modularFormCard.varLocalHeight (R.c - R.a) ≤ AbcStatement.ht X + 6 * logFinrank_3 F r ∧
      Arithmetic.modularFormCard.varLocalHeight R.c ≤ AbcStatement.ht X + 6 * logFinrank_3 F r := by
  obtain ⟨hEvalEqBy, hFinrankEqTof_3, -⟩ := arithmeticLeLogFinrank_2 (F := F) hr
  have hd : (finrank ℚ F : ℝ) ≤ finrank ℚ F * Arithmetic.modularFormCard.logDiscr F :=
    le_mul_of_one_le_right (by positivity) (oneLeArithmetic F)
  have := oneLeArithmetic F
  exact ⟨by linarith [hR.boundedDegreePolynomial], by linarith [hR.bbImpl], by linarith [hR.toAffinePoint]⟩

private theorem arithmeticLeLogFinrank (hr : 2 ≤ r) (hR : R.PosMatrixSubData X) :
    Arithmetic.intLogHeight (R.mulBoundInProof ^ r) ≤ logFinrank_3 F r ∧ Arithmetic.intLogHeight (R.constantCoeffEqAdd ^ r) ≤ logFinrank_3 F r ∧
      Arithmetic.intLogHeight R.sumLeMul ≤ logFinrank_3 F r ∧ Arithmetic.intLogHeight R.nb ≤ logFinrank_3 F r ∧
      Arithmetic.intLogHeight R.notBallCountable ≤ logFinrank_3 F r ∧ Arithmetic.intLogHeight R.M₀ ≤ 2 * logFinrank_3 F r := by
  obtain ⟨-, hFinrankEqTof_3, -, hFinrankEqTof_2, hFinrankEqTof, -, hFinrank_12⟩ := arithmeticLeLogFinrank_2 (F := F) hr
  obtain ⟨hna, hnb, hnc, hsa, hsbImpl, hOneBound_23⟩ := R.hn
  have hpowImpl (s : ℤ) (hs : s ≠ 0) (h : Real.log |(s : ℝ)| ≤ finrank ℚ F * Arithmetic.modularFormCard.logDiscr F) :
      Arithmetic.intLogHeight (s ^ r) ≤ logFinrank_3 F r := by
    have := powLeMul_5 s r
    rw [logIdentity_9 _ hs] at this
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hint (s : ℤ) (hs : s ≠ 0)
      (h : Real.log |(s : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * Arithmetic.modularFormCard.logDiscr F) :
      Arithmetic.intLogHeight s ≤ logFinrank_3 F r := by
    rw [logIdentity_9 _ hs]
    linarith
  refine ⟨hpowImpl _ hsa hR.mulBoundInProof_39.1, hpowImpl _ hsbImpl hR.finrankInProof_3.1, hint _ hna hR.mulBoundInProof.1, hint _ hnb hR.constantCoeffEqAdd.1,
    hint _ hnc hR.sc.1, ?_⟩
  rw [logIdentity_9 _ hOneBound_23]
  linarith [hR.hLogBound_16, hR.gcd]

private theorem arithmeticLeLogFinrank_3 (hr : 2 ≤ r) (hR : R.PosMatrixSubData X) :
    Arithmetic.intLogHeight R.mulBoundInProof_121 ≤ 5 * logFinrank_3 F r ∧ Arithmetic.intLogHeight R.evalIff ≤ 7 * logFinrank_3 F r := by
  obtain ⟨hMulBoundIdentity_7, hPowIdentity_304, hLint_3, hLint, hLint_2, hFinrank_9⟩ := arithmeticLeLogFinrank hr hR
  have h : Arithmetic.intLogHeight R.mulBoundInProof_121 ≤ 5 * logFinrank_3 F r := by
    unfold NumberFieldSubmoduleMulBoundData.mulBoundInProof_121
    linarith [arithmeticBound_4 (R.mulBoundInProof ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb) R.notBallCountable,
      arithmeticBound_4 (R.mulBoundInProof ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul) R.nb, arithmeticBound_4 (R.mulBoundInProof ^ r * R.constantCoeffEqAdd ^ r) R.sumLeMul,
      arithmeticBound_4 (R.mulBoundInProof ^ r) (R.constantCoeffEqAdd ^ r)]
  refine ⟨h, ?_⟩
  unfold NumberFieldSubmoduleMulBoundData.evalIff
  linarith [arithmeticBound_4 R.M₀ R.mulBoundInProof_121]

private theorem arithmeticLeAbcStatement_2 (hr : 2 ≤ r) (hR : R.PosMatrixSubData X) :
    Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.coeffGt) ≤ AbcStatement.ht X / r + 4 * logFinrank_3 F r ∧
      Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.equivPerm_2) ≤ AbcStatement.ht X / r + 4 * logFinrank_3 F r := by
  obtain ⟨hla, hlb, -⟩ := arithmeticLeAbcStatement_3 hr hR
  obtain ⟨hEvalEqBy, hFinrankEqTof_3, -⟩ := arithmeticLeLogFinrank_2 (F := F) hr
  have hr2Impl : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hT : 0 ≤ logFinrank_3 F r := by linarith [oneLeArithmetic F]
  have hdivImpl (y : 𝓞 F) (hy : Arithmetic.modularFormCard.varLocalHeight y ≤ AbcStatement.ht X + 6 * logFinrank_3 F r) :
      Arithmetic.modularFormCard.varLocalHeight y / r ≤ AbcStatement.ht X / r + 3 * logFinrank_3 F r := by
    have h2 : 6 * logFinrank_3 F r / r ≤ 3 * logFinrank_3 F r := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_left hr2Impl hT]
    calc Arithmetic.modularFormCard.varLocalHeight y / r ≤ (AbcStatement.ht X + 6 * logFinrank_3 F r) / r :=
          div_le_div_of_nonneg_right hy (by linarith)
      _ = AbcStatement.ht X / r + 6 * logFinrank_3 F r / r := add_div _ _ _
      _ ≤ AbcStatement.ht X / r + 3 * logFinrank_3 F r := add_le_add_right h2 _
  constructor
  · calc Arithmetic.modularFormCard.varLocalHeight R.α ≤ Arithmetic.modularFormCard.varLocalHeight R.a / r + finrank ℚ F * Arithmetic.modularFormCard.logDiscr F := hR.mulBoundInProof_39.2.2
      _ ≤ AbcStatement.ht X / r + 3 * logFinrank_3 F r + logFinrank_3 F r := add_le_add (hdivImpl _ hla) hFinrankEqTof_3
      _ = AbcStatement.ht X / r + 4 * logFinrank_3 F r := by ring
  · calc Arithmetic.modularFormCard.varLocalHeight R.β ≤ Arithmetic.modularFormCard.varLocalHeight (R.c - R.a) / r + finrank ℚ F * Arithmetic.modularFormCard.logDiscr F := hR.finrankInProof_3.2.2
      _ ≤ AbcStatement.ht X / r + 3 * logFinrank_3 F r + logFinrank_3 F r := add_le_add (hdivImpl _ hlb) hFinrankEqTof_3
      _ = AbcStatement.ht X / r + 4 * logFinrank_3 F r := by ring

private theorem arithmeticLeAbcStatement_4 (hr : 2 ≤ r) (hR : R.PosMatrixSubData X) :
    Arithmetic.modularFormCard.varLocalHeight (R.a * R.ζ ^ r) ≤ AbcStatement.ht X + 7 * logFinrank_3 F r ∧
      Arithmetic.modularFormCard.varLocalHeight ((R.c - R.a) * R.ξ ^ r) ≤ AbcStatement.ht X + 7 * logFinrank_3 F r := by
  obtain ⟨hla, hlb, -⟩ := arithmeticLeAbcStatement_3 hr hR
  obtain ⟨-, -, matrixInProof_462, -⟩ := arithmeticLeLogFinrank_2 (F := F) hr
  exact ⟨by linarith [arithmeticBound_27 hR.mulBoundInProof_39 hR.ha],
    by linarith [arithmeticBound_27 hR.finrankInProof_3 hR.hb]⟩

private theorem arithmeticLeAbcStatement_5 (hr : 2 ≤ r) (hR : R.PosMatrixSubData X) :
    Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.aevalEqCoeff) ≤ AbcStatement.ht X + 18 * logFinrank_3 F r ∧
      Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.b0Impl) ≤ AbcStatement.ht X + 18 * logFinrank_3 F r := by
  obtain ⟨hMulBoundIdentity_7, hPowIdentity_304, hLint_3, hLint, hLint_2, -⟩ := arithmeticLeLogFinrank hr hR
  obtain ⟨-, hIntValuationEqZeroLtIff⟩ := arithmeticLeLogFinrank_3 hr hR
  obtain ⟨hFinrank_10, hKaehlerDifferentialIdentity_4⟩ := arithmeticLeAbcStatement_4 hr hR
  constructor
  · have e : totalDegreeMul R Arithmetic.modularFormCard.LtImpl.aevalEqCoeff =
        ((R.evalIff * (R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable * R.sumLeMul) : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
      change (R.evalIff : 𝓞 F) * R.finrankInProof_5 * R.finrankInProof_9 = _
      unfold NumberFieldSubmoduleMulBoundData.finrankInProof_9 NumberFieldSubmoduleMulBoundData.finrankInProof_5
      push_cast
      linear_combination (-((R.evalIff : 𝓞 F) * R.ζ ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable)) * R.singleIdentity
    rw [e]
    linarith [arithmeticBound_26 (R.evalIff * (R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable * R.sumLeMul)) (R.a * R.ζ ^ r),
      arithmeticBound_4 R.evalIff (R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable * R.sumLeMul),
      arithmeticBound_4 (R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable) R.sumLeMul,
      arithmeticBound_4 (R.constantCoeffEqAdd ^ r * R.nb) R.notBallCountable, arithmeticBound_4 (R.constantCoeffEqAdd ^ r) R.nb]
  · have e : totalDegreeMul R Arithmetic.modularFormCard.LtImpl.b0Impl =
        ((R.evalIff * (R.mulBoundInProof ^ r * R.sumLeMul * R.notBallCountable * R.nb) : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      change (R.evalIff : 𝓞 F) * R.monoMulLeMulOfNonnegRight * R.mulBoundInProof_130 = _
      unfold NumberFieldSubmoduleMulBoundData.mulBoundInProof_130 NumberFieldSubmoduleMulBoundData.monoMulLeMulOfNonnegRight
      push_cast
      linear_combination (-((R.evalIff : 𝓞 F) * R.ξ ^ r * (R.mulBoundInProof : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable)) * R.evalIdentity
    rw [e]
    linarith [arithmeticBound_26 (R.evalIff * (R.mulBoundInProof ^ r * R.sumLeMul * R.notBallCountable * R.nb)) ((R.c - R.a) * R.ξ ^ r),
      arithmeticBound_4 R.evalIff (R.mulBoundInProof ^ r * R.sumLeMul * R.notBallCountable * R.nb),
      arithmeticBound_4 (R.mulBoundInProof ^ r * R.sumLeMul * R.notBallCountable) R.nb,
      arithmeticBound_4 (R.mulBoundInProof ^ r * R.sumLeMul) R.notBallCountable, arithmeticBound_4 (R.mulBoundInProof ^ r) R.sumLeMul]

private theorem arithmeticLeAbcStatement (hr : 2 ≤ r) (hR : R.PosMatrixSubData X) :
    Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.a) ≤ AbcStatement.ht X + 18 * logFinrank_3 F r ∧
      Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.b) ≤ AbcStatement.ht X + 18 * logFinrank_3 F r ∧
      Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.c) ≤ AbcStatement.ht X + 18 * logFinrank_3 F r ∧
      Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.m) ≤ 14 * logFinrank_3 F r := by
  obtain ⟨hla, hlb, hlc⟩ := arithmeticLeAbcStatement_3 hr hR
  obtain ⟨hOrd_10, hIntValuationEqZeroLtIff⟩ := arithmeticLeLogFinrank_3 hr hR
  have h (y : 𝓞 F) (hy : Arithmetic.modularFormCard.varLocalHeight y ≤ AbcStatement.ht X + 6 * logFinrank_3 F r) :
      Arithmetic.modularFormCard.varLocalHeight ((R.evalIff : 𝓞 F) * (R.mulBoundInProof_121 : 𝓞 F) * y) ≤
        AbcStatement.ht X + 18 * logFinrank_3 F r := by
    rw [← Int.cast_mul]
    linarith [arithmeticBound_26 (R.evalIff * R.mulBoundInProof_121) y, arithmeticBound_4 R.evalIff R.mulBoundInProof_121]
  refine ⟨h _ hla, h _ hlb, h _ hlc, ?_⟩
  change Arithmetic.modularFormCard.varLocalHeight ((R.evalIff : 𝓞 F) ^ 2) ≤ _
  rw [← Int.cast_pow, arithmeticEqLog]
  have := powLeMul_5 R.evalIff 2
  norm_num at this
  linarith

private theorem arithmeticLeFinrank_5 (hr : 2 ≤ r) (hR : R.PosMatrixSubData X) :
    Arithmetic.modularFormCard.varLocalHeight R.finrankInProof_9 ≤ finrank ℚ F * AbcStatement.ht X + 11 * (finrank ℚ F * logFinrank_3 F r) ∧
      Arithmetic.modularFormCard.varLocalHeight R.mulBoundInProof_130 ≤ finrank ℚ F * AbcStatement.ht X + 11 * (finrank ℚ F * logFinrank_3 F r) ∧
      Arithmetic.modularFormCard.varLocalHeight R.mulBoundInProof_210 ≤ finrank ℚ F * AbcStatement.ht X + 12 * (finrank ℚ F * logFinrank_3 F r) := by
  obtain ⟨hEvalEqBy, -, -, -, -, hPowEqTof, -⟩ := arithmeticLeLogFinrank_2 (F := F) hr
  obtain ⟨hMulBoundIdentity_7, hPowIdentity_304, hLint_3, hLint, hLint_2, -⟩ := arithmeticLeLogFinrank hr hR
  obtain ⟨hla, hlb, hlc⟩ := arithmeticLeAbcStatement_3 hr hR
  obtain ⟨hFinrank_10, hKaehlerDifferentialIdentity_4⟩ := arithmeticLeAbcStatement_4 hr hR
  obtain ⟨hU, -⟩ := arithmeticBound_34 hr hR.mulBoundInProof
  obtain ⟨hV, -⟩ := arithmeticBound_34 hr hR.constantCoeffEqAdd
  obtain ⟨hW, -⟩ := arithmeticBound_34 hr hR.sc
  obtain ⟨hna, hnb, hnc, -⟩ := R.hn
  have hd := finrankBound_31 (F := F)
  have hd1Impl : (0 : ℝ) ≤ finrank ℚ F - 1 := by linarith
  have hdT : logFinrank_3 F r ≤ finrank ℚ F * logFinrank_3 F r :=
    le_mul_of_one_le_left (by linarith [oneLeArithmetic F]) hd
  have hU0Impl : ∏ j, R.arithmeticActionDistBound j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.singleIdentity ▸ mul_ne_zero (Int.cast_ne_zero.mpr hna) hR.ha)
  have hV0 : ∏ j, R.ub j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.evalIdentity ▸ mul_ne_zero (Int.cast_ne_zero.mpr hnb) hR.hb)
  have hPolynomialGtAlgebraMap : ∏ j, R.submoduleInProof_54 j ^ ex r j ≠ 0 :=
    left_ne_zero_of_mul (R.polynomialEqMvPolynomial ▸ mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc)
  have la₂ : Arithmetic.modularFormCard.varLocalHeight (R.ζ ^ r * R.a₂) ≤
      finrank ℚ F * AbcStatement.ht X + 8 * (finrank ℚ F * logFinrank_3 F r) := by
    have := arithmeticBound_3 (R.ζ ^ r * R.a₂) _ hU0Impl
    rw [show R.ζ ^ r * R.a₂ * ∏ j, R.arithmeticActionDistBound j ^ ex r j = (R.sumLeMul : 𝓞 F) * (R.a * R.ζ ^ r) by
      linear_combination (-(R.ζ ^ r)) * R.singleIdentity] at this
    linarith [arithmeticBound_26 R.sumLeMul (R.a * R.ζ ^ r),
      mul_le_mul_of_nonneg_left (hU.trans (by linarith : _ ≤ AbcStatement.ht X + 7 * logFinrank_3 F r)) hd1Impl]
  have lb₂ : Arithmetic.modularFormCard.varLocalHeight (R.ξ ^ r * R.b₂) ≤
      finrank ℚ F * AbcStatement.ht X + 8 * (finrank ℚ F * logFinrank_3 F r) := by
    have := arithmeticBound_3 (R.ξ ^ r * R.b₂) _ hV0
    rw [show R.ξ ^ r * R.b₂ * ∏ j, R.ub j ^ ex r j = (R.nb : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) by
      linear_combination (-(R.ξ ^ r)) * R.evalIdentity] at this
    linarith [arithmeticBound_26 R.nb ((R.c - R.a) * R.ξ ^ r),
      mul_le_mul_of_nonneg_left (hV.trans (by linarith : _ ≤ AbcStatement.ht X + 7 * logFinrank_3 F r)) hd1Impl]
  have hArithmeticEqBy_8 : Arithmetic.modularFormCard.varLocalHeight R.c₂ ≤ finrank ℚ F * AbcStatement.ht X + 8 * (finrank ℚ F * logFinrank_3 F r) := by
    have := arithmeticBound_3 R.c₂ _ hPolynomialGtAlgebraMap
    rw [show R.c₂ * ∏ j, R.submoduleInProof_54 j ^ ex r j = (R.notBallCountable : 𝓞 F) * R.c by rw [R.polynomialEqMvPolynomial, mul_comm]] at this
    linarith [arithmeticBound_26 R.notBallCountable R.c, oneLeArithmetic F,
      mul_le_mul_of_nonneg_left (hW.trans (by linarith : _ ≤ AbcStatement.ht X + 7 * logFinrank_3 F r)) hd1Impl]
  refine ⟨?_, ?_, ?_⟩
  · rw [show R.finrankInProof_9 = ((R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable : ℤ) : 𝓞 F) * (R.ζ ^ r * R.a₂) by
      unfold NumberFieldSubmoduleMulBoundData.finrankInProof_9; push_cast; ring]
    linarith [arithmeticBound_26 (R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable) (R.ζ ^ r * R.a₂),
      arithmeticBound_4 (R.constantCoeffEqAdd ^ r * R.nb) R.notBallCountable, arithmeticBound_4 (R.constantCoeffEqAdd ^ r) R.nb]
  · rw [show R.mulBoundInProof_130 = ((R.mulBoundInProof ^ r * R.sumLeMul * R.notBallCountable : ℤ) : 𝓞 F) * (R.ξ ^ r * R.b₂) by
      unfold NumberFieldSubmoduleMulBoundData.mulBoundInProof_130; push_cast; ring]
    linarith [arithmeticBound_26 (R.mulBoundInProof ^ r * R.sumLeMul * R.notBallCountable) (R.ξ ^ r * R.b₂),
      arithmeticBound_4 (R.mulBoundInProof ^ r * R.sumLeMul) R.notBallCountable, arithmeticBound_4 (R.mulBoundInProof ^ r) R.sumLeMul]
  · rw [show R.mulBoundInProof_210 = ((R.mulBoundInProof ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb : ℤ) : 𝓞 F) * R.c₂ by
      unfold NumberFieldSubmoduleMulBoundData.mulBoundInProof_210; push_cast; ring]
    linarith [arithmeticBound_26 (R.mulBoundInProof ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb) R.c₂,
      arithmeticBound_4 (R.mulBoundInProof ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul) R.nb, arithmeticBound_4 (R.mulBoundInProof ^ r * R.constantCoeffEqAdd ^ r) R.sumLeMul,
      arithmeticBound_4 (R.mulBoundInProof ^ r) (R.constantCoeffEqAdd ^ r)]

private theorem arithmeticLeFinrank_4 (hr : 2 ≤ r) (hR : R.PosMatrixSubData X) :
    Arithmetic.modularFormCard.varLocalHeight R.t₀ ≤ 2 * (finrank ℚ F * AbcStatement.ht X) + 11 * (finrank ℚ F * logFinrank_3 F r) ∧
      Arithmetic.modularFormCard.varLocalHeight (R.s₀ + R.t₀) ≤
        2 * (finrank ℚ F * AbcStatement.ht X) + 12 * (finrank ℚ F * logFinrank_3 F r) := by
  obtain ⟨hEvalEqBy, hFinrankEqTof_3, -, -, -, -, hFinrank_12⟩ := arithmeticLeLogFinrank_2 (F := F) hr
  obtain ⟨-, -, -, -, -, hFinrank_9⟩ := arithmeticLeLogFinrank hr hR
  obtain ⟨hla, -, hlc⟩ := arithmeticLeAbcStatement_3 hr hR
  have hd := finrankBound_31 (F := F)
  have hdT : logFinrank_3 F r ≤ finrank ℚ F * logFinrank_3 F r :=
    le_mul_of_one_le_left (by linarith [oneLeArithmetic F]) hd
  have hc := mul_le_mul_of_nonneg_left hR.toAffinePoint (by linarith : (0 : ℝ) ≤ finrank ℚ F)
  have hc0 := mul_nonneg (by linarith : (0 : ℝ) ≤ finrank ℚ F) (arithmeticNonneg R.c)
  have ls₀ : Arithmetic.modularFormCard.varLocalHeight R.s₀ ≤ finrank ℚ F * AbcStatement.ht X + 2 * (finrank ℚ F * logFinrank_3 F r) := by
    linarith [hR.hFinrankBound]
  have hFilterEqBy_7 : Arithmetic.modularFormCard.varLocalHeight R.t₀ ≤
      2 * (finrank ℚ F * AbcStatement.ht X) + 11 * (finrank ℚ F * logFinrank_3 F r) := by
    have := arithmeticBound_3 R.t₀ R.c R.hc
    rw [show R.t₀ * R.c = (R.M₀ : 𝓞 F) + -(R.s₀ * R.a) by linear_combination R.mulBoundInProof_3] at this
    have hsum := addLeMax_5 (R.M₀ : 𝓞 F) (-(R.s₀ * R.a))
    rw [arithmeticEqLog, houseCanonicalEmbeddingEq] at hsum
    linarith [max_le_add_of_nonneg (arithmeticNonneg_4 R.M₀) (arithmeticNonneg (R.s₀ * R.a)),
      mulLeAdd_3 R.s₀ R.a, mul_le_mul_of_nonneg_left hlc (by linarith : (0 : ℝ) ≤ finrank ℚ F - 1),
      oneLeArithmetic F]
  have hmax : max (Arithmetic.modularFormCard.varLocalHeight R.s₀) (Arithmetic.modularFormCard.varLocalHeight R.t₀) ≤
      2 * (finrank ℚ F * AbcStatement.ht X) + 11 * (finrank ℚ F * logFinrank_3 F r) :=
    max_le (by linarith [oneLeArithmetic F]) hFilterEqBy_7
  exact ⟨hFilterEqBy_7, by linarith [addLeMax_5 R.s₀ R.t₀, oneLeArithmetic F]⟩

private theorem arithmeticLeFinrank_3 (hr : 2 ≤ r) (hR : R.PosMatrixSubData X)
    (hbig : 100 * logFinrank_3 F r ≤ AbcStatement.ht X) (x : Arithmetic.modularFormCard.LtImpl r) :
    Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R x) ≤ 10 * finrank ℚ F * AbcStatement.ht X := by
  obtain ⟨hEvalEqBy, -, -, -, -, hPowEqTof, -⟩ := arithmeticLeLogFinrank_2 (F := F) hr
  obtain ⟨hla, hlb, hlc⟩ := arithmeticLeAbcStatement_3 hr hR
  obtain ⟨finiteIndexInProof_46, hFinrank_11⟩ := arithmeticLeAbcStatement_5 hr hR
  obtain ⟨la, lb, lc, lm⟩ := arithmeticLeAbcStatement hr hR
  obtain ⟨la₁, lb₁, hFinrank_8⟩ := arithmeticLeFinrank_5 hr hR
  obtain ⟨hFilterEqBy_7, mvPolynomialEqRange⟩ := arithmeticLeFinrank_4 hr hR
  obtain ⟨-, ga, arithmeticActionDistBound⟩ := arithmeticBound_34 hr hR.mulBoundInProof
  obtain ⟨-, gb, ub⟩ := arithmeticBound_34 hr hR.constantCoeffEqAdd
  obtain ⟨-, gc, submoduleInProof_54⟩ := arithmeticBound_34 hr hR.sc
  have hd := finrankBound_31 (F := F)
  have hL := oneLeArithmetic F
  have hT : 0 ≤ logFinrank_3 F r := by linarith
  have hH : 0 ≤ AbcStatement.ht X := by linarith
  have hdT : logFinrank_3 F r ≤ finrank ℚ F * logFinrank_3 F r := le_mul_of_one_le_left hT hd
  have isIntegralInProof_187 : AbcStatement.ht X ≤ finrank ℚ F * AbcStatement.ht X := le_mul_of_one_le_left hH hd
  have hFinrankEqBy_41 : 100 * (finrank ℚ F * logFinrank_3 F r) ≤ finrank ℚ F * AbcStatement.ht X := by
    linarith [mul_le_mul_of_nonneg_left hbig (by linarith : (0 : ℝ) ≤ finrank ℚ F)]
  obtain ⟨lα, hCardIdentity_47⟩ : Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.coeffGt) ≤ AbcStatement.ht X + 4 * logFinrank_3 F r ∧
      Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.equivPerm_2) ≤ AbcStatement.ht X + 4 * logFinrank_3 F r := by
    have coeffCondition_100 : AbcStatement.ht X / r ≤ AbcStatement.ht X :=
      div_le_self hH (by exact_mod_cast (by omega : 1 ≤ r))
    obtain ⟨lα, hCardIdentity_47⟩ := arithmeticLeAbcStatement_2 hr hR
    exact ⟨lα.trans (add_le_add_left coeffCondition_100 _), hCardIdentity_47.trans (add_le_add_left coeffCondition_100 _)⟩
  rcases x with i | i | ⟨v, j⟩
  · fin_cases i
    · exact lα.trans (by linarith)
    · exact hCardIdentity_47.trans (by linarith)
    · exact finiteIndexInProof_46.trans (by linarith)
    · exact hFinrank_11.trans (by linarith)
    · exact la.trans (by linarith)
    · exact lb.trans (by linarith)
    · exact lc.trans (by linarith)
    · exact lm.trans (by linarith)
    · exact hFilterEqBy_7.trans (by linarith)
    · exact mvPolynomialEqRange.trans (by linarith)
    · change Arithmetic.modularFormCard.varLocalHeight R.submoduleInProof_333 ≤ _
      unfold NumberFieldSubmoduleMulBoundData.submoduleInProof_333
      linarith [mulLeAdd_3 ((∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) * ∏ j, R.ub j ^ (ex r j - 1))
          (∏ j, R.submoduleInProof_54 j ^ (ex r j - 1)),
        mulLeAdd_3 (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))]
  · fin_cases i
    · change Arithmetic.modularFormCard.varLocalHeight (R.t₀ * R.mulBoundInProof_130 * R.mulBoundInProof_210) ≤ _
      linarith [mulLeAdd_3 (R.t₀ * R.mulBoundInProof_130) R.mulBoundInProof_210, mulLeAdd_3 R.t₀ R.mulBoundInProof_130]
    · change Arithmetic.modularFormCard.varLocalHeight ((R.s₀ + R.t₀) * R.finrankInProof_9 * R.mulBoundInProof_210) ≤ _
      linarith [mulLeAdd_3 ((R.s₀ + R.t₀) * R.finrankInProof_9) R.mulBoundInProof_210,
        mulLeAdd_3 (R.s₀ + R.t₀) R.finrankInProof_9]
    · change Arithmetic.modularFormCard.varLocalHeight (R.t₀ * R.mulBoundInProof_130 * R.finrankInProof_9 -
        (R.s₀ + R.t₀) * R.finrankInProof_9 * R.mulBoundInProof_130) ≤ _
      have hsub := addLeMax_5 (R.t₀ * R.mulBoundInProof_130 * R.finrankInProof_9)
        (-((R.s₀ + R.t₀) * R.finrankInProof_9 * R.mulBoundInProof_130))
      rw [houseCanonicalEmbeddingEq, ← sub_eq_add_neg] at hsub
      have hmax : max (Arithmetic.modularFormCard.varLocalHeight (R.t₀ * R.mulBoundInProof_130 * R.finrankInProof_9))
          (Arithmetic.modularFormCard.varLocalHeight ((R.s₀ + R.t₀) * R.finrankInProof_9 * R.mulBoundInProof_130)) ≤
          4 * (finrank ℚ F * AbcStatement.ht X) + 34 * (finrank ℚ F * logFinrank_3 F r) :=
        max_le
          (by linarith [mulLeAdd_3 (R.t₀ * R.mulBoundInProof_130) R.finrankInProof_9, mulLeAdd_3 R.t₀ R.mulBoundInProof_130])
          (by linarith [mulLeAdd_3 ((R.s₀ + R.t₀) * R.finrankInProof_9) R.mulBoundInProof_130,
            mulLeAdd_3 (R.s₀ + R.t₀) R.finrankInProof_9])
      linarith
  · fin_cases v
    · exact (arithmeticActionDistBound j).trans (by linarith)
    · exact (ub j).trans (by linarith)
    · exact (submoduleInProof_54 j).trans (by linarith)

end RedData

theorem arithmeticLeFinrank_2 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (X : F)
    (R : NumberFieldSubmoduleMulBoundData F r) (hR : R.PosMatrixSubData X)
    (hbig : (arithmeticInProof_8 (finrank ℚ F) r : ℝ) * Arithmetic.modularFormCard.logDiscr F ≤ AbcStatement.ht X) :
    (∀ x, Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R x) ≤ 10 * finrank ℚ F * AbcStatement.ht X) ∧
      (∀ x ∈ ({Arithmetic.modularFormCard.LtImpl.aevalEqCoeff, Arithmetic.modularFormCard.LtImpl.b0Impl, Arithmetic.modularFormCard.LtImpl.a, Arithmetic.modularFormCard.LtImpl.b, Arithmetic.modularFormCard.LtImpl.c} :
          Set (Arithmetic.modularFormCard.LtImpl r)),
        Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R x) ≤ AbcStatement.ht X + arithmeticInProof_8 (finrank ℚ F) r * Arithmetic.modularFormCard.logDiscr F) ∧
      (Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.coeffGt) ≤
          AbcStatement.ht X / r + arithmeticInProof_8 (finrank ℚ F) r * Arithmetic.modularFormCard.logDiscr F ∧
        Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.equivPerm_2) ≤
          AbcStatement.ht X / r + arithmeticInProof_8 (finrank ℚ F) r * Arithmetic.modularFormCard.logDiscr F) ∧
      Arithmetic.modularFormCard.varLocalHeight (totalDegreeMul R Arithmetic.modularFormCard.LtImpl.m) ≤ arithmeticInProof_8 (finrank ℚ F) r * Arithmetic.modularFormCard.logDiscr F := by
  rw [finrankEqLogFinrank] at hbig ⊢
  obtain ⟨finiteIndexInProof_46, hFinrank_11⟩ := arithmeticLeAbcStatement_5 hr hR
  obtain ⟨la, lb, lc, lm⟩ := arithmeticLeAbcStatement hr hR
  have hT : 0 ≤ logFinrank_3 F r := by
    linarith [(arithmeticLeLogFinrank_2 (F := F) hr).1, oneLeArithmetic F]
  refine ⟨arithmeticLeFinrank_3 hr hR hbig, fun x hx => ?_, ?_, by linarith⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> linarith
  · have h4 : 4 * logFinrank_3 F r ≤ 100 * logFinrank_3 F r := by linarith
    obtain ⟨lα, hCardIdentity_47⟩ := arithmeticLeAbcStatement_2 hr hR
    exact ⟨lα.trans (add_le_add_right h4 _), hCardIdentity_47.trans (add_le_add_right h4 _)⟩

end ExplicitBounds.AbsNormFinrankPosTheory
