module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.PowBoundAddBoundLamSqLeData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
open RadialMetricAction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : PowBoundAddBoundLamSqLeData s n C₀ p)

omit [NeZero p] in
theorem addIdentity_56 {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (MixedSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0)
    {E L : MixedSampleSpace → Γ} {Q : MixedSampleSpace → Δ} (hu : IsUniformLocal (pairVariables E Q)) (hL : IsUniformLocal L) (hi : Indep (pairVariables E Q) L) :
    projFixedByStabilizer L (y (fun ω => E ω - L ω) ⊞₂ l • entropyFiltration W (pairVariables E Q)) = shiftProj W l y L := by
  obtain ⟨subInProof_14, subalgebraInProof_21, hESubtypeRange⟩ := indepIff.1 hu
  have logMvPolynomial : Indep Q (pairVariables E L) := (indepInProof_12 hi.symm hESubtypeRange).mono (submoduleInjectiveSubmodule _) (by traceDivisibilityY)
  obtain ⟨uD, frameFrame⟩ := indepGt_6 subInProof_14 (indepInProof_3 hi (submoduleInjective _ _)) (submoduleInjectiveSubmodule L)
  have xEqZero : IsFixedByStabilizer (pairVariables E L) (y fun ω => E ω - L ω) := (hy.aevalEqU uD).mono (by traceDivisibilityY)
  have submoduleZMod : IsFixedByStabilizer (pairVariables E L) (l • entropyFiltration W E) := submoduleMatrix_33 eqvSubmodule subInProof_14 (submoduleInjective _ _) l
  have hMulLeQ := (matrixCondition (W := W) subalgebraInProof_21.1).smul l
  have mvPolynomialEval_2 : IsFixedByStabilizer Q (l • entropyFiltration W Q) := submoduleMatrix_7 (submoduleMatrix_3 subalgebraInProof_21.1) l
  rw [(entropyFiltration_pair_and_orthogonal_of_indep hESubtypeRange).1, boxIdentity, boxMidIdentityEq (l • entropyFiltration W E), ← indepIndepGtEq logMvPolynomial hMulLeQ mvPolynomialEval_2 xEqZero submoduleZMod,
    projectionToBaseCongrMatrixEq logMvPolynomial (submoduleInjective_2 _ _) hMulLeQ mvPolynomialEval_2 (submoduleMatrixGt xEqZero submoduleZMod), addIdentity_17 hy l (finTwoArrowEquivLinearIndependent hL uD frameFrame.symm)]
  simp

include h
omit [NeZero p] [W.IsDense] in
theorem zModIdentity_30 {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : MixedSampleSpace → ZMod q} {E : MixedSampleSpace → ZMod m}
    {Q : MixedSampleSpace → Fin (q / m)} (hX : Loc X) (hu : Loc (pairVariables E Q))
    (hpr : eventProbability (fun ω => lieLeNorm X ω ≠ lieLeNorm E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (entropyFiltration W X) (entropyFiltration W (pairVariables E Q)) ≤ 2 * zilberPinkHeightsIdentity s := by
  have back : IsDeterminedBy (pairVariables E Q) fun ω => lieLeNorm E ω + m * (Q ω : ℕ) := fun ω ω' e => by
    have cardInProof_2 : E ω = E ω' := by simpa [zModIdentity_13] using congrArg (Int.cast : ℤ → ZMod m) e
    have m0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [lieLeNorm, cardInProof_2, add_right_inj, mul_eq_mul_left_iff, m0, or_false, Nat.cast_inj] at e
    exact Prod.ext cardInProof_2 (Fin.ext e)
  have univInProof_6 : IsDeterminedBy (fun ω => lieLeNorm E ω + m * (Q ω : ℕ)) (pairVariables E Q) := by traceDivisibilityY
  have card : ∀ {Γ : Type} [Fintype Γ] (Z : MixedSampleSpace → Γ) (f : Γ → ℤ), (Set.range (f ∘ Z)).ncard ≤ Fintype.card Γ :=
    fun Z f => by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, Set.range_comp]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (Set.subset_univ _))
  rw [leAntisymmSetoidBoundEq (zModValInjective X) (by traceDivisibilityY : IsDeterminedBy (lieLeNorm X) X), leAntisymmSetoidBoundEq back univInProof_6]
  refine distLeMul_14 h.powBoundLamLe (hX.rootSharpMordellConjecture (by traceDivisibilityY)) (hu.rootSharpMordellConjecture univInProof_6) (N := q) ?_ ?_ hq hpr
  · exact (card X fun x => x.val).trans_eq (ZMod.card q)
  · refine (card (pairVariables E Q) fun a => a.1.val + m * (a.2 : ℕ)).trans ?_
    simpa using Nat.mul_div_le q m

theorem maximalIdealIdentity_2 {T : TowerConstantsImpl W n s.lam s.subringMembership} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] (hq : Real.log q ≤ s.J)
    (realInProof_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (hLamBound_4 : ρ ≤ s.lam)
    {X' : MixedSampleSpace → ZMod q} {V : MixedSampleSpace → ℤ} (hX : IsUniformLocal X') (hi : Indep X' V) {m : ℝ} (hm : ∀ ω, |(V ω : ℝ)| ≤ m)
    (hmqImpl : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : MixedSampleSpace → ZMod (p ^ n)} (eInProof_3 : IsUniformLocal X₀)
    (hSubmoduleDistinct_5 : eventProbability (fun ω => X₀ ω ≠ submoduleInProof_2 _ (lieLeNorm X') ω) ≤ 2 * s.J⁻¹ ^ 5) (eInProof_2 : IsUniformLocal L₀)
    (hSubmoduleDistinct_3 : eventProbability (fun ω => L₀ ω ≠ submoduleInProof_2 _ V ω) ≤ 2 * s.J⁻¹ ^ 5) : ∃ E₀, FilterPrimesPrimesCondition s E₀ (lieLeNorm X') ∧ ∀ E, FilterPrimesPrimesCondition s E V →
      dist (projFixedByStabilizer V (ρ • T.q j E₀ ⊞₂ s.lamIdentity • entropyFiltration W (mvPolynomialPolynomial_2 X' V))) (s.lamIdentity • T.G (j + 1) E) ≤ √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨cardGt, s4Impl⟩ := h.ncardCard 4
  obtain ⟨hNcardCard, s3Impl⟩ := h.ncardCard 3
  obtain ⟨L, affineInProof, iL, idealInProof_5⟩ := existsSubmoduleZMod (V := submoduleInProof_2 (p ^ n) V) hi.symm (by traceDivisibilityY) eInProof_2
  obtain ⟨E₀, eqvInProof_53, hSubmodule_22, hSubmoduleDistinct_4⟩ := existsSubmoduleZMod (V := submoduleInProof_2 (p ^ n) (lieLeNorm X')) iL.symm (by traceDivisibilityY) eInProof_3
  replace idealInProof_5 := idealInProof_5.trans hSubmoduleDistinct_3
  replace hSubmoduleDistinct_4 := hSubmoduleDistinct_4.trans hSubmoduleDistinct_5
  refine ⟨E₀, ⟨eqvInProof_53, hSubmoduleDistinct_4.trans (by linarith)⟩, fun E hE => ?_⟩
  obtain ⟨hValuationEqValuationIff, subtypeRange⟩ := indepInProof_7 hX iL.symm (submoduleInjective_2 _ _)
  obtain ⟨E'', Q, hESubtypeRange_2, hESubtypeRange, split⟩ := fEqCoeff hle hValuationEqValuationIff subtypeRange
  replace split := split.trans (by exact_mod_cast realInProof_31)
  have wrap := (submoduleZModLePow hX hi hm).trans hmqImpl
  have hIndepIffIdentity_10 := (indepIff.1 hESubtypeRange_2).1
  have uD := (indepGt_6 hIndepIffIdentity_10 (hESubtypeRange.mono (submoduleInjective _ _) (submoduleInjective _ _)) (submoduleInjectiveSubmodule L)).1
  have boundRange : eventProbability (fun ω => E₀ ω ≠ E'' ω - L ω) ≤ s.J⁻¹ ^ 3 := by
    refine (addBound_5 (addBound_10 hSubmoduleDistinct_4 idealInProof_5) (addBound_10 split wrap) fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)
    simp only [not_or, not_not, submoduleInProof_2] at h₁ h₂
    have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) (h₂.1.symm.trans h₂.2)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, zModIdentity_13] at this
    rw [h₁.1, h₁.2, this, add_sub_cancel_right]
  have eqvRefl := T.hLtInProof_2 j hj
  have dq := isOpenMemTarget h.powBoundLamLe h.logBound_27 eqvRefl.eqv (valuationIffComap.1 (T.diagonalLePow j hj)) eqvInProof_53 uD boundRange
  have natStarIdentityGt := zModIdentity_30 (W := W) h hq hValuationEqValuationIff.1 hESubtypeRange_2.1 (split.trans (by linarith))
  have instLogDetMax := isOpenMemTarget h.powBoundLamLe h.logBound_27 (T.eqvReflSubmoduleMatrix (j + 1) hj).eqv (oneSmulGe (T.diffHj (j + 1) hj)) affineInProof hE.1
    ((addBound_5 idealInProof_5 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  set u := ρ • T.q j E₀ ⊞₂ s.lamIdentity • entropyFiltration W (mvPolynomialPolynomial_2 X' V) with hu
  set u' := ρ • T.q j (fun ω => E'' ω - L ω) ⊞₂ s.lamIdentity • entropyFiltration W (pairVariables E'' Q) with hu'
  have e₁ : projFixedByStabilizer (pairVariables L V) u = projFixedByStabilizer V u := resEq hSubmodule_22 (submoduleInjective_2 _ _)
    (submoduleMatrixGt (submoduleMatrix_33 eqvRefl.eqv eqvInProof_53 (by traceDivisibilityY) ρ) (submoduleMatrix_33 eqvSubmodule hValuationEqValuationIff (by traceDivisibilityY) _))
  have e₂ : projFixedByStabilizer (pairVariables L V) u' = projFixedByStabilizer L u' := resEq hESubtypeRange (submoduleInjective _ _)
    (submoduleMatrixGt (submoduleMatrix_33 eqvRefl.eqv uD (by traceDivisibilityY) ρ) (submoduleMatrix_33 eqvSubmodule hESubtypeRange_2 (submoduleInjective _ _) _))
  have e₃ : projFixedByStabilizer L u' = shiftProj W s.lamIdentity (fun E' => ρ • T.q j E') L :=
    addIdentity_56 (eqvSmul eqvRefl.eqv ρ) s.lamIdentity hESubtypeRange_2 affineInProof (indepInProof_2 hESubtypeRange (submoduleInjective _ _))
  have SubmoduleIdealConditionCondition := Real.le_sqrt_of_sq_le (T.hLamGt j hj ρ hρ L affineInProof).2
  have hDistEqBy_26 : dist u u' ≤ 2 := by
    refine (distBound _ _ _ _).trans ?_
    rw [RadialMetricAction.distIdentity, RadialMetricAction.distIdentity, h.lamIdentityEqLam]
    have h₁ : (ρ : ℝ) * dist (T.q j E₀) (T.q j fun ω => E'' ω - L ω) ≤ s.lam * (4 * (2 * s.lam) * zilberPinkHeightsIdentity s) := by
      refine mul_le_mul hLamBound_4 (dq.trans ?_) dist_nonneg h.lamStrictBound.le
      have := h.lamBound_17.2
      have := valueNonneg_23 s
      rw [mul_zero, zero_add]
      gcongr
    have h₂ := mul_le_mul_of_nonneg_left natStarIdentityGt h.lamStrictBound.le
    nlinarith [h.powLePowRightLeTransLe, h.mulLeOne_3 (ϱ := s.lam) (by linarith [h.lamStrictBound]), valueNonneg_23 s, h.lamStrictBound]
  have mInProof_3 : dist (s.lamIdentity • T.G (j + 1) L) (s.lamIdentity • T.G (j + 1) E) ≤ 1 := by
    rw [RadialMetricAction.distIdentity, h.lamIdentityEqLam]
    refine (mul_le_mul_of_nonneg_left instLogDetMax h.lamStrictBound.le).trans ?_
    simpa [mul_left_comm, mul_assoc] using h.mulLeOne_3 (ϱ := s.lam) (by linarith [h.lamStrictBound])
  have evalBoundInProof := (distBound_12 (pairVariables L V) u u').trans hDistEqBy_26
  rw [e₁, e₂, e₃] at evalBoundInProof
  linarith [dist_triangle4 (projFixedByStabilizer V u) (shiftProj W s.lamIdentity (fun E' => ρ • T.q j E') L) (s.lamIdentity • T.G (j + 1) L)
    (s.lamIdentity • T.G (j + 1) E), show dist (shiftProj W s.lamIdentity (fun E' => ρ • T.q j E') L) (s.lamIdentity • T.G (j + 1) L) ≤ _ from SubmoduleIdealConditionCondition]

theorem symDistinct {x x' : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F} {X Y : MixedSampleSpace → ℤ} {Q : ℤ} {E' L₀ : MixedSampleSpace → ZMod (p ^ n)} (hx : IsCenteredEquivariant x)
    (hx' : IsCenteredEquivariant x') (le : Le x (entropyFiltration W)) (eInProof_2 : IsUniformLocal L₀)
    (hSubmoduleDistinct_3 : eventProbability (fun ω => L₀ ω ≠ submoduleInProof_2 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (eInProof : IsUniformLocal E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (hSubmoduleDistinct_2 : eventProbability (fun ω => E' ω ≠ submoduleInProof_2 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, IsUniformLocal (pairVariables E₁ E₂) ∧ eventProbability (fun ω => E₁ ω ≠ submoduleInProof_2 _ X ω ∨ E₂ ω ≠ submoduleInProof_2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, FilterPrimesPrimesCondition s E (fun ω => X ω + Q * Y ω) →
        dist (projFixedByStabilizer (fun ω => X ω + Q * Y ω) (x (isHomogeneousMemAlgebraMap E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * zilberPinkHeightsIdentity s := by
  obtain ⟨cardGt, s4Impl⟩ := h.ncardCard 4
  obtain ⟨hNcardCard, s3Impl⟩ := h.ncardCard 3
  set V := fun ω => X ω + Q * Y ω with hV
  have fVImpl : IsDeterminedBy (submoduleInProof_2 (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, affineInProof, iL, idealInProof_5⟩ := existsSubmoduleZMod hi.symm fVImpl eInProof_2
  replace idealInProof_5 := idealInProof_5.trans hSubmoduleDistinct_3
  obtain ⟨u₁, i₁⟩ := indepGt_6 (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) affineInProof (indepInProof_3 iL (submoduleInjective _ _))
    (by traceDivisibilityY)
  refine ⟨_, E', finTwoArrowEquivLinearIndependent u₁ eInProof i₁, ?_, fun E hE => ?_⟩
  · refine (addBound_5 idealInProof_5 hSubmoduleDistinct_2 fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, submoduleInProof_2, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show isHomogeneousMemAlgebraMap (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [isHomogeneousMemAlgebraMap], boxMidIdentityEq,
    projectionToBaseCongrMatrixEq iL.symm (submoduleInjective_2 _ _) (hx'.isCentered _ eInProof) (hx'.eqv.aevalEqU eInProof) ((hx.eqv.aevalEqU affineInProof).mono (submoduleInjective _ _))]
  have d₁ := distLeAdd_6 h.powBoundLamLe h.logBound_27 hx.eqv (oneSmulGe le) affineInProof hi.2.1 fVImpl idealInProof_5 (by linarith)
  have d₂ := isOpenMemTarget h.powBoundLamLe h.logBound_27 hx.eqv (oneSmulGe le) affineInProof hE.1
    ((addBound_5 idealInProof_5 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (projFixedByStabilizer V (x L)) (x E) (x L)]

end ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
