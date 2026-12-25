module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.PowBoundAddBoundLamSqLeData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
open RadialMetricAction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : PowBoundAddBoundLamSqLeData s n C₀ p)
  {T : TowerConstantsImpl W n s.lam s.subringMembership} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q']
  (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (MixedSampleSpace → ZMod q) → W.M.F} (hS : submoduleInProof_7 T j δ yo)
  (hP : PderivGtCondition T s j δ q' yo)
  (mulEqCard : ∀ Y : MixedSampleSpace → ZMod q', IsUniformLocal Y →
    ∃ E : MixedSampleSpace → ZMod (p ^ n), IsUniformLocal E ∧ eventProbability (fun ω => E ω ≠ submoduleInProof_2 _ (lieLeNorm Y) ω) ≤ 2 * s.J⁻¹ ^ 5)
include h hq hS hP mulEqCard

theorem zModLeDist_2 {Δ : Type} {X₁ : MixedSampleSpace → ZMod q} {A : MixedSampleSpace → Δ} {Z : MixedSampleSpace → ℤ} (hX : IsUniformLocal X₁) (hi : Indep X₁ A)
    (hZImpl : IsDeterminedBy Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m) (hmqImpl : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : MixedSampleSpace → ZMod q) (E : MixedSampleSpace → ZMod (p ^ n)), IsUniformLocal X ∧ IsUniformLocal E ∧ Indep X (pairVariables E A) ∧ Indep E (pairVariables X₁ A) ∧
      dist (yo (mvPolynomialPolynomial_2 X₁ fun ω => p * Z ω) ⊞₂ hiN s.subringMembership s.lam • T.G j (mvPolynomialPolynomial_2 E Z))
        (yo X ⊞₂ hiN s.subringMembership s.lam • T.G j (mvPolynomialPolynomial_2 E Z)) ≤ 3 * δ + 1 ∧
      dist (yo X₁ ⊞₂ hiN s.subringMembership s.lam • T.G j E) (yo X ⊞₂ hiN s.subringMembership s.lam • T.G j E) ≤ δ := by
  obtain ⟨Y, hY, iY⟩ := isRatLeSqrt (ZMod q') (hX.1.evalEqZero hi.2.1)
  obtain ⟨E₀, distInProof_12, distLeMul_2⟩ := mulEqCard Y hY
  obtain ⟨E, hE, hBoundedDegreeIdentity_2, hMap_81⟩ := existsSubmoduleZMod (V := submoduleInProof_2 (p ^ n) (lieLeNorm Y)) iY (by traceDivisibilityY) distInProof_12
  have hat := hMap_81.trans distLeMul_2
  have hIndepEqElim_2 : Indep X₁ (pairVariables (pairVariables E Y) A) := (hBoundedDegreeIdentity_2.elimInProof hi).2
  obtain ⟨eqvInProof_51, iX⟩ := indepInProof_7 (V := fun ω => -(p * lieLeNorm Y ω)) hX hIndepEqElim_2 (by traceDivisibilityY)
  set X := mvPolynomialPolynomial_2 X₁ fun ω => -(p * lieLeNorm Y ω) with hAlgebraMapEqEval
  have hIndepIdentity_32 : Indep Y A := indepInProof_2 iY (submoduleInjective_2 _ _)
  have hIndepIdentity_25 : Indep E (pairVariables X₁ A) := indepInProof_3 hBoundedDegreeIdentity_2 (submoduleInjective _ _)
  obtain ⟨hIndep_17, -⟩ := indepInProof_7 hY hIndepIdentity_32 hZImpl
  obtain ⟨hSubmodule_9, -⟩ := indepInProof_7 hE (indepInProof_2 hIndepIdentity_25 (submoduleInjective_2 _ _)) hZImpl
  have wrap := (submoduleZModLePow hY (indepInProof_2 hIndepIdentity_32 hZImpl) hm).trans hmqImpl
  obtain ⟨cardGt, s4Impl⟩ := h.ncardCard 4
  obtain ⟨-, s3Impl⟩ := h.ncardCard 3
  have hWrap : IsDeterminedBy (mvPolynomialPolynomial_2 Y Z) (pairVariables (pairVariables E Y) A) := fun ω ω' e => by
    simp only [pairVariables, Prod.mk.injEq] at e
    simp only [mvPolynomialPolynomial_2, e.1.2, hZImpl ω ω' e.2]
  have hByIdentity_36 : FilterPrimesPrimesCondition s (mvPolynomialPolynomial_2 E Z) (lieLeNorm (mvPolynomialPolynomial_2 Y Z)) := by
    refine ⟨hSubmodule_9, (addBound_5 hat wrap fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)⟩
    simp only [submoduleInProof_2, not_not] at h₁ h₂ ⊢
    rw [h₂, mvPolynomialPolynomial_2, h₁, Int.cast_add]
  have hIndepIdentity_41 := hP X (mvPolynomialPolynomial_2 Y Z) (mvPolynomialPolynomial_2 E Z) (finTwoArrowEquivLinearIndependent eqvInProof_51 hIndep_17 (indepInProof_2 iX hWrap)) hByIdentity_36
  have hIndepIdentity_35 := hP X Y E (finTwoArrowEquivLinearIndependent eqvInProof_51 hY (indepInProof_2 iX (by traceDivisibilityY))) ⟨hE, hat.trans (by linarith)⟩
  have back : (mvPolynomialPolynomial_2 X fun ω => p * lieLeNorm Y ω) = X₁ := funext fun ω => by simp [hAlgebraMapEqEval, mvPolynomialPolynomial_2]
  rw [back] at hIndepIdentity_35
  refine ⟨X, E, eqvInProof_51, hE, indepInProof_2 iX (by traceDivisibilityY), hIndepIdentity_25, ?_, hIndepIdentity_35⟩
  have u₁ := (indepInProof_7 (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [hZImpl ω ω' e]).1
  have lamSubmodule := (indepInProof_7 (V := fun ω => p * lieLeNorm (mvPolynomialPolynomial_2 Y Z) ω) eqvInProof_51 iX fun ω ω' e => by
    simp only [lieLeNorm, hWrap ω ω' e]).1
  have up := isOpenMemTarget h.powBoundLamLe hq hS.eqv hS.up u₁ lamSubmodule ((measureRealMonoSubmoduleLe fun ω hNeInProof hw => hNeInProof (by
    simp only [mvPolynomialPolynomial_2, hAlgebraMapEqEval] at hw ⊢
    rw [hw]; push_cast; ring)).trans (wrap.trans (by linarith)))
  have := h.mulLeOne_3 h.lamBound_17.2
  have := distBound_18 (yo (mvPolynomialPolynomial_2 X₁ fun ω => p * Z ω)) (yo (mvPolynomialPolynomial_2 X fun ω => p * lieLeNorm (mvPolynomialPolynomial_2 Y Z) ω))
    (hiN s.subringMembership s.lam • T.G j (mvPolynomialPolynomial_2 E Z))
  linarith [dist_triangle (yo (mvPolynomialPolynomial_2 X₁ fun ω => p * Z ω) ⊞₂ hiN s.subringMembership s.lam • T.G j (mvPolynomialPolynomial_2 E Z))
    (yo (mvPolynomialPolynomial_2 X fun ω => p * lieLeNorm (mvPolynomialPolynomial_2 Y Z) ω) ⊞₂ hiN s.subringMembership s.lam • T.G j (mvPolynomialPolynomial_2 E Z))
    (yo X ⊞₂ hiN s.subringMembership s.lam • T.G j (mvPolynomialPolynomial_2 E Z))]

include hj
theorem distLeAdd_7 {m : ℝ} (hmqImpl : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : MixedSampleSpace → ZMod q} {V : MixedSampleSpace → ℤ} (hX : IsUniformLocal X₁) (hi : Indep X₁ V)
    (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) : dist (yo (mvPolynomialPolynomial_2 X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have div : ∀ ω, (p : ℤ) * (V ω / p) = V ω := fun ω =>
    Int.mul_ediv_cancel' ((dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1)
  have small : ∀ ω, |((V ω / p : ℤ) : ℝ)| ≤ m := fun ω => by
    refine le_trans ?_ (hV ω).2
    exact_mod_cast Int.abs_ediv_le_abs _ _
  have hValuationSubringEqRangeStep : IsDeterminedBy (fun ω => V ω / p) V := by traceDivisibilityY
  obtain ⟨X, E, -, subInProof_14, -, hBoundedDegreeIdentity_2, d₁, d₀⟩ := zModLeDist_2 h hq hS hP mulEqCard hX hi hValuationSubringEqRangeStep small hmqImpl
  have statement_eq_proof_type : T.G j (mvPolynomialPolynomial_2 E fun ω => V ω / p) = T.G j E := by
    refine T.zMod_24 j hj.le _ _ (indepInProof_7 subInProof_14 (indepInProof_2 hBoundedDegreeIdentity_2 (submoduleInjective_2 _ _)) hValuationSubringEqRangeStep).1 subInProof_14 fun ω => ?_
    have : (p : ℤ) ^ j ∣ V ω / p := by
      rw [← mul_dvd_mul_iff_left hp, div, ← pow_succ']
      exact (hV ω).1
    simpa [mvPolynomialPolynomial_2] using (Int.castRingHom (ZMod (p ^ n))).map_dvd this
  simp only [statement_eq_proof_type, div] at d₁
  have eqvRefl := T.eqvReflSubmoduleMatrix j hj.le
  have cancel := (distIdentity_3 hBoundedDegreeIdentity_2 ((eqvRefl.isCentered E subInProof_14).smul (hiN s.subringMembership s.lam)) (submoduleMatrix_33 eqvRefl.eqv subInProof_14 (submoduleInjectiveSubmodule _) _)
    ((hS.eqv.aevalEqU (indepInProof_7 hX hi (submoduleInjectiveSubmodule V)).1).mono (by traceDivisibilityY)) ((hS.eqv.aevalEqU hX).mono (submoduleInjective _ _))).1
  rw [← cancel, boxMidIdentityEq _ (yo (mvPolynomialPolynomial_2 X₁ V)), boxMidIdentityEq _ (yo X₁)]
  linarith [dist_triangle_right (yo (mvPolynomialPolynomial_2 X₁ V) ⊞₂ hiN s.subringMembership s.lam • T.G j E) (yo X₁ ⊞₂ hiN s.subringMembership s.lam • T.G j E)
    (yo X ⊞₂ hiN s.subringMembership s.lam • T.G j E)]

theorem distLeAdd_10 (hmqImpl : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : MixedSampleSpace → ZMod q} {E' : MixedSampleSpace → ZMod (p ^ n)}
    (hu : IsUniformLocal (pairVariables X₁ E')) : dist (yo (mvPolynomialPolynomial_2 X₁ fun ω => -(p * lieLeNorm E' ω)) ⊞₂ hiN s.subringMembership s.lam • T.G j E')
      (yo X₁ ⊞₂ hiN s.subringMembership s.lam • T.G j E') ≤ 4 * δ + 1 := by
  obtain ⟨hX, eInProof, hi⟩ := indepIff.1 hu
  have hValuationSubringEqRangeStep : IsDeterminedBy (fun ω => -lieLeNorm E' ω) E' := by traceDivisibilityY
  obtain ⟨X, E, eqvInProof_51, subInProof_14, iX, hBoundedDegreeIdentity_2, d₁, d₀⟩ := zModLeDist_2 h hq hS hP mulEqCard hX hi hValuationSubringEqRangeStep
    (m := (p : ℝ) ^ n) (fun ω => by simpa using qBound E' ω) hmqImpl
  simp only [mul_neg] at d₁
  set R := hiN s.subringMembership s.lam
  have eqvRefl := T.eqvReflSubmoduleMatrix j hj.le
  have hIndepIdentity_13 : Indep E E' := indepInProof_2 hBoundedDegreeIdentity_2 (submoduleInjective_2 _ _)
  obtain ⟨uD, frameFrame⟩ := indepInProof_7 subInProof_14 hIndepIdentity_13 hValuationSubringEqRangeStep
  have realInProof_41 : ∀ {L}, IsUniformLocal L → IsPolarToInvariants (R • T.G j L) := fun hL => (eqvRefl.isCentered _ hL).smul R
  have subgroupInProof_16 : ∀ {L}, IsUniformLocal L → IsFixedByStabilizer L (R • T.G j L) := fun hL => submoduleMatrix_33 eqvRefl.eqv hL (submoduleInjectiveSubmodule _) R
  have flat : R • T.G j (mvPolynomialPolynomial_2 E fun ω => -lieLeNorm E' ω) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ R • T.G j E' := by
    have := T.hLe_15 j hj.le _ _ (finTwoArrowEquivLinearIndependent uD eInProof frameFrame)
    rw [show (fun ω => mvPolynomialPolynomial_2 E (fun ω => -lieLeNorm E' ω) ω + E' ω) = E from funext fun ω => by simp [mvPolynomialPolynomial_2, zModIdentity_13]] at this
    rw [← boxIdentity, ← boxIdentity, this]
  have move : ∀ {X₂ : MixedSampleSpace → ZMod q}, IsUniformLocal X₂ → Indep E (pairVariables X₂ E') →
      (yo X₂ ⊞₂ R • T.G j (mvPolynomialPolynomial_2 E fun ω => -lieLeNorm E' ω)) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') ∧
      (yo X₂ ⊞₂ R • T.G j E) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') := fun {X₂} lamSubmodule i₂ => by
    have xEqZero := (hS.eqv.aevalEqU lamSubmodule).mono (submoduleInjective X₂ E')
    have fb := (subgroupInProof_16 eInProof).mono (submoduleInjective_2 X₂ E')
    have i₃ := (indepInProof_7 subInProof_14 i₂ (zInProof_2 hValuationSubringEqRangeStep (submoduleInjective_2 _ _))).2
    constructor
    · rw [boxMidIdentityEq (yo X₂), ← (distIdentity_3 i₃ (realInProof_41 uD) (subgroupInProof_16 uD) xEqZero fb).2, indepIndepGtEq i₃ (realInProof_41 uD) (subgroupInProof_16 uD) xEqZero fb, flat,
        indepIndepGtEq i₂ (realInProof_41 subInProof_14) (subgroupInProof_16 subInProof_14) xEqZero fb]
    · rw [boxMidIdentityEq (yo X₂), ← (distIdentity_3 i₂ (realInProof_41 subInProof_14) (subgroupInProof_16 subInProof_14) xEqZero fb).2]
  have u₁ := (indepInProof_7 (V := fun ω => -(p * lieLeNorm E' ω)) hX hi (by traceDivisibilityY)).1
  have i₁ : Indep E (pairVariables (mvPolynomialPolynomial_2 X₁ fun ω => -(p * lieLeNorm E' ω)) E') := indepInProof_2 hBoundedDegreeIdentity_2 (by traceDivisibilityY)
  have hIndepEqElim : Indep E (pairVariables X E') := (iX.elimInProof hIndepIdentity_13).2
  have e₁ := (distBound_18 _ _ (R • T.G j E')).trans d₁
  have e₀ := (distBound_18 _ _ (R • T.G j E')).trans d₀
  rw [(move u₁ i₁).1, (move eqvInProof_51 hIndepEqElim).1] at e₁
  rw [(move hX hBoundedDegreeIdentity_2).2, (move eqvInProof_51 hIndepEqElim).2] at e₀
  have fb := (subgroupInProof_16 eInProof).mono (submoduleInjective_2 X₁ E')
  rw [← (distIdentity_3 hBoundedDegreeIdentity_2 (realInProof_41 subInProof_14) (subgroupInProof_16 subInProof_14) (submoduleMatrixGt ((hS.eqv.aevalEqU u₁).mono (by traceDivisibilityY)) fb)
    (submoduleMatrixGt ((hS.eqv.aevalEqU hX).mono (submoduleInjective _ _)) fb)).1]
  exact (dist_triangle_right _ _ _).trans ((add_le_add e₁ e₀).trans_eq (by ring))

end ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
