module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.PowBoundAddBoundLamSqLeData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
open RadialMetricAction

section Defs
variable {K : Type} [Field K] {W : GaussianGeometry K} {q P : ℕ} [NeZero q] [NeZero P] (l ρ : ℝ≥0)
  (yo : (MixedSampleSpace → ZMod q) → W.M.F)

def mvPolynomialEqDet (X : MixedSampleSpace → ZMod q) (E : MixedSampleSpace → ZMod P) : W.M.F := ρ • yo (mvPolynomialPolynomial_2 X fun ω => -lieLeNorm E ω) ⊞₂ l • entropyFiltration W X
open Classical in
def submoduleZMod_17 (E : MixedSampleSpace → ZMod P) : W.M.F :=
  if h : ∃ X : MixedSampleSpace → ZMod q, IsUniformLocal (pairVariables X E) then projFixedByStabilizer E (mvPolynomialEqDet l ρ yo h.choose E) else 0

variable {yo} (hy : Eqv yo) {X : MixedSampleSpace → ZMod q} {E : MixedSampleSpace → ZMod P}
theorem posGt_3 (hu : IsUniformLocal (pairVariables X E)) : IsUniformLocal (mvPolynomialPolynomial_2 X fun ω => -lieLeNorm E ω) :=
  let ⟨hX, _, hi⟩ := indepIff.1 hu
  (indepInProof_7 hX hi (by traceDivisibilityY)).1
include hy
theorem locIdentity_28 (hu : IsUniformLocal (pairVariables X E)) (g : mixedRenamingGroup) : g • mvPolynomialEqDet l ρ yo X E = mvPolynomialEqDet l ρ yo (moveVar g X) (moveVar g E) := by
  rw [mvPolynomialEqDet, isometrySmulLipschitzWithEq, smul_comm, hy g _ (posGt_3 hu), smul_comm, locIdentity g (indepIff.1 hu).1.1]
  rfl
theorem submoduleMatrix_75 (hu : IsUniformLocal (pairVariables X E)) : IsFixedByStabilizer (pairVariables X E) (mvPolynomialEqDet l ρ yo X E) :=
  submoduleMatrixGt (submoduleMatrix_33 hy (posGt_3 hu) (by traceDivisibilityY) ρ) (submoduleMatrix_33 eqvSubmodule (indepIff.1 hu).1 (submoduleInjective _ _) l)
theorem submoduleZModIdentity_10 (hu : IsUniformLocal (pairVariables X E)) : submoduleZMod_17 l ρ yo E = projFixedByStabilizer E (mvPolynomialEqDet l ρ yo X E) := by
  have ex : ∃ X : MixedSampleSpace → ZMod q, IsUniformLocal (pairVariables X E) := ⟨X, hu⟩
  obtain ⟨g, hg⟩ := conj' ex.choose_spec.1 hu.1 (bothInProof ex.choose_spec hu)
  have mvPolynomialInl : moveVar g ex.choose = X := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have inlInProof_2 : moveVar g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  rw [submoduleZMod_17, dite_eq_left ex, ← submoduleMatrix_11 E _ g inlInProof_2, locIdentity_3, locIdentity_28 l ρ hy ex.choose_spec, mvPolynomialInl, inlInProof_2]
theorem eqvSubmoduleZMod : Eqv (submoduleZMod_17 l ρ yo : (MixedSampleSpace → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := isRatLeSqrt (ZMod q) hE.1
  have hu := finTwoArrowEquivLinearIndependent hX hE hi
  rw [submoduleZModIdentity_10 l ρ hy hu, locIdentity_3, locIdentity_28 l ρ hy hu, submoduleZModIdentity_10 l ρ hy (X := moveVar g X) (E := moveVar g E) (hu.locInProof g)]
theorem submoduleZModIdentity_29 [W.IsDense] {Γ : Type} {Z : MixedSampleSpace → Γ} (hu : IsUniformLocal (pairVariables X E)) (hi : Indep Z (pairVariables X E)) {a : W.M.F}
    (hN : IsPolarToInvariants a) (ha : IsFixedByStabilizer Z a) : a ⊞₂ submoduleZMod_17 l ρ yo E = projFixedByStabilizer (pairVariables Z E) (a ⊞₂ mvPolynomialEqDet l ρ yo X E) := by
  rw [distBoundUIdentityEq hi (submoduleInjective_2 _ _) hN ha (submoduleMatrix_75 l ρ hy hu), submoduleZModIdentity_10 l ρ hy hu]
end Defs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstantsImpl W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (MixedSampleSpace → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : SubmoduleZModIndepLamData T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)
include hj hP hm

omit [W.IsDense] in
theorem distBound_253 {Δ : Type} {X : MixedSampleSpace → ZMod q} {A : MixedSampleSpace → Δ} {V : MixedSampleSpace → ℤ} {E : MixedSampleSpace → ZMod (p ^ n)} (hX : IsUniformLocal X)
    (hi : Indep X A) (hV : IsDeterminedBy V A) (hE : IsDeterminedBy E A) (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (mvPolynomialPolynomial_2 X fun ω => V ω - lieLeNorm E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (indepInProof_2 hi fun ω ω' e => by simp only [lieLeNorm, hV ω ω' e, hE ω ω' e]) fun ω => ⟨?_, ?_⟩
  · refine (pow_dvd_pow _ hj).trans ?_
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res, zModIdentity_13, sub_self]
  · have h₁ := neZeroSubmoduleLe E ω
    have h₂ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBound_3 E ω
    have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
    have h₄ : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith [(size ω).1, (size ω).2]

include hy
theorem submoduleZModSubmodule_3 : DistSubmoduleCondition (ρ * δ) (submoduleZMod_17 l ρ yo : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F) fun E => l • entropyFiltration W E := fun E E₀ hu => by
  obtain ⟨subInProof_14, eqvInProof_53, hBoundedDegreeIdentity_2⟩ := indepIff.1 hu
  obtain ⟨X, eqvInProof_51, iX⟩ := isRatLeSqrt (ZMod q) hu.1
  obtain ⟨hIndep_11, hIndepEqElim⟩ := indepInProof_7 (V := lieLeNorm E₀) eqvInProof_51 iX (by traceDivisibilityY)
  obtain ⟨eInProof, hElim_2⟩ := shift subInProof_14 hBoundedDegreeIdentity_2 (submoduleInjectiveSubmodule E₀)
  obtain ⟨hValuationEqValuationIff, subtypeRange⟩ := indepInProof_7 (V := fun ω => -lieLeNorm E ω) eqvInProof_51 iX (by traceDivisibilityY)
  set E' := fun ω => E ω + E₀ ω with hEImpl
  have i₀ : Indep E₀ (pairVariables X E) := indepInProof_12 iX hBoundedDegreeIdentity_2
  have hIndepIdentity_153 : Indep (mvPolynomialPolynomial_2 X (lieLeNorm E₀)) (pairVariables E' E₀) := indepInProof_2 hIndepEqElim (by rw [hEImpl]; traceDivisibilityY)
  have i₁ : Indep E₀ (pairVariables (mvPolynomialPolynomial_2 X (lieLeNorm E₀)) E') := indepInProof_12 hIndepIdentity_153 hElim_2
  have p₀ := finTwoArrowEquivLinearIndependent eqvInProof_51 subInProof_14 (indepInProof_2 iX (submoduleInjective _ _))
  have p₁ := finTwoArrowEquivLinearIndependent hIndep_11 eInProof (indepInProof_2 hIndepIdentity_153 (submoduleInjective _ _))
  have hLamEqLamSubmodule := (matrixCondition (W := W) eqvInProof_53.1).smul l
  have submoduleZMod_2 : IsFixedByStabilizer E₀ (l • entropyFiltration W E₀) := submoduleMatrix_7 (submoduleMatrix_3 eqvInProof_53.1) l
  have part : IsDeterminedBy (pairVariables E₀ E') (pairVariables E₀ E) ∧ IsDeterminedBy (pairVariables E₀ E) (pairVariables E₀ E') := by
    refine ⟨by rw [hEImpl]; traceDivisibilityY, fun ω ω' e => ?_⟩
    simp only [pairVariables, Prod.mk.injEq, hEImpl] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [boxMidIdentityEq _ (l • entropyFiltration W E₀), boxMidIdentityEq _ (l • entropyFiltration W E₀), submoduleZModIdentity_29 l ρ hy p₁ i₁ hLamEqLamSubmodule submoduleZMod_2, submoduleZModIdentity_29 l ρ hy p₀ i₀ hLamEqLamSubmodule submoduleZMod_2,
    projMonoEq part.1 part.2]
  refine (distBound_12 _ _ _).trans ?_
  have merge : ∀ {Y : MixedSampleSpace → ZMod q} {L : MixedSampleSpace → ZMod (p ^ n)}, IsUniformLocal (pairVariables Y L) → Indep E₀ (pairVariables Y L) →
      l • entropyFiltration W E₀ ⊞₂ mvPolynomialEqDet l ρ yo Y L = ρ • yo (mvPolynomialPolynomial_2 Y fun ω => -lieLeNorm L ω) ⊞₂ l • entropyFiltration W (pairVariables E₀ Y) := fun {Y L} hY hi => by
    rw [mvPolynomialEqDet, indepIndepGtEq hi hLamEqLamSubmodule submoduleZMod_2 (submoduleMatrix_33 hy (posGt_3 hY) (by traceDivisibilityY) ρ)
      (submoduleMatrix_33 eqvSubmodule (indepIff.1 hY).1 (submoduleInjective _ _) l), (entropyFiltration_pair_and_orthogonal_of_indep (indepInProof_2 hi (submoduleInjective _ _))).1,
      boxIdentity]
  have statement_eq_proof_type : entropyFiltration W (pairVariables E₀ (mvPolynomialPolynomial_2 X (lieLeNorm E₀))) = entropyFiltration W (pairVariables E₀ X) := by
    refine leAntisymmSetoidBoundEq (by traceDivisibilityY) fun ω ω' e => ?_
    simp only [pairVariables, Prod.mk.injEq, mvPolynomialPolynomial_2, lieLeNorm] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [merge p₁ i₁, merge p₀ i₀, statement_eq_proof_type]
  refine (distBound_18 _ _ _).trans ?_
  rw [RadialMetricAction.distIdentity]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  have carry := distBound_253 hj hP hm (V := fun ω => lieLeNorm E ω + lieLeNorm E₀ ω) (E := E') hValuationEqValuationIff subtypeRange (by traceDivisibilityY) (by rw [hEImpl]; traceDivisibilityY)
    (fun ω => by simp [zModIdentity_13, hEImpl]) fun ω => by
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
      have h₁ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBound_3 E ω
      have h₂ : (lieLeNorm E₀ ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBound_3 E₀ ω
      rw [Int.cast_add]
      constructor <;> linarith [neZeroSubmoduleLe E ω, neZeroSubmoduleLe E₀ ω]
  convert carry using 3
  funext ω
  simp only [mvPolynomialPolynomial_2]
  push_cast
  ring

theorem distLeMul_27 {E E' : MixedSampleSpace → ZMod (p ^ n)} (hu : IsUniformLocal (pairVariables E E')) :
    dist (ρ • hiN η lam • T.G j E' ⊞₂ submoduleZMod_17 l ρ yo (isHomogeneousMemAlgebraMap E E' p)) (ρ • hiN η lam • T.G j E' ⊞₂ submoduleZMod_17 l ρ yo E) ≤
      2 * (ρ * δ) := by
  obtain ⟨subInProof_14, eInProof, hBoundedDegreeIdentity_2⟩ := indepIff.1 hu
  obtain ⟨X, eqvInProof_51, iX⟩ := isRatLeSqrt (ZMod q) hu.1
  have fL : IsDeterminedBy (isHomogeneousMemAlgebraMap E E' p) (pairVariables E E') := by unfold isHomogeneousMemAlgebraMap; traceDivisibilityY
  obtain ⟨affineInProof, iL⟩ : IsUniformLocal (isHomogeneousMemAlgebraMap E E' p) ∧ Indep (isHomogeneousMemAlgebraMap E E' p) E' := shift subInProof_14 hBoundedDegreeIdentity_2 (by traceDivisibilityY)
  have i₀ : Indep E' (pairVariables X E) := indepInProof_12 iX hBoundedDegreeIdentity_2
  have i₁ : Indep E' (pairVariables X (isHomogeneousMemAlgebraMap E E' p)) := indepInProof_12 (indepInProof_2 iX (zInProof fL (submoduleInjective_2 _ _))) iL
  have p₀ := finTwoArrowEquivLinearIndependent eqvInProof_51 subInProof_14 (indepInProof_2 iX (submoduleInjective _ _))
  have p₁ := finTwoArrowEquivLinearIndependent eqvInProof_51 affineInProof (indepInProof_2 iX fL)
  have eqvRefl := T.eqvReflSubmoduleMatrix j hj.le
  have realInProof_41 := ((eqvRefl.isCentered _ eInProof).smul (hiN η lam)).smul ρ
  have subgroupInProof_16 : IsFixedByStabilizer E' (ρ • hiN η lam • T.G j E') := submoduleMatrix_7 (submoduleMatrix_33 eqvRefl.eqv eInProof (submoduleInjectiveSubmodule _) _) ρ
  have part : IsDeterminedBy (pairVariables E' E) (pairVariables E' (isHomogeneousMemAlgebraMap E E' p)) := fun ω ω' e => by
    simp only [pairVariables, Prod.mk.injEq, isHomogeneousMemAlgebraMap] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [submoduleZModIdentity_29 l ρ hy p₁ i₁ realInProof_41 subgroupInProof_16, submoduleZModIdentity_29 l ρ hy p₀ i₀ realInProof_41 subgroupInProof_16,
    projMonoEq (Z := pairVariables E' (isHomogeneousMemAlgebraMap E E' p)) (Z' := pairVariables E' E) (by unfold isHomogeneousMemAlgebraMap; traceDivisibilityY) part]
  refine (distBound_12 _ _ _).trans ?_
  have merge : ∀ {L : MixedSampleSpace → ZMod (p ^ n)}, IsUniformLocal (pairVariables X L) → Indep E' (pairVariables X L) →
      ρ • hiN η lam • T.G j E' ⊞₂ mvPolynomialEqDet l ρ yo X L =
        ρ • (yo (mvPolynomialPolynomial_2 X fun ω => -lieLeNorm L ω) ⊞₂ hiN η lam • T.G j E') ⊞₂ l • entropyFiltration W X := fun {L} hL hi => by
    rw [mvPolynomialEqDet, (distIdentity_3 hi realInProof_41 subgroupInProof_16 (submoduleMatrix_33 hy (posGt_3 hL) (by traceDivisibilityY) ρ)
      (submoduleMatrix_33 eqvSubmodule eqvInProof_51 (submoduleInjective _ _) l)).2, boxIdentity, boxMidIdentityEq (ρ • hiN η lam • T.G j E')]
  rw [merge p₁ i₁, merge p₀ i₀]
  refine (distBound_18 _ _ _).trans ?_
  rw [RadialMetricAction.distIdentity, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  obtain ⟨hValuationEqValuationIff, subtypeRange⟩ := indepInProof_7 (V := fun ω => -lieLeNorm E ω) eqvInProof_51 iX (by traceDivisibilityY)
  obtain ⟨lamSubmodule, i₂⟩ := indepInProof_7 (V := fun ω => -(p * lieLeNorm E' ω)) hValuationEqValuationIff subtypeRange (by traceDivisibilityY)
  have two := hP.two _ E' (finTwoArrowEquivLinearIndependent hValuationEqValuationIff eInProof (indepInProof_2 subtypeRange (submoduleInjective_2 _ _)))
  have carry := distBound_253 hj hP hm (V := fun ω => lieLeNorm E ω + p * lieLeNorm E' ω) (E := isHomogeneousMemAlgebraMap E E' p) lamSubmodule i₂ (by traceDivisibilityY) fL
    (fun ω => by simp [zModIdentity_13, isHomogeneousMemAlgebraMap]) fun ω => by
      have h₀ : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ h₀ n.le_succ
      have h₁ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBound_3 E ω
      have h₂ : (p : ℝ) * (lieLeNorm E' ω : ℝ) ≤ (p : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast qBound_3 E' ω) (by positivity)
      have h₄ : 0 ≤ (p : ℝ) * (lieLeNorm E' ω : ℝ) := mul_nonneg (by positivity) (neZeroSubmoduleLe E' ω)
      push_cast
      constructor <;> linarith [neZeroSubmoduleLe E ω]
  rw [show (mvPolynomialPolynomial_2 (mvPolynomialPolynomial_2 (mvPolynomialPolynomial_2 X fun ω => -lieLeNorm E ω) fun ω => -(p * lieLeNorm E' ω)) fun ω => lieLeNorm E ω + p * lieLeNorm E' ω - lieLeNorm (isHomogeneousMemAlgebraMap E E' p) ω) =
    mvPolynomialPolynomial_2 X fun ω => -lieLeNorm (isHomogeneousMemAlgebraMap E E' p) ω from funext fun ω => by simp only [mvPolynomialPolynomial_2]; push_cast; ring] at carry
  exact (dist_triangle _ _ _).trans ((add_le_add ((distBound_18 _ _ _).trans carry) two).trans_eq (two_mul δ).symm)

end ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
