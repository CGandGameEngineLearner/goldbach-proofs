import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory RadialMetricAction

namespace PrimeNeZeroCondition_32

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {Q : ℕ} [NeZero Q] {Δ Γ Θ : Type}

omit [NeZero p] in
theorem smulSubmoduleMatrixEq {D : MixedSampleSpace → Γ} {T : MixedSampleSpace → Θ} {V : MixedSampleSpace → Δ} (h : Indep D T) (hV : IsDeterminedBy V T) {a : W.M.F}
    (ha : ResidueGeometry.IsFixedByStabilizer T a) (l : ℝ≥0) : l • entropyFiltration W D ⊞₂ (a ⊞₂ l • entropyFiltration W V) = a ⊞₂ l • entropyFiltration W (pairVariables D V) := by
  have boundRange := (matrixCondition (W := W) h.1).smul l
  have mvPolynomialLam : ResidueGeometry.IsFixedByStabilizer D (l • entropyFiltration W D) := submoduleMatrix_7 (submoduleMatrix_3 h.1) l
  have fVImpl : ResidueGeometry.IsFixedByStabilizer T (l • entropyFiltration W V) := (submoduleMatrix_7 (submoduleMatrix_3 (h.2.1.rootSharpMordellConjecture hV)) l).mono hV
  rw [(entropyFiltration_pair_and_orthogonal_of_indep (indepInProof_2 h hV)).1, boxIdentity, boxMidIdentityEq a, (distIdentity_3 h boundRange mvPolynomialLam fVImpl ha).2]
  exact boxMidIdentityEq _ _

omit [NeZero Q] in
theorem indepIndepEq {j : ℕ} {Z : MixedSampleSpace → Δ} {x : Δ → ZMod Q} {a : W.M.F} {l : ℝ≥0} {Y : PrimePowerFiltrationRule W j}
    (hY : EqvIndepCondition Z x a l Y) (ha : ResidueGeometry.IsFixedByStabilizer Z a) {D E : MixedSampleSpace → ZMod (p ^ j)} (hu : IsUniformLocal (pairVariables D E))
    (hi : Indep (pairVariables D E) Z) :
    l • entropyFiltration W D ⊞₂ Y E = projFixedByStabilizer (pairVariables D E) (a ⊞₂ l • entropyFiltration W (pairVariables D (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E)))) := by
  obtain ⟨-, subInProof_14, hIndepIdentity_44⟩ := indepIff.1 hu
  have frameFrame : Indep D (pairVariables Z E) := indepInProof_2 (indepGt_2 hIndepIdentity_44 hi) (zInProof (submoduleInjective_2 _ _) (submoduleInjective _ _))
  have fVImpl : IsDeterminedBy (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E)) (pairVariables Z E) := by traceDivisibilityY
  have primeInProof : ResidueGeometry.IsFixedByStabilizer (pairVariables Z E) (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E))) :=
    submoduleMatrixGt (ha.mono (submoduleInjective _ _)) (submoduleMatrix_7 (submoduleMatrix_3 ((frameFrame.2.1).rootSharpMordellConjecture fVImpl)) l |>.mono fVImpl)
  rw [hY.2 E subInProof_14 (indepInProof_3 hi (submoduleInjective_2 _ _)), eqvIndep, projMonoEq (by traceDivisibilityY) (zModValInjective E),
    ← distBoundUIdentityEq frameFrame (submoduleInjective_2 _ _) ((matrixCondition (W := W) frameFrame.1).smul l) (submoduleMatrix_7 (submoduleMatrix_3 frameFrame.1) l) primeInProof,
    smulSubmoduleMatrixEq frameFrame fVImpl (ha.mono (submoduleInjective _ _))]

theorem powLeBinEntropy {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : NumberFieldLogHeightCondition p n l θ R t J) (hj : j ≤ n) (hQ : Real.log Q ≤ J) :
    J⁻¹ ^ 3 ≤ 1 / 2 ∧
      4 * l * √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤ 1 := by
  obtain ⟨hn, ht, htJ⟩ := hN.existsNeZeroInjective
  have hJImpl : 16 ≤ J := by nlinarith
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 ≤ Real.log p := Real.log_nonneg hp
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by exact_mod_cast NeZero.ne Q), Real.log_pow]
    have : (j : ℝ) * Real.log p ≤ n * Real.log p := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) lp
    linarith
  have mvPowerSeriesConstantCoeff_5 : 0 < J⁻¹ ^ 3 := by positivity
  have hOneBound_28 : 2 * J⁻¹ ^ 3 ≤ 2⁻¹ := by
    have : J⁻¹ ≤ 16⁻¹ := inv_anti₀ (by norm_num) hJImpl
    have : J⁻¹ ^ 3 ≤ 16⁻¹ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    norm_num at this ⊢
    linarith
  have mono : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨mvPowerSeriesConstantCoeff_5.le, by linarith⟩ ⟨by linarith, hOneBound_28⟩ (by linarith)
  have inner : J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J⁻¹ ^ 3 * J := by
    nlinarith
  have root := Real.sqrt_le_sqrt (add_le_add mono inner)
  have := hN.binEntropyBound
  have analyticAtInProof : (0 : ℝ) ≤ l := l.2
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left root analyticAtInProof]⟩

end PrimeNeZeroCondition_32

open PrimeNeZeroCondition_32 in
theorem zModLoc_3 : PrimeNeZeroCondition_32 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN hj hs hY hP
  obtain ⟨E, subInProof_14, hBoundedDegreeIdentity_2⟩ := isRatLeSqrt (ZMod (p ^ j)) hs.loc
  obtain ⟨D, uD, frameFrame⟩ := isRatLeSqrt (ZMod (p ^ j)) (subInProof_14.1.evalEqZero hs.loc)
  have hIndepIdentity_44 : Indep D E := indepInProof_2 frameFrame (submoduleInjective _ _)
  have hOneMulVecIdentity : Indep (pairVariables D E) Z := (indepInProof_12 frameFrame hBoundedDegreeIdentity_2).symm
  set E' : MixedSampleSpace → ZMod (p ^ j) := fun ω => E ω + D ω with hEImpl
  have hAdjoinIdentity : IsDeterminedBy E' (pairVariables D E) := by rw [hEImpl]; traceDivisibilityY
  obtain ⟨eInProof, hShift_6⟩ := shift subInProof_14 hIndepIdentity_44.symm (submoduleInjectiveSubmodule D)
  have part : IsDeterminedBy (pairVariables D E) (pairVariables D E') := fun ω ω' e => by
    simp only [pairVariables, Prod.mk.injEq, hEImpl] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  have hIndepIdentity_68 : Indep (pairVariables D E') Z := indepInProof_3 hOneMulVecIdentity (zInProof (submoduleInjective _ _) hAdjoinIdentity)
  refine sumInProof_3 hY.1 (eqvSmul eqvSubmodule l) (finTwoArrowEquivLinearIndependent subInProof_14 uD hIndepIdentity_44.symm) ?_
  rw [boxMidIdentityEq (Y _), boxMidIdentityEq (Y E), indepIndepEq hY hs.fix (finTwoArrowEquivLinearIndependent uD eInProof hShift_6.symm) hIndepIdentity_68,
    indepIndepEq hY hs.fix (finTwoArrowEquivLinearIndependent uD subInProof_14 hIndepIdentity_44) hOneMulVecIdentity, projMonoEq (zInProof (submoduleInjective _ _) hAdjoinIdentity) part]
  set S : ZMod (p ^ j) × ZMod (p ^ j) → ℤ := fun c => (c.1.val : ℤ) + c.2.val - ((c.2 + c.1).val : ℤ) with hS
  have size : ∀ ω, |(S (pairVariables D E ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (pairVariables D E ω) := fun ω => by
    refine ⟨?_, ?_⟩
    · have h₁ := (ZMod.val_lt (D ω)); have h₂ := ZMod.val_lt (E ω); have h₃ := ZMod.val_lt (E ω + D ω)
      have b₁ : ((D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₁.le
      have b₂ : ((E ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₂.le
      have b₃ : ((E ω + D ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast h₃.le
      simp only [hS, pairVariables]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hs.size.1, (Nat.cast_nonneg (D ω).val : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (E ω).val : (0 : ℝ) ≤ _), (Nat.cast_nonneg (E ω + D ω).val : (0 : ℝ) ≤ _)]
    · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [hS, pairVariables]
      push_cast
      simp
      abel
  obtain ⟨g, ⟨dualNumberModel, mvPolynomialInl⟩, ga⟩ := hP (pairVariables D E) S hOneMulVecIdentity size
  have explicitBounds_11 : moveVar g D = D := vIdentity dualNumberModel (submoduleInjective _ _)
  have hLocEqVIdentity : moveVar g E' = E' := vIdentity dualNumberModel hAdjoinIdentity
  set V := pairVariables D (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E')) with hV
  have fVImpl : IsDeterminedBy V (pairVariables Z (pairVariables D E)) := by rw [hV, hEImpl]; traceDivisibilityY
  have locFinrankCondition : Loc V := (hs.loc.evalEqZero hOneMulVecIdentity.1).rootSharpMordellConjecture fVImpl
  rw [← submoduleMatrix_11 (pairVariables D E) _ g dualNumberModel, locIdentity_3, dualNumberModel]
  refine (distBound_12 _ _ _).trans ?_
  have gVImpl : moveVar g V = pairVariables D (mvPolynomialPolynomial_2 (moveVar g (x ∘ Z)) (lieLeNorm E')) := by
    show pairVariables (moveVar g D) (mvPolynomialPolynomial_2 (moveVar g (x ∘ Z)) (lieLeNorm (moveVar g E'))) = _
    rw [explicitBounds_11, hLocEqVIdentity]
  rw [isometrySmulLipschitzWithEq, smul_comm, locIdentity g locFinrankCondition, gVImpl]
  refine (distBound _ _ _ _).trans ?_
  have iX : Indep (x ∘ Z) (pairVariables D E) := indepInProof_3 hOneMulVecIdentity.symm fun ω ω' e => by simp only [Function.comp, e]
  obtain ⟨u₁, i₁⟩ := indepInProof_7 (V := lieLeNorm E') hs.valuationIdentity_2 iX (by rw [hEImpl]; traceDivisibilityY)
  obtain ⟨lamSubmodule, i₂⟩ := indepInProof_7 (V := lieLeNorm E) hs.valuationIdentity_2 iX (by traceDivisibilityY)
  obtain ⟨u₃, i₃⟩ := indepInProof_7 (V := lieLeNorm D) lamSubmodule i₂ (by traceDivisibilityY)
  have hRangeEqZMod : IsUniformLocal V := finTwoArrowEquivLinearIndependent uD u₁ (indepInProof_2 i₁ (submoduleInjective _ _)).symm
  have hHVIdentity := hRangeEqZMod.locInProof g
  rw [gVImpl] at hHVIdentity
  have hValuationEqValuationIff := finTwoArrowEquivLinearIndependent uD u₃ (indepInProof_2 i₃ (submoduleInjective _ _)).symm
  have statement_eq_proof_type : entropyFiltration W (pairVariables D (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E))) = entropyFiltration W (pairVariables D (mvPolynomialPolynomial_2 (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E)) (lieLeNorm D))) := by
    refine leAntisymmSetoidBoundEq (fun ω ω' e => ?_) fun ω ω' e => ?_ <;> simp only [pairVariables, mvPolynomialPolynomial_2, lieLeNorm, Prod.mk.injEq] at e ⊢ <;>
      obtain ⟨e₁, e₂⟩ := e
    · rw [e₁] at e₂
      exact ⟨e₁, add_right_cancel e₂⟩
    · exact ⟨e₁, by rw [e₂, e₁]⟩
  have hpr : eventProbability (fun ω => pairVariables D (mvPolynomialPolynomial_2 (moveVar g (x ∘ Z)) (lieLeNorm E')) ω ≠ pairVariables D (mvPolynomialPolynomial_2 (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E)) (lieLeNorm D)) ω) ≤
      J⁻¹ ^ 3 := by
    refine (measureRealMonoSubmoduleLe fun ω hNeInProof => ?_).trans mvPolynomialInl
    intro heq
    apply hNeInProof
    simp only [pairVariables, mvPolynomialPolynomial_2, Prod.mk.injEq, true_and]
    rw [heq]
    simp only [mvPolynomialPolynomial_2, hS, lieLeNorm, hEImpl, pairVariables, Function.comp]
    push_cast
    ring
  obtain ⟨mulMemOfReal, dimInProof⟩ := powLeBinEntropy hN hj hs.size.2.2
  have isOpenMemTarget := distLeBinEntropy_2 (eqvSmul (eqvSubmodule (W := W)) l) (valuationIffComap.1 ((submoduleInProof_68 (W := W)).smul l)) hHVIdentity hValuationEqValuationIff hpr mulMemOfReal
  rw [statement_eq_proof_type]
  linarith

end Arithmetic.E.DenseGeometryEstimates
