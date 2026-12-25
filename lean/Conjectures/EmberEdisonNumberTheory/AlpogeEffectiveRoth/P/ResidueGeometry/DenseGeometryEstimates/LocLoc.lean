import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense]

private theorem sqrtBound_7 {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : NumberFieldLogHeightCondition p n l θ R t J) (hj : j ≤ n)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) : radius (entropyFiltration W E) ≤ t := by
  refine (logBound_37 submoduleInProof_64 submoduleInProof_68 hE).trans ?_
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have ht : (0 : ℝ) ≤ t := by linarith [hN.existsNeZeroInjective.2.1]
  rw [ZMod.card, Nat.cast_pow, Real.log_pow, ← Real.sqrt_sq ht]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp).trans hN.existsNeZeroInjective.1)

private theorem distLeOne_4 {n j Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : NumberFieldLogHeightCondition p n l θ R t J)
    (hj : j ≤ n) (hQ : Real.log Q ≤ J) {U U' : MixedSampleSpace → ZMod (p ^ j) × ZMod Q} (hU : IsUniformLocal U) (hU' : IsUniformLocal U')
    (hpr : eventProbability (fun ω => U ω ≠ U' ω) ≤ J⁻¹ ^ 3) : l * dist (entropyFiltration W U) (entropyFiltration W U') ≤ 1 := by
  obtain ⟨hNormLeX, h4, htJ⟩ := hN.existsNeZeroInjective
  have hJImpl : 16 ≤ J := by nlinarith
  have hJ0Impl : 0 < J := by linarith
  have inlInProof_57 : 0 ≤ J⁻¹ ^ 3 := by positivity
  have hτ : J⁻¹ ^ 3 ≤ 1 / 16 := by
    have : J⁻¹ ≤ 1 / 16 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hJImpl
    calc J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one (by positivity) (this.trans (by norm_num)) (by norm_num)
      _ ≤ 1 / 16 := this
  have isOpenMemTarget := distLeBinEntropy_2 (x := entropyFiltration W) eqvSubmodule (ENNRealIsDenseTheory.oneSmulGe submoduleInProof_68) hU hU' hpr (by linarith)
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (by exact_mod_cast pow_ne_zero j (NeZero.ne p)) (by
      exact_mod_cast NeZero.ne Q), Nat.cast_pow, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by exact_mod_cast hj) hp]
  have existsNeZeroInjective : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨inlInProof_57, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have root : √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left card inlInProof_57])
  have binEntropyBound := hN.binEntropyBound
  have hl : (0 : ℝ) ≤ l := l.coe_nonneg
  have hs := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  calc (l : ℝ) * dist (entropyFiltration W U) (entropyFiltration W U') ≤ l * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
        refine mul_le_mul_of_nonneg_left (isOpenMemTarget.trans ?_) hl
        simp only [NNReal.coe_one, mul_zero, zero_add, mul_one]
        linarith
    _ ≤ 1 := by nlinarith

private theorem zMod_8 {j : ℕ} {Δ Γ : Type} {q : PrimePowerFiltrationRule W j} (hq : IsCenteredEquivariant q) (l : ℝ≥0) {A B : MixedSampleSpace → ZMod (p ^ j)}
    {K : MixedSampleSpace → Δ} {V : MixedSampleSpace → Γ} (hAB : IsUniformLocal (pairVariables A B)) (hK : Indep (pairVariables A B) K) (hV : IsDeterminedBy V K) {a : W.M.F}
    (ha : IsFixedByStabilizer K a) : (q B ⊞₂ l • entropyFiltration W (fun ω => A ω + B ω)) ⊞₂ (a ⊞₂ l • entropyFiltration W V) =
      (q B ⊞₂ a) ⊞₂ l • entropyFiltration W (pairVariables (fun ω => A ω + B ω) V) := by
  obtain ⟨powMemMem, hComapEqHB, hHBIdentity⟩ := indepIff.1 hAB
  obtain ⟨uS, algebraMapIdeal⟩ := ENNRealIsDenseTheory.shift powMemMem hHBIdentity (ENNRealIsDenseTheory.submoduleInjectiveSubmodule B)
  have hK' : Indep (pairVariables (fun ω => A ω + B ω) B) K := hK.mono (by traceDivisibilityY) (ENNRealIsDenseTheory.submoduleInjectiveSubmodule K)
  have locFinrankCondition : Loc V := hK.2.1.rootSharpMordellConjecture hV
  rw [boxMidIdentityEq (q B) (l • entropyFiltration W _), boxMidIdentityEq a (l • entropyFiltration W V),
    indepIndepGtEq algebraMapIdeal hK' ((matrixCondition uS.1).smul l) (submoduleMatrix_7 (submoduleMatrix_3 uS.1) l) (hq.isCentered B hComapEqHB) (hq.eqv.aevalEqU hComapEqHB)
      (submoduleMatrix_7 ((submoduleMatrix_3 locFinrankCondition).mono hV) l) ha, ← boxIdentity, ← (entropyFiltration_pair_and_orthogonal_of_indep (hK'.mono (ENNRealIsDenseTheory.submoduleInjective _ _) hV)).1]

theorem locLoc_2 : PrimeNeZeroCondition_46 := by
  intro p _ _ W _ n j Q _ Δ l θ R ρ t J m d ν Z x a Y q hN hj hS hY hq hρ hqnImpl hm hH hν
  have hZImpl : Loc Z := hS.loc
  obtain ⟨E, subInProof_14, hBoundedDegreeIdentity_2⟩ := isRatLeSqrt (ZMod (p ^ j)) hZImpl
  obtain ⟨U, spanUniv_9, iU⟩ := isRatLeSqrt (ZMod (p ^ j) × ZMod (p ^ j)) (subInProof_14.1.evalEqZero hZImpl)
  obtain ⟨A, B, rfl⟩ : ∃ A B : MixedSampleSpace → ZMod (p ^ j), U = pairVariables A B := ⟨fun ω => (U ω).1, fun ω => (U ω).2, rfl⟩
  obtain ⟨powMemMem, hComapEqHB, hHBIdentity⟩ := indepIff.1 spanUniv_9
  obtain ⟨submoduleInProof_74, hSubmoduleShift⟩ := ENNRealIsDenseTheory.shift powMemMem hHBIdentity (ENNRealIsDenseTheory.submoduleInjectiveSubmodule B)
  obtain ⟨hIndepEqMvPolynomial, hElim_2⟩ := iU.elimInProof hBoundedDegreeIdentity_2
  have hIndepEqMono_19 : Indep (pairVariables A B) Z := iU.mono (ENNRealIsDenseTheory.submoduleInjectiveSubmodule _) (ENNRealIsDenseTheory.submoduleInjective_2 E Z)
  obtain ⟨inlInr_6, fractionRingMvPolynomial_13⟩ := ENNRealIsDenseTheory.shift (f := A) subInProof_14 hElim_2 (by traceDivisibilityY)
  have hIndepIdentity_105 : Indep (pairVariables A B) (pairVariables Z fun ω => E ω + A ω) :=
    (fractionRingMvPolynomial_13.elimInProof hIndepEqMono_19).2.mono (ENNRealIsDenseTheory.submoduleInjectiveSubmodule _) (by traceDivisibilityY)
  have hIndepEqMono_13 : Indep (pairVariables A B) (pairVariables Z E) := iU.mono (ENNRealIsDenseTheory.submoduleInjectiveSubmodule _) (by traceDivisibilityY)
  have hIndepEqMono_17 : Indep (fun ω => E ω + A ω) Z := fractionRingMvPolynomial_13.mono (ENNRealIsDenseTheory.submoduleInjectiveSubmodule _) (ENNRealIsDenseTheory.submoduleInjective_2 _ _)
  have hBinEntropy : IsUniformLocal (pairVariables E A) :=
    indepIff.2 ⟨subInProof_14, powMemMem, (iU.mono (ENNRealIsDenseTheory.submoduleInjective A B) (ENNRealIsDenseTheory.submoduleInjective E Z)).symm⟩
  have hLamBound_4 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : (0 : ℝ) ≤ t := by linarith [hN.existsNeZeroInjective.2.1]
  set matrixLog := q B ⊞₂ l • entropyFiltration W (fun ω => A ω + B ω)
  have fx : IsFixedByStabilizer (pairVariables A B) matrixLog :=
    submoduleMatrixGt ((hq.eqv.aevalEqU hComapEqHB).mono (ENNRealIsDenseTheory.submoduleInjective_2 _ _)) (submoduleMatrix_7 ((submoduleMatrix_3 submoduleInProof_74.1).mono (by traceDivisibilityY)) l)
  have casesZero : IsPolarToInvariants matrixLog :=
    (polynomialIffMatrixCondition hSubmoduleShift.symm (hq.isCentered B hComapEqHB) (hq.eqv.aevalEqU hComapEqHB) (submoduleMatrix_7 (submoduleMatrix_3 submoduleInProof_74.1) l)).2 ((matrixCondition submoduleInProof_74.1).smul l)
  have hD : radius matrixLog ≤ 3 * ρ * l * t := by
    have h₁ := hqnImpl B hComapEqHB
    have h₂ := sqrtBound_7 (W := W) hN hj submoduleInProof_74
    have hl : (0 : ℝ) ≤ l := l.coe_nonneg
    refine (spanLeCard _ _).trans ?_
    rw [valuationIdentity_3]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hl, mul_le_mul_of_nonneg_right hLamBound_4 (mul_nonneg hl ht)]
  have toSubmoduleInProof_2 : shiftProj W l q A = projFixedByStabilizer A matrixLog := addIdentity_17 hq.eqv l spanUniv_9
  have key : ∀ {E' : MixedSampleSpace → ZMod (p ^ j)}, IsUniformLocal E' → Indep E' Z → Indep (pairVariables A B) (pairVariables Z E') →
      dist (projFixedByStabilizer (pairVariables A E') (matrixLog ⊞₂ (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E'))))) (shiftProj W l q A ⊞₂ Y E') ≤
        √(6 * ρ * l * t * ν) := by
    intro E' u' i' h'
    have fVImpl : IsDeterminedBy (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E')) (pairVariables Z E') := by traceDivisibilityY
    have hy : IsFixedByStabilizer (pairVariables Z E') (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E'))) :=
      submoduleMatrixGt (hS.fix.mono (ENNRealIsDenseTheory.submoduleInjective _ _)) (submoduleMatrix_7 ((submoduleMatrix_3 ((hZImpl.evalEqZero u'.1).rootSharpMordellConjecture fVImpl)).mono fVImpl) l)
    have ye : Y E' = projFixedByStabilizer E' (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E'))) := by
      rw [hY.2 E' u' i', eqvIndep, projMonoEq (fun ω ω' e => by simp [lieLeNorm, e]) (ENNRealIsDenseTheory.zModValInjective E')]
    have := ENNRealIsDenseTheory.distLeMul_17 h' (ENNRealIsDenseTheory.submoduleInjective A B) (ENNRealIsDenseTheory.submoduleInjective_2 Z E') fx hy casesZero (D := 3 * ρ * l * t) (ν := ν)
      (by rw [← toSubmoduleInProof_2]; exact hm.isCentered A powMemMem) hD (by rw [← ye]; exact hν E' u')
    rwa [← toSubmoduleInProof_2, ← ye, show 2 * (3 * (ρ : ℝ) * l * t) * ν = 6 * ρ * l * t * ν by ring] at this
  let S : (ZMod (p ^ j) × ZMod (p ^ j)) × ZMod (p ^ j) → ℤ := fun v =>
    ((v.1.1 + v.1.2).val : ℤ) + (v.2.val : ℤ) - ((v.2 + v.1.1).val : ℤ)
  have hValuationIdentity_2 : ∀ ω, |(S ((pairVariables (pairVariables A B) E) ω) : ℝ)| ≤ m := fun ω => by
    have h₁ := ENNRealIsDenseTheory.qBound_3 (fun ω => A ω + B ω) ω
    have h₂ := ENNRealIsDenseTheory.qBound_3 E ω
    have h₃ := ENNRealIsDenseTheory.qBound_3 (fun ω => E ω + A ω) ω
    have h₄ := ENNRealIsDenseTheory.neZeroSubmoduleLe (fun ω => A ω + B ω) ω
    have h₅ := ENNRealIsDenseTheory.neZeroSubmoduleLe E ω
    have h₆ := ENNRealIsDenseTheory.neZeroSubmoduleLe (fun ω => E ω + A ω) ω
    have e : (S ((pairVariables (pairVariables A B) E) ω) : ℝ) = lieLeNorm (fun ω => A ω + B ω) ω + lieLeNorm E ω - lieLeNorm (fun ω => E ω + A ω) ω := by
      simp [S, pairVariables, lieLeNorm]
    have hm' := hS.size.1
    push_cast at h₁ h₂ h₃
    rw [e, abs_le]
    constructor <;> linarith
  have hrs : submoduleInProof_2 (p ^ j) (S ∘ (pairVariables (pairVariables A B) E)) = B := funext fun ω => by
    simp only [submoduleInProof_2, S, Function.comp_apply]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  obtain ⟨g, ⟨dualNumberModel, mvPolynomialInl⟩, valuationLtOne⟩ := hH (pairVariables (pairVariables A B) E) S hIndepEqMvPolynomial hValuationIdentity_2 (by rw [hrs]; exact hComapEqHB)
  rw [hrs] at valuationLtOne
  have hSubmodule_5 : ∀ {Γ' : Type} {V : MixedSampleSpace → Γ'}, IsDeterminedBy V (pairVariables (pairVariables A B) E) → moveVar g V = V := fun hV => vIdentity dualNumberModel hV
  have gAImpl : moveVar g A = A := hSubmodule_5 (by traceDivisibilityY)
  have gBImpl : moveVar g B = B := hSubmodule_5 (by traceDivisibilityY)
  have inlInProof_2 : moveVar g E = E := hSubmodule_5 (by traceDivisibilityY)
  have hIndepEqMono_21 : Indep (x ∘ Z) (pairVariables (pairVariables A B) E) := hIndepEqMvPolynomial.symm.mono (fun ω ω' e => by simp [e]) (ENNRealIsDenseTheory.submoduleInjectiveSubmodule _)
  obtain ⟨u₁, i₁⟩ := ENNRealIsDenseTheory.indepInProof_7 (V := lieLeNorm fun ω => E ω + A ω) hS.valuationIdentity_2 hIndepEqMono_21 (by traceDivisibilityY)
  obtain ⟨u₃, i₃⟩ :=
    ENNRealIsDenseTheory.indepInProof_7 (V := fun ω => S ((pairVariables (pairVariables A B) E) ω) + lieLeNorm (fun ω => E ω + A ω) ω) hS.valuationIdentity_2 hIndepEqMono_21 (by traceDivisibilityY)
  have hC : IsDeterminedBy (fun ω => A ω + B ω) (pairVariables (pairVariables A B) E) := by traceDivisibilityY
  have hAddIdentity_136 : IsUniformLocal (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm fun ω => E ω + A ω))) :=
    indepIff.2 ⟨submoduleInProof_74, u₁, (i₁.mono (ENNRealIsDenseTheory.submoduleInjectiveSubmodule _) hC).symm⟩
  have hAddIdentity_119 : IsUniformLocal (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) fun ω => S ((pairVariables (pairVariables A B) E) ω) + lieLeNorm (fun ω => E ω + A ω) ω)) :=
    indepIff.2 ⟨submoduleInProof_74, u₃, (i₃.mono (ENNRealIsDenseTheory.submoduleInjectiveSubmodule _) hC).symm⟩
  have hg₁ : moveVar g (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm fun ω => E ω + A ω))) =
      pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (moveVar g (x ∘ Z)) (lieLeNorm fun ω => E ω + A ω)) := by
    show pairVariables (fun ω => moveVar g A ω + moveVar g B ω) (mvPolynomialPolynomial_2 (moveVar g (x ∘ Z)) (lieLeNorm fun ω => moveVar g E ω + moveVar g A ω)) = _
    rw [gAImpl, gBImpl, inlInProof_2]
  have signIdentity : (l : ℝ) * dist (entropyFiltration W (moveVar g (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm fun ω => E ω + A ω)))))
      (entropyFiltration W (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) fun ω => S ((pairVariables (pairVariables A B) E) ω) + lieLeNorm (fun ω => E ω + A ω) ω))) ≤ 1 := by
    refine distLeOne_4 hN hj hS.size.2.2 (hAddIdentity_136.locInProof g) hAddIdentity_119 ?_
    rw [hg₁]
    refine (ENNRealIsDenseTheory.measureRealMonoSubmoduleLe fun ω hNeInProof e => hNeInProof (Prod.ext rfl ?_)).trans mvPolynomialInl
    show moveVar g (x ∘ Z) ω + _ = (x ∘ Z) ω + _
    rw [e]
    simp only [mvPolynomialPolynomial_2, Function.comp_apply]
    push_cast
    ring
  have hV₃ : ∀ ω, mvPolynomialPolynomial_2 (x ∘ Z) (fun ω => S ((pairVariables (pairVariables A B) E) ω) + lieLeNorm (fun ω => E ω + A ω) ω) ω =
      mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E) ω + (((A ω + B ω).val : ℤ) : ZMod Q) := fun ω => by
    simp only [mvPolynomialPolynomial_2, S, pairVariables, lieLeNorm]
    push_cast
    ring
  have iooCarrier : entropyFiltration W (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) fun ω => S ((pairVariables (pairVariables A B) E) ω) + lieLeNorm (fun ω => E ω + A ω) ω)) =
      entropyFiltration W (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E))) := by
    refine leAntisymmSetoidBoundEq (fun ω ω' e => ?_) (fun ω ω' e => ?_)
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₂ : mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E) ω = mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E) ω' := congrArg Prod.snd e
      exact Prod.ext e₁ (by
        show mvPolynomialPolynomial_2 (x ∘ Z) (fun ω => S (pairVariables (pairVariables A B) E ω) + lieLeNorm (fun ω => E ω + A ω) ω) ω =
          mvPolynomialPolynomial_2 (x ∘ Z) (fun ω => S (pairVariables (pairVariables A B) E ω) + lieLeNorm (fun ω => E ω + A ω) ω) ω'
        rw [hV₃, hV₃, e₂, e₁])
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₃ : mvPolynomialPolynomial_2 (x ∘ Z) (fun ω => S ((pairVariables (pairVariables A B) E) ω) + lieLeNorm (fun ω => E ω + A ω) ω) ω =
          mvPolynomialPolynomial_2 (x ∘ Z) (fun ω => S ((pairVariables (pairVariables A B) E) ω) + lieLeNorm (fun ω => E ω + A ω) ω) ω' := congrArg Prod.snd e
      rw [hV₃, hV₃, e₁] at e₃
      exact Prod.ext e₁ (add_right_cancel e₃)
  have subInProof_6 : g • ((q B ⊞₂ a) ⊞₂ l • entropyFiltration W (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm fun ω => E ω + A ω)))) =
      (q B ⊞₂ g • a) ⊞₂ l • entropyFiltration W (moveVar g (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm fun ω => E ω + A ω)))) := by
    rw [isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, (hq.eqv.aevalEqU hComapEqHB) g gBImpl, smul_comm, locIdentity g hAddIdentity_136.1]
  have move : dist (g • ((q B ⊞₂ a) ⊞₂ l • entropyFiltration W (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm fun ω => E ω + A ω)))))
      ((q B ⊞₂ a) ⊞₂ l • entropyFiltration W (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E)))) ≤ d + 1 := by
    rw [subInProof_6, ← iooCarrier]
    refine (distBound _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [boxMidIdentityEq (q B), boxMidIdentityEq (q B)]
      exact valuationLtOne
    · rw [RadialMetricAction.distIdentity]
      exact signIdentity
  have k₁ := key inlInr_6 hIndepEqMono_17 hIndepIdentity_105
  have k₂ := key subInProof_14 hBoundedDegreeIdentity_2 hIndepEqMono_13
  rw [zMod_8 hq l spanUniv_9 hIndepIdentity_105 (by traceDivisibilityY) (hS.fix.mono (ENNRealIsDenseTheory.submoduleInjective _ _)),
    projMonoEq (Z' := pairVariables A E) (fun ω ω' e => by
      simp only [pairVariables, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by simp [e.1, e.2]⟩) (fun ω ω' e => by
      simp only [pairVariables, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (by rw [← e.1] at e; exact e.2)⟩)] at k₁
  rw [zMod_8 hq l spanUniv_9 hIndepEqMono_13 (by traceDivisibilityY) (hS.fix.mono (ENNRealIsDenseTheory.submoduleInjective _ _))] at k₂
  have towResolveRightMem := submoduleMatrix_11 (pairVariables A E)
    ((q B ⊞₂ a) ⊞₂ l • entropyFiltration W (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm fun ω => E ω + A ω)))) g (hSubmodule_5 (by traceDivisibilityY))
  rw [locIdentity_3, hSubmodule_5 (by traceDivisibilityY)] at towResolveRightMem
  have mid := (distBound_12 (pairVariables A E) _ _).trans move
  rw [towResolveRightMem] at mid
  refine sumInProof_3 hY.1 (eqvInProof_6 hq.eqv l) hBinEntropy ?_
  rw [boxMidIdentityEq (Y _), boxMidIdentityEq (Y E)]
  rw [dist_comm] at k₁
  linarith [dist_triangle4 (shiftProj W l q A ⊞₂ Y fun ω => E ω + A ω)
    (projFixedByStabilizer (pairVariables A E) ((q B ⊞₂ a) ⊞₂ l • entropyFiltration W (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm fun ω => E ω + A ω)))))
    (projFixedByStabilizer (pairVariables A E) ((q B ⊞₂ a) ⊞₂ l • entropyFiltration W (pairVariables (fun ω => A ω + B ω) (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E)))))
    (shiftProj W l q A ⊞₂ Y E)]

end Arithmetic.E.DenseGeometryEstimates
