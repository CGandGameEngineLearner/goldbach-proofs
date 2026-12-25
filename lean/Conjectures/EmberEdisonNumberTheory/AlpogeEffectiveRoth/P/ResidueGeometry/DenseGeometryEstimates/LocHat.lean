import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

namespace PrimeNeZeroCondition_35

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense]

theorem distLeOne_6 {n Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : NumberFieldLogHeightCondition p n l θ R t J)
    (hQ : Real.log Q ≤ J) {A B : MixedSampleSpace → ZMod Q} (hA : IsUniformLocal A) (hB : IsUniformLocal B)
    (hAB : eventProbability (fun ω => A ω ≠ B ω) ≤ 2 * J⁻¹ ^ 3) : dist (l • entropyFiltration W A) (l • entropyFiltration W B) ≤ 1 := by
  have hJImpl : 16 ≤ J := by nlinarith [hN.existsNeZeroInjective.2.1, hN.existsNeZeroInjective.2.2]
  have idealCondition : J⁻¹ ^ 3 ≤ 1 / 4 := by
    rw [inv_pow]
    have h4 : (4 : ℝ) ≤ J ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hJImpl 3)
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact h4)
  have inlInProof_57 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have h := distLeBinEntropy_2 (x := fun E : MixedSampleSpace → ZMod Q => l • entropyFiltration W E) (eqvSmul eqvSubmodule l) (valuationIffComap.1 (submoduleInProof_68.smul l)) hA hB hAB (by linarith)
  rw [ZMod.card] at h
  have hs : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log Q) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    gcongr
  have hl : 0 ≤ (l : ℝ) := l.coe_nonneg
  nlinarith [hN.binEntropyBound, mul_le_mul_of_nonneg_left hs hl]

end PrimeNeZeroCondition_35

open PrimeNeZeroCondition_35 in
theorem locHat (resInProof_21 : SubmoduleIndepCondition_2) : PrimeNeZeroCondition_35 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y hN _ hS hY hP V iVImpl hV E subInProof_14 hat
  obtain ⟨g, gVImpl, hOneMulVecIdentity⟩ := resInProof_21 iVImpl subInProof_14.1
  have eInProof : IsUniformLocal (moveVar g E) := subInProof_14.locInProof g
  have hatImpl : eventProbability (fun ω => moveVar g E ω ≠ submoduleInProof_2 _ V ω) ≤ J⁻¹ ^ 4 := by
    have loc : Loc fun ω => E ω ≠ submoduleInProof_2 (p ^ j) V ω := (subInProof_14.1.evalEqZero iVImpl.1).rootSharpMordellConjecture (by traceDivisibilityY)
    rw [← gVImpl]
    exact (locIdentity_2 g loc).trans_le hat
  have red : dist (eqvIndep Z x a l V) (Y E) = dist (eqvIndep Z x a l V) (Y (moveVar g E)) := by
    have ptsImage : g • eqvIndep Z x a l V = eqvIndep Z x a l V := submoduleMatrix_11 V _ g gVImpl
    rw [← hY.1 g E subInProof_14, ← _root_.dist_smul g, ptsImage]
  rw [red, hY.2 _ eInProof (ENNRealIsDenseTheory.indepInProof_3 hOneMulVecIdentity (ENNRealIsDenseTheory.submoduleInjective _ _))]
  clear red hat
  generalize moveVar g E = E' at eInProof hatImpl hOneMulVecIdentity
  let S : ZMod (p ^ j) × ℤ → ℤ := fun e => if e.1 = (e.2 : ZMod (p ^ j)) then e.2 - ((e.1.val : ℕ) : ℤ) else 0
  have hS' : ∀ ω, E' ω = submoduleInProof_2 _ V ω → S (pairVariables E' V ω) = V ω - lieLeNorm E' ω := fun ω e => ite_eq_left e
  obtain ⟨h, ⟨hT, hsh⟩, ha⟩ := hP (pairVariables E' V) S hOneMulVecIdentity fun ω => by
    have hm := hS.size.1
    have hvImpl := abs_le.1 (show |(V ω : ℝ)| ≤ m / 2 by linarith [hV ω])
    have h₁ : ((E' ω).val : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast (ZMod.val_lt (E' ω)).le
    by_cases e : E' ω = submoduleInProof_2 _ V ω
    · rw [hS' ω e]
      refine ⟨?_, ?_⟩
      · simp only [lieLeNorm]
        push_cast
        rw [abs_le]
        constructor <;> linarith [(E' ω).val.cast_nonneg (α := ℝ)]
      · have c : ((V ω - lieLeNorm E' ω : ℤ) : ZMod (p ^ j)) = 0 := by
          rw [Int.cast_sub, ENNRealIsDenseTheory.zModIdentity_13, e, submoduleInProof_2, sub_self]
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ j)).1 c
    · have : S (pairVariables E' V ω) = 0 := ite_eq_right e
      rw [this]
      exact ⟨by rw [Int.cast_zero, abs_zero]; linarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j], dvd_zero _⟩
  have hEImpl : moveVar h E' = E' := vIdentity hT (ENNRealIsDenseTheory.submoduleInjective _ _)
  have iX : Indep (x ∘ Z) (pairVariables E' V) := ENNRealIsDenseTheory.indepInProof_3 hOneMulVecIdentity.symm fun _ _ e => congrArg x e
  obtain ⟨powMemMem, -⟩ := ENNRealIsDenseTheory.indepInProof_7 (V := lieLeNorm E') hS.valuationIdentity_2 iX (by traceDivisibilityY)
  obtain ⟨hComapEqHB, -⟩ := ENNRealIsDenseTheory.indepInProof_7 (V := V) hS.valuationIdentity_2 iX (by traceDivisibilityY)
  have homogeneousComponentMemMove : moveVar h (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E')) = mvPolynomialPolynomial_2 (moveVar h (x ∘ Z)) (lieLeNorm E') := by
    conv_rhs => rw [← hEImpl]
    rfl
  have signIdentity : eventProbability (fun ω => mvPolynomialPolynomial_2 (moveVar h (x ∘ Z)) (lieLeNorm E') ω ≠ mvPolynomialPolynomial_2 (x ∘ Z) V ω) ≤ 2 * J⁻¹ ^ 3 := by
    have hJImpl : 1 ≤ J := by nlinarith [hN.existsNeZeroInjective.2.1, hN.existsNeZeroInjective.2.2]
    have idealInProof_69 : J⁻¹ ^ 4 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hJImpl) (by norm_num)
    refine (ENNRealIsDenseTheory.addBound_5 hsh hatImpl fun ω h₁ h₂ => ?_).trans (by linarith)
    push Not at h₁ h₂ ⊢
    simp only [mvPolynomialPolynomial_2] at h₁ ⊢
    rw [h₁]
    simp only [Function.comp_apply]
    rw [hS' ω h₂]
    push_cast
    ring
  have hu : dist (h • (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E')))) (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) V)) ≤ d + 1 := by
    rw [isometrySmulLipschitzWithEq, smul_comm h l, eqvSubmodule h _ powMemMem, homogeneousComponentMemMove]
    exact (distBound _ _ _ _).trans (add_le_add ha
      (distLeOne_6 hN hS.size.2.2 (homogeneousComponentMemMove ▸ powMemMem.locInProof h) hComapEqHB signIdentity))
  have f₁ : IsFixedByStabilizer (pairVariables Z E') (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E'))) :=
    submoduleMatrixGt (hS.fix.mono (ENNRealIsDenseTheory.submoduleInjective _ _)) (submoduleMatrix_7 ((eqvSubmodule.aevalEqU powMemMem).mono (by traceDivisibilityY)) l)
  have f₂ : IsFixedByStabilizer (pairVariables Z V) (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) V)) :=
    submoduleMatrixGt (hS.fix.mono (ENNRealIsDenseTheory.submoduleInjective _ _)) (submoduleMatrix_7 ((eqvSubmodule.aevalEqU hComapEqHB).mono (by traceDivisibilityY)) l)
  have p₁ := eqvEq hOneMulVecIdentity.symm (ENNRealIsDenseTheory.submoduleInjective _ _) f₁
  rw [projMonoEq (ENNRealIsDenseTheory.zModValInjective E') (by traceDivisibilityY)] at p₁
  have p₂ := eqvEq hOneMulVecIdentity.symm (ENNRealIsDenseTheory.submoduleInjective_2 _ _) f₂
  have p₃ := locIdentity_3 h (pairVariables E' V) (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E')))
  rw [hT, submoduleMatrix_11 _ _ h hT] at p₃
  unfold eqvIndep
  rw [← p₁, ← p₂, p₃, dist_comm]
  exact (distBound_12 _ _ _).trans hu

end Arithmetic.E.DenseGeometryEstimates
