import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

theorem zModLoc_2 : PrimeNeZeroCondition_13 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y r hN hj hS hY hr hle hlo
  obtain ⟨P, hUNotMemP, hEvalDistinctEqPull⟩ := isRatLeSqrt (ZMod (p ^ j) × ZMod (p ^ j)) hS.loc
  set A : MixedSampleSpace → ZMod (p ^ j) := fun ω => (P ω).1
  set E : MixedSampleSpace → ZMod (p ^ j) := fun ω => (P ω).2
  have hP : pairVariables A E = P := rfl
  rw [← hP] at hUNotMemP hEvalDistinctEqPull
  refine sumInProof_3 hr.eqv hY.1 hUNotMemP ?_
  obtain ⟨powMemMem, subInProof_14, hIndepIff_32⟩ := indepIff.1 hUNotMemP
  have iA : Indep A (pairVariables E Z) := indepGt_2 hIndepIff_32 hEvalDistinctEqPull
  have submoduleZMod : IsDeterminedBy E (pairVariables E Z) := ENNRealIsDenseTheory.submoduleInjective _ _
  have hValuationSubringEqRangeStep : IsDeterminedBy Z (pairVariables E Z) := ENNRealIsDenseTheory.submoduleInjective_2 _ _
  set X : MixedSampleSpace → ZMod Q := x ∘ Z with hX
  set arithmeticRoth : MixedSampleSpace → ZMod Q := mvPolynomialPolynomial_2 X (lieLeNorm E) with hAlgebraMapCoeff
  set F : W.M.F := l • entropyFiltration W arithmeticRoth with hF
  have hArithmeticRothIdentity_3 : IsDeterminedBy arithmeticRoth (pairVariables E Z) := fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h
    simp [hAlgebraMapCoeff, hX, mvPolynomialPolynomial_2, lieLeNorm, h.1, h.2]
  have fa : IsFixedByStabilizer (pairVariables E Z) a := hS.fix.mono hValuationSubringEqRangeStep
  have submoduleZMod_2 : IsFixedByStabilizer (pairVariables E Z) F := submoduleMatrix_7 ((submoduleMatrix_3 ((subInProof_14.1.evalEqZero hS.loc).rootSharpMordellConjecture hArithmeticRothIdentity_3)).mono hArithmeticRothIdentity_3) l
  have primeInProof : IsFixedByStabilizer (pairVariables E Z) (a ⊞₂ F) := submoduleMatrixGt fa submoduleZMod_2
  have hYE : Y E = projFixedByStabilizer E (a ⊞₂ F) := by
    rw [hY.2 E subInProof_14 (ENNRealIsDenseTheory.indepInProof_3 hEvalDistinctEqPull (ENNRealIsDenseTheory.submoduleInjective_2 A E)), eqvIndep]
    refine projMonoEq (fun ω ω' h => by simp [lieLeNorm, h]) (fun ω ω' h => ?_) _
    have := congrArg (Int.cast : ℤ → ZMod (p ^ j)) h
    rwa [ENNRealIsDenseTheory.zModIdentity_13, ENNRealIsDenseTheory.zModIdentity_13] at this
  have proj : ∀ S : MixedSampleSpace → ZMod (p ^ j), IsUniformLocal S → Indep S (pairVariables E Z) →
      projFixedByStabilizer (pairVariables S E) (r S ⊞₂ (a ⊞₂ F)) = r S ⊞₂ Y E := fun S uS algebraMapIdeal => by
    rw [hYE]
    exact distBoundUIdentityEq algebraMapIdeal submoduleZMod (hr.isCentered S uS) (hr.eqv.aevalEqU uS) primeInProof
  obtain ⟨-, -, -, ⟨differentiableOnEqExp, ht, htJ⟩, hCardEqBy⟩ := hN
  have hJImpl : 16 ≤ J := by nlinarith
  have hJ0Impl : 0 < J := by linarith
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hinv : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hJImpl
  have hDivPosIdentity : 0 ≤ J⁻¹ := inv_nonneg.2 hJ0Impl.le
  have h3 : J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one hDivPosIdentity (by linarith) (by norm_num)
  have hPowEqPowLePowOfLeOne_3 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one hDivPosIdentity (by linarith) (by norm_num)
  have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := by positivity
  obtain ⟨hZModIdentity_28, hShiftSubmoduleZMod⟩ := ENNRealIsDenseTheory.shift powMemMem iA submoduleZMod
  set Rx : MixedSampleSpace → ZMod (p ^ j) := fun ω => ((x (Z ω)).val : ZMod (p ^ j)) with castAddInProof_7
  obtain ⟨uD, frameFrame⟩ := ENNRealIsDenseTheory.shift (f := fun ω => -Rx ω) powMemMem iA fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h
    simp [castAddInProof_7, h.2]
  set D : MixedSampleSpace → ZMod (p ^ j) := fun ω => A ω + -Rx ω with hD
  set κ : ZMod Q → ZMod (p ^ j) := fun w => (w.val : ZMod (p ^ j)) with hκ
  obtain ⟨hShiftArithmeticRoth_2, hShiftArithmeticRoth⟩ := ENNRealIsDenseTheory.shift (f := fun ω => κ (arithmeticRoth ω)) uD frameFrame fun ω ω' h => congrArg κ (hArithmeticRothIdentity_3 ω ω' h)
  have wrap : eventProbability (fun ω => A ω + E ω ≠ D ω + κ (arithmeticRoth ω)) ≤ 2 * J⁻¹ ^ 3 := by
    have sub : ∀ ω, lieLeNorm (mvPolynomialPolynomial_2 X (lieLeNorm E)) ω = lieLeNorm X ω + lieLeNorm E ω → A ω + E ω = D ω + κ (arithmeticRoth ω) := fun ω hw => by
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ j)) hw
      simp only [lieLeNorm, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
      simp only [hD, hκ, castAddInProof_7, hAlgebraMapCoeff, hX]
      rw [show ((mvPolynomialPolynomial_2 (x ∘ Z) (lieLeNorm E) ω).val : ZMod (p ^ j)) = ((x (Z ω)).val : ZMod (p ^ j)) + E ω from h2]
      ring
    refine (ENNRealIsDenseTheory.measureRealMonoSubmoduleLe (B := fun ω => lieLeNorm (mvPolynomialPolynomial_2 X (lieLeNorm E)) ω ≠ lieLeNorm X ω + lieLeNorm E ω)
      fun ω hNeInProof hw => hNeInProof (sub ω hw)).trans ?_
    have iX : Indep X (lieLeNorm E) := ENNRealIsDenseTheory.indepInProof_2 (ENNRealIsDenseTheory.indepInProof_3 hEvalDistinctEqPull.symm fun ω ω' h => by simp [hX, h])
      fun ω ω' h => by simp [pairVariables, lieLeNorm] at h ⊢; rw [h.2]
    refine (submoduleZModLePow hS.valuationIdentity_2 iX (m := m) fun ω => (ENNRealIsDenseTheory.qBound E ω).trans ?_).trans ?_
    · push_cast; linarith [hS.size.1]
    · rw [div_le_iff₀ hQ]
      have e : J⁻¹ ^ 5 * J ^ 5 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hJ0Impl.ne', one_pow]
      have m0 : 0 ≤ m := by linarith [hS.size.1]
      nlinarith [hS.size.2.1, pow_nonneg hDivPosIdentity 5, pow_nonneg hDivPosIdentity 3]
  have c1 : dist (r (fun ω => A ω + E ω)) (r fun ω => D ω + κ (arithmeticRoth ω)) ≤ 1 := by
    refine (distLeBinEntropy_2 hr.eqv (valuationIffComap.1 hle) hZModIdentity_28 hShiftArithmeticRoth_2 wrap (by linarith)).trans ?_
    have card : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have := Real.log_nonneg (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
      calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
        _ ≤ J := differentiableOnEqExp.trans htJ
    have le : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j)))) ≤
        √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
      gcongr
    have analyticAtInProof : (0 : ℝ) ≤ l := l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)]
  have boundRange := hr.isCentered D uD
  have c2 : r (fun ω => D ω + κ (arithmeticRoth ω)) ⊞₂ (a ⊞₂ F) = (r D ⊞₂ a) ⊞₂ F := by
    calc r (fun ω => D ω + κ (arithmeticRoth ω)) ⊞₂ (a ⊞₂ F) = r (fun ω => D ω + κ (arithmeticRoth ω)) ⊞₂ (F ⊞₂ a) := by rw [boxMidIdentityEq a F]
      _ = (r (fun ω => D ω + κ (arithmeticRoth ω)) ⊞₂ F) ⊞₂ a :=
          (distIdentity_3 hShiftArithmeticRoth (hr.isCentered _ hShiftArithmeticRoth_2) (hr.eqv.aevalEqU hShiftArithmeticRoth_2) submoduleZMod_2 fa).2
      _ = (r D ⊞₂ F) ⊞₂ a := by rw [hF, addIdentity_10 hr.eqv hle uD (ENNRealIsDenseTheory.indepInProof_2 frameFrame hArithmeticRothIdentity_3)             κ]
      _ = r D ⊞₂ (a ⊞₂ F) := by rw [← (distIdentity_3 frameFrame boundRange (hr.eqv.aevalEqU uD) submoduleZMod_2 fa).2, boxMidIdentityEq F a]
      _ = (r D ⊞₂ a) ⊞₂ F := (distIdentity_3 frameFrame boundRange (hr.eqv.aevalEqU uD) fa submoduleZMod_2).2
  have c3Impl : dist ((r D ⊞₂ a) ⊞₂ F) (r A ⊞₂ (a ⊞₂ F)) ≤ d := by
    rw [(distIdentity_3 iA (hr.isCentered A powMemMem) (hr.eqv.aevalEqU powMemMem) fa submoduleZMod_2).2]
    refine (distBound_17 _ _ _).trans ?_
    have back : (fun ω => D ω + ((x (Z ω)).val : ZMod (p ^ j))) = A := funext fun ω => by simp [hD, castAddInProof_7]
    have := hlo D uD (ENNRealIsDenseTheory.indepInProof_2 frameFrame hValuationSubringEqRangeStep)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ hZModIdentity_28 hShiftSubmoduleZMod, ← proj _ powMemMem iA, projMonoEq (Z' := pairVariables A E) (fun ω ω' h => by
      simp only [pairVariables, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1, h.2], h.2⟩) (fun ω ω' h => by
      simp only [pairVariables, Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1, h.2⟩)]
  refine (distBound_12 _ _ _).trans ((dist_triangle _ (r (fun ω => D ω + κ (arithmeticRoth ω)) ⊞₂ (a ⊞₂ F)) _).trans ?_)
  have hCardEqGcongr := (distBound_17 _ _ (a ⊞₂ F)).trans c1
  rw [c2] at hCardEqGcongr ⊢
  linarith

end Arithmetic.E.DenseGeometryEstimates
