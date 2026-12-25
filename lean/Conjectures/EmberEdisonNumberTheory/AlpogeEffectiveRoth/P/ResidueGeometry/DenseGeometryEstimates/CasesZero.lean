import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.EqvEqv
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

private theorem eqvLeSucc {x : PrimePowerFiltrationRule W j} (hx : IsCenteredEquivariant x) : IsCenteredEquivariant (x.up (j + 1)) :=
  ⟨hx.eqv.comp (polynomialIdentityZMod (Nat.le_succ j)), fun _ hE => hx.isCentered _ (hE.comp (polynomialIdentityZMod (Nat.le_succ j)))⟩

private theorem preIdentity_3 (x : PrimePowerFiltrationRule W j) : lowDigitExtension x = pre 1 x := funext fun L => by simp [lowDigitExtension, pre]

private theorem addIdentity_328 (x : PrimePowerFiltrationRule W j) : (lowDigitExtension x).up (j + 1 + 1) = lowDigitExtension (x.up (j + 1)) := funext fun L => by
  have low : digitAt p 0 ∘ lowDigits p (j + 1) ∘ L = digitAt p 0 ∘ L := funext fun ω => zModIdentity_7 (by omega) (by omega) _
  have high : down p j ∘ lowDigits p (j + 1) ∘ L = lowDigits p j ∘ down p (j + 1) ∘ L :=
    funext fun ω => (IndepIsDenseTheory.polynomialIdentityIdentity_8 (Nat.le_succ j) _).symm
  simp only [PrimePowerFiltrationRule.up, lowDigitExtension, low, high]

theorem casesZero_2 (preInProof_6 : PrimeNeZeroCondition_15) (preInProof_5 : PrimeNeZeroCondition_8) : PrimeNeZeroCondition_53 := by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨casesZero, hPowIdentity_28, instValuationSubringMax⟩, ⟨lx, hCasesZero, lq⟩, split⟩ := h
  have one : ∀ {k} {y : PrimePowerFiltrationRule W k}, Le y (entropyFiltration W) → Le y fun E => (1 : ℝ≥0) • entropyFiltration W E := fun hy => by simpa using hy
  have hSubringIdentity_2 := preInProof_5 casesZero (one lx)
  have hPre_3 := preInProof_5 hPowIdentity_28 (one hCasesZero)
  have lamToNNReal := preInProof_5 instValuationSubringMax lq
  have nu := eqvLeSucc hPowIdentity_28
  refine ⟨⟨preIdentity_3 x ▸ hSubringIdentity_2.1, preIdentity_3 x' ▸ hPre_3.1, lamToNNReal.1⟩, ⟨?_, ?_, lamToNNReal.2.1⟩, ?_⟩
  · rw [preIdentity_3]
    simpa using hSubringIdentity_2.2.1
  · rw [preIdentity_3]
    simpa using hPre_3.2.1
  intro Δ A₁ A₂ Z c hA hi hc
  have all : IsUniformLocal (pairVariables (pairVariables (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂)) (pairVariables (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂))) :=
    (IndepIsDenseTheory.equivOfBijective hA ((bijectiveGtZMod_2 (j + 1)).prodMap (bijectiveGtZMod_2 (j + 1)))).comp
      (uniqueApplySymmApply (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN, hB, hNB⟩ := indepIff.1 all
  have hIndepIdentity_39 : Indep (pairVariables (pairVariables (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂)) (pairVariables (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂))) Z :=
    hi.mono (IndepIsDenseTheory.dependsOnGt (fun a : ZMod (p ^ (j + 1 + 1)) × ZMod (p ^ (j + 1 + 1)) =>
      ((digitAt p 0 a.1, digitAt p 0 a.2), (down p (j + 1) a.1, down p (j + 1) a.2))) (pairVariables A₁ A₂)) fun _ _ e => e
  have hNZ := indepGt_2 hNB hIndepIdentity_39
  have hBZ := ENNRealIsDenseTheory.indepInProof_3 hIndepIdentity_39 (ENNRealIsDenseTheory.submoduleInjective_2 _ _)
  have hAddIdentity_50 : IsDeterminedBy (down p (j + 1) ∘ A₁) (pairVariables (pairVariables (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have hAddIdentity_96 : IsDeterminedBy (down p (j + 1) ∘ A₂) (pairVariables (pairVariables (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have hPre_2 : ∀ (y : PrimePowerFiltrationRule W (j + 1)), IsCenteredEquivariant y → ∀ s : ℤ,
      IsFixedByStabilizer (pairVariables (pairVariables (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂)) Z) (y (isHomogeneousMemAlgebraMap (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.aevalEqU (indepIff.1 (shiftZMod hB s)).1).mono (shiftZMod_2 hAddIdentity_50 hAddIdentity_96 s)
  have hEqvIdentity_3 := (nu.eqv.aevalEqU (indepIff.1 hB).2.1).mono hAddIdentity_96
  have isCartanSubalgebraEqC : ∀ v, IsFixedByStabilizer (pairVariables (pairVariables (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (ENNRealIsDenseTheory.submoduleInjective_2 _ _)
  have hSubmoduleMatrix : ∀ v : Fin 3, IsFixedByStabilizer (pairVariables (pairVariables (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂)) Z)
      ((l • x (isHomogeneousMemAlgebraMap (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂) (toNNRealSubmodule v)) ⊞₂ l • x'.up (j + 1) (down p (j + 1) ∘ A₂)) ⊞₂ c v) :=
    fun v => submoduleMatrixGt (submoduleMatrixGt (submoduleMatrix_7 (hPre_2 x casesZero _) l) (submoduleMatrix_7 hEqvIdentity_3 l)) (isCartanSubalgebraEqC v)
  have label : ∀ v : Fin 3, (l • lowDigitExtension x (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ l • (lowDigitExtension x').up (j + 1 + 1) A₂) ⊞₂ c v =
      l • entropyFiltration W (pairVariables (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂)) ⊞₂
        ((l • x (isHomogeneousMemAlgebraMap (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂) (toNNRealSubmodule v)) ⊞₂ l • x'.up (j + 1) (down p (j + 1) ∘ A₂)) ⊞₂ c v) := by
    intro v
    rw [addIdentity_328, preIdentity_3, preIdentity_3, ← boxIdentity, preInProof_6 casesZero (one lx) nu A₁ A₂ hA, one_smul, boxIdentity, boxIdentity]
    exact (distIdentity_3 hNZ ((matrixCondition hN.1).smul l) (submoduleMatrix_7 (submoduleMatrix_3 hN.1) l)
      (submoduleMatrixGt (submoduleMatrix_7 (hPre_2 x casesZero _) l) (submoduleMatrix_7 hEqvIdentity_3 l)) (isCartanSubalgebraEqC v)).2.symm
  have hAddIdentity_89 : (isDenseSubmodule θ fun v => (l • lowDigitExtension x (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ l • (lowDigitExtension x').up (j + 1 + 1) A₂) ⊞₂ c v) =
      R • entropyFiltration W (pairVariables (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂)) ⊞₂ isDenseSubmodule θ fun v =>
        (l • x (isHomogeneousMemAlgebraMap (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂) (toNNRealSubmodule v)) ⊞₂ l • x'.up (j + 1) (down p (j + 1) ∘ A₂)) ⊞₂ c v := by
    have weight : θ ≤ 3 * l := hsum ▸ le_self_add
    have sumMemSubmodule_2 : 3 * l - θ = R := by rw [← hsum, add_tsub_cancel_left]
    simp only [label]
    rw [isDenseSubmodule, mulIdentity_104 (injectiveGtAlgebraicClosure hp) hN hNZ hSubmoduleMatrix l 6, Nat.cast_ofNat,
      lamSubmoduleIdentity hN hNZ (injectiveAlgebraicClosure (injectiveGtAlgebraicClosure hp) hSubmoduleMatrix 6) weight, sumMemSubmodule_2]
  have hPreIdentity_2 : (pre R q (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ R • (lowDigitExtension x').up (j + 1 + 1) A₂) ⊞₂ isDenseSubmodule θ c =
      R • entropyFiltration W (pairVariables (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂)) ⊞₂
        ((q (isHomogeneousMemAlgebraMap (down p (j + 1) ∘ A₁) (down p (j + 1) ∘ A₂) 6) ⊞₂ R • x'.up (j + 1) (down p (j + 1) ∘ A₂)) ⊞₂ isDenseSubmodule θ c) := by
    have injectiveEqAlgebraMap : R • lowDigitExtension (x'.up (j + 1)) A₂ = pre R (fun E => R • x'.up (j + 1) E) A₂ := by
      simp only [lowDigitExtension, pre, boxIdentity]
    rw [addIdentity_328, injectiveEqAlgebraMap, preInProof_6 instValuationSubringMax lq (LevelLift.eqvSmulGt nu R) A₁ A₂ hA 6]
    exact (distIdentity_3 hNZ ((matrixCondition hN.1).smul R) (submoduleMatrix_7 (submoduleMatrix_3 hN.1) R)
      (submoduleMatrixGt (hPre_2 q instValuationSubringMax 6) (submoduleMatrix_7 hEqvIdentity_3 R)) (submoduleLoc hp hNZ.2.1 isCartanSubalgebraEqC θ)).2.symm
  rw [hAddIdentity_89, hPreIdentity_2]
  exact (pow_le_pow_left₀ dist_nonneg (ShareDistSmulTheory.distBound_18 _ _ _) 2).trans (split _ _ Z c hB hBZ hc)

end Arithmetic.E.DenseGeometryEstimates
