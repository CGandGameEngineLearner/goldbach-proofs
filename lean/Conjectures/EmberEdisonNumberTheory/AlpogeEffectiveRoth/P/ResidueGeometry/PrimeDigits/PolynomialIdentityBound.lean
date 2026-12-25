module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.IsGoodRule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Right
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.IInfCongrConeEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix

@[expose] public section
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.TripleIndATheory
open RadialMetricAction ResidueGeometry

section BlockCopies
variable {Γ Δ : Type}

private theorem indepGt_16 {Z : MixedSampleSpace → Γ} {arithmeticRoth : ℕ → MixedSampleSpace → Δ} {g : ℕ → mixedRenamingGroup} (h : SubmoduleKeepLocDisjointUnionRight Z arithmeticRoth g) (N : ℕ) :
    Indep (fun ω (l : Fin (N + 1)) => arithmeticRoth l ω) Z := by
  induction N with
  | zero => exact (DependsOnIndATheory.indepInProof_14 (h.ind 0)).mono (fun _ _ e => funext fun l => by rwa [Fin.val_eq_zero l]) fun _ _ e => e
  | succ N ih =>
    have last : Indep (arithmeticRoth (N + 1)) (pairVariables (fun ω (l : Fin (N + 1)) => arithmeticRoth l ω) Z) :=
      (h.ind (N + 1)).mono (fun _ _ e => e) fun _ _ e => congrArg Prod.swap e
    refine (last.elimInProof ih).1.mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    induction l using Fin.lastCases with
    | last => exact congrArg Prod.fst e
    | cast l => exact congrFun (congrArg Prod.snd e) l

variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] [Fintype Δ]

theorem distLeMulNNRealLe {Z : MixedSampleSpace → Γ} {e : MixedSampleSpace → Δ} (he : IsUniformLocal e) (ind : Indep e Z) {Ξ x a b : W.M.F} (powerSeriesCoeff_13 : IsFixedByStabilizer Z Ξ)
    (hx : IsFixedByStabilizer (pairVariables Z e) x) (hN : IsPolarToInvariants a) (ha : IsFixedByStabilizer e a) (hb : IsFixedByStabilizer Z b) (isOpenMemTarget : IsAsymptotic Ξ x (a ⊞₂ b))
    (topInProof : ∀ {Θ : Type} (V : MixedSampleSpace → Θ), Indep V Z →
      ∃ hyInProof_2, L2Filtration.IsOpposite Ξ hyInProof_2 ∧ L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 b ∧ ∀ y, IsFixedByStabilizer V y → L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y) : radius (projFixedByStabilizer Z x) ≤ radius b := by
  obtain ⟨arithmeticRoth, g, rfl, hArithmeticRothAddGt⟩ := InjInjectivePadicValNatData.addGt_11 he ind
  have hKeep := (distLeTendsto hArithmeticRothAddGt hx).2
  have hMonoIdentity_41 := (distLeTendsto hArithmeticRothAddGt (InjInjectivePadicValNatData.submoduleMatrixGt (ha.mono (DependsOnIndATheory.submoduleInjective_2 Z _)) (hb.mono (DependsOnIndATheory.submoduleInjective Z _)))).2
  rw [projectionToBaseCongrMatrixEq ind (DependsOnIndATheory.submoduleInjectiveSubmodule Z) hN ha hb, InjInjectivePadicValNatData.vIdentity_5 hb] at hMonoIdentity_41
  have d3 := IsDenseEqvTheory_2.powBoundInProof_89 (Ξ := Ξ) hKeep hMonoIdentity_41 fun N => by
    obtain ⟨hyInProof_2, submoduleMatrix_218, hKeepTop, keep⟩ := topInProof _ (indepGt_16 hArithmeticRothAddGt N)
    refine ⟨Ξ, hyInProof_2, submoduleMatrix_218, fun i hi => ⟨?_, ?_⟩, le_rfl⟩
    · rw [isometrySmulLipschitzWithEq, hb _ (hArithmeticRothAddGt.keep i)]
      refine (LevelLift.evalIffSmul submoduleMatrix_218).box _ (keep _ ?_) _ hKeepTop
      exact (hArithmeticRothAddGt.move i ▸ ha.smul (g i)).mono fun _ _ e => congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [IsAsymptotic, ← powerSeriesCoeff_13 _ (hArithmeticRothAddGt.keep i), IsDenseEqvTheory_2.smulCommRootEq]
      exact isOpenMemTarget
  exact (pow_le_pow_iff_left₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) d3)
end BlockCopies

section Top
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {j : ℕ} {L : MixedSampleSpace → ZMod (p ^ (j + 1))}

theorem indepZMod_3 (hL : IsUniformLocal L) : Indep (digitAt p j ∘ L) (lowDigits p j ∘ L) :=
  (IndepIsDenseTheory.indepZMod hL (s := {j}) (t := Finset.range j) (by simp) (Finset.range_subset_range.2 j.le_succ)
    (by simp)).mono (IndepIsDenseTheory.zMod_134 (by simp))
    (IndepIsDenseTheory.zMod_46 fun _ _ e => (IndepIsDenseTheory.polynomialIdentityIffZMod j.le_succ).2 fun l hl => e l (Finset.mem_range.2 hl))

theorem polynomialIdentityZMod_2 (L : MixedSampleSpace → ZMod (p ^ (j + 1))) : IsDeterminedBy L (pairVariables (lowDigits p j ∘ L) (digitAt p j ∘ L)) :=
  fun _ _ e => IndepIsDenseTheory.xEqY_10 fun i hi => by
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with lt | rfl
    · exact (IndepIsDenseTheory.polynomialIdentityIffZMod j.le_succ).1 (congrArg Prod.fst e) i lt
    · exact congrArg Prod.snd e

theorem submoduleMatrixPolynomialIdentity_2 (hL : IsUniformLocal L) : IsFixedByStabilizer (lowDigits p j ∘ L) (truncEntropySum W (j + 1) L) :=
  (submoduleMatrixIsClosed _).1.spanInProof fun i hi => (submoduleMatrix_3 (hL.1.comp _)).mono fun ω ω' e => by
    have le := Finset.mem_range_succ_iff.1 hi
    rw [Function.comp_apply, Function.comp_apply, ← polynomialIdentityIdentity_5 le j.le_succ, ← polynomialIdentityIdentity_5 le j.le_succ (L ω')]
    exact congrArg _ e

variable [W.IsDense] {γ : ℕ → ℝ → ℝ≥0}

theorem addEqIndicatorIdentity (hγ : ∀ i, IsBoundedWeight p (γ i)) (hL : IsUniformLocal L) :
    digitFiltration D (j + 1) γ L = D.weightedFiltration (γ j) (digitAt p j ∘ L) ⊞₂ digitFiltration D j γ (lowDigits p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (IndepIsDenseTheory.zModGt hL)
  rw [digitFiltration, IndepIsDenseTheory.spanIdentity_22 flat fun i hi => mem _ ⟨i, hi⟩ (hγ i), boxMidIdentityEq]
  refine congrArg _ (LevelLift.spanIdentity fun i hi => congrArg _ (funext fun ω => ?_))
  exact (zModIdentity_7 (Finset.mem_range.1 hi) j.le_succ _).symm

theorem lamEqFinrankIdentity (hγ : ∀ i, IsBoundedWeight p (γ i)) (hL : IsUniformLocal L) {Θ : Type} (V : MixedSampleSpace → Θ)
    (hV : Indep V (lowDigits p j ∘ L)) : ∃ hyInProof_2, L2Filtration.IsOpposite (truncEntropySum W (j + 1) L) hyInProof_2 ∧
      L2Filtration.PairingsCancelOnSteps (truncEntropySum W (j + 1) L) hyInProof_2 (digitFiltration D j γ (lowDigits p j ∘ L)) ∧ ∀ y, IsFixedByStabilizer V y → L2Filtration.PairingsCancelOnSteps (truncEntropySum W (j + 1) L) hyInProof_2 y := by
  obtain ⟨e, he, ind⟩ := isRatLeSqrt (ZMod p) (hV.2.1.evalEqZero hV.1)
  obtain ⟨g, move, keep⟩ := DependsOnIndATheory.algebraicNumbersEqConj (IndepIsDenseTheory.zMod_17 hL j.lt_succ_self) he (indepZMod_3 hL) (DependsOnIndATheory.indepInProof_14 ind)
  have hL' := hL.locInProof g
  have low : lowDigits p j ∘ moveVar g L = lowDigits p j ∘ L := keep
  have top : digitAt p j ∘ moveVar g L = e := move
  have hIndepEqInd : Indep (moveVar g L) V := (ind.elimInProof hV.symm).1.mono
    (fun _ _ e => polynomialIdentityZMod_2 (moveVar g L) _ _ (by rw [low, top]; exact congrArg Prod.swap e)) fun _ _ e => e
  obtain ⟨B, hB, off⟩ := hL'.rangeIdentity hIndepEqInd
  obtain ⟨topInProof, -, -, comapBound, hSubmoduleMatrixTop⟩ := matrixSpanRange (D := D) hL' hB
  have statement_eq_proof_type : truncEntropySum W (j + 1) (moveVar g L) = truncEntropySum W (j + 1) L := by
    rw [← eqvMatrix _ g L hL, submoduleMatrixPolynomialIdentity_2 hL g keep]
  rw [statement_eq_proof_type] at topInProof comapBound hSubmoduleMatrixTop
  refine ⟨_, topInProof, ?_, fun y hy => hSubmoduleMatrixTop y (hy.existsMvPolynomialAeval off)⟩
  have up : digitFiltration D j γ (lowDigits p j ∘ moveVar g L) = _ := spanRangeIdentity_5 j.le_succ hγ hL'
  rw [← low, up]
  refine comapBound _ fun i => ?_
  split_ifs
  exacts [hγ i, IsBoundedWeight.const 0]

theorem polynomialIdentityBound_2 (hγ : ∀ i, IsBoundedWeight p (γ i)) (hL : IsUniformLocal L) {x : W.M.F} (hx : IsFixedByStabilizer L x)
    (isOpenMemTarget : IsAsymptotic (truncEntropySum W (j + 1) L) x (digitFiltration D (j + 1) γ L)) :
    radius (projFixedByStabilizer (lowDigits p j ∘ L) x) ≤ radius (digitFiltration D j γ (lowDigits p j ∘ L)) := by
  have top := IndepIsDenseTheory.zMod_17 hL j.lt_succ_self
  rw [addEqIndicatorIdentity hγ hL] at isOpenMemTarget
  exact distLeMulNNRealLe top (indepZMod_3 hL) (submoduleMatrixPolynomialIdentity_2 hL) (hx.mono (polynomialIdentityZMod_2 L)) ((D.eqvRefl (hγ j)).isCentered _ top)
    ((D.eqv _ (hγ j)).aevalEqU top) ((spanRange_5 hγ).eqv.aevalEqU (hL.comp (polynomialIdentityZMod j.le_succ))) isOpenMemTarget
    (lamEqFinrankIdentity hγ hL)
end Top

end ArithmeticProofFramework.PrimePowerModules.TripleIndATheory
