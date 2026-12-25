module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.Local
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.InfMemTerm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.BotLtStep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.PiecewiseReplicateCol
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.Isomorphic
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

namespace PowerInvariantGaussianModel

private theorem starIdentityEqNatAbs (Z : PowerInvariantGaussianModel) {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (β β' : ℝ) :
    Z.J (FilteredColumnSystem.starIdentity x β x' β') = ((Z.F x).shift β ⊔ (Z.F x').shift β').firstMoment := by
  have units : GaussianRealCondition (FilteredColumnSystem.starIdentity x β x' β').v := (FilteredColumnSystem.starIdentityIsAdmissible hx hx' β β').2
  rw [← Z.rep.deg _ (FilteredColumnSystem.starIdentityIsAdmissible hx hx' β β'), diteEqLeftOfFintypeGt, stepIdentityEq_2 Z.rep.mass units]
  refine congrArg _ (L2Filtration.ext (funext fun b => ?_))
  rw [stepIdentity_14, submoduleSystemIdentity_5, SubmoduleSystem.Sub.scalarColumnImageIdentity_4]
  exact congrArg₂ _ (SubmoduleSystem.Sub.submoduleSystemEqU _) (SubmoduleSystem.Sub.submoduleSystemEqU _)

namespace LocalImpl
variable {Z : PowerInvariantGaussianModel} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.LocalImpl ℓ)
include hℓ

private theorem modelInProof_18 {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) : D.grpOverPrimes_2.RangeStepCondition_3 (Z.F x) (D.R.U x) := by
  simpa only [ClosedSubPurePureData.RangeStepCondition_3, D.hGrpOverIdentity_3 x _ hx] using
    D.R.rangeGt_4 aevalIffImpMap (Z.model.letIBGt hℓ).bGt (Z.hxModel hℓ D.R) hx

private theorem integralIdentityEqNatAbs {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (β β' : ℝ) :
    D.R.T.toLatticeSystem.logIndex (D.R.T.scale (-β) (D.R.U x) ⊔ D.R.T.scale (-β') (D.R.U x')) =
      ((Z.F x).shift β ⊔ (Z.F x').shift β').firstMoment := by
  rw [← Z.starIdentityEqNatAbs hx hx', Z.model.columnFunctionalAxioms.starIdentityEqAdd hx hx', ← Z.withLpIdentity hℓ D.R hx hx',
    ← (Z.model.letIBGt hℓ).bGt.starIdentityEqAdd hx hx', ← D.R.value _ (FilteredColumnSystem.starIdentityIsAdmissible hx hx' β β'), SubmoduleSystem.Sub.scalarColumnImageIdentity_4]
  exact congrArg _ (congrArg₂ _ (SubmoduleSystem.Sub.submoduleSystemEqU _).symm (SubmoduleSystem.Sub.submoduleSystemEqU _).symm)

private theorem stepBoundInProof_43 {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (b b' t : ℝ) :
    D.grpOverPrimes_2.grpOver ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.subInProof_76 x b t ⊔ D.R.subInProof_76 x' b' t := by
  have pos := Real.exp_pos t
  have plus : ∀ {y : PartitionPath MixedAlphabetIndex}, y.IsFinitelySupportedFiltration → (y.dilate (Real.exp t)).IsFinitelySupportedFiltration := fun hy => aevalIffImpMap.scale hy pos
  have step : ∀ {y : PartitionPath MixedAlphabetIndex}, y.IsFinitelySupportedFiltration → ∀ a,
      ((Z.F (y.dilate (Real.exp t))).shift (-(Real.exp t * a))).step 0 = (Z.F y).step a := fun {y} hy a => by
    have ne : (⟨Real.exp t, pos.le⟩ : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 pos.ne'
    have scale : Z.F (y.dilate (Real.exp t)) = _ := Z.rep.evalIffEqScaleRoots aevalIffImpMap Z.model hy ne
    rw [L2Filtration.natAbsEqStep, scale, L2Filtration.stepBoundInProof ne, zero_sub, neg_neg]
    exact congrArg _ (mul_div_cancel_left₀ a pos.ne')
  have le := ((D.modelInProof_18 hℓ (plus hx)).natAbsInProof (-(Real.exp t * b))).stepBoundInProof_15 Z.rep.mass
    ((D.modelInProof_18 hℓ (plus hx')).natAbsInProof (-(Real.exp t * b'))) (D.integralIdentityEqNatAbs hℓ (plus hx) (plus hx') _ _).ge
  rwa [step hx, step hx', neg_neg, neg_neg, inf_comm _ D.R.T.o, inf_comm _ D.R.T.o] at le

private theorem atTopGt_5 {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (b φ : ℝ) :
    D.R.T.toMeasuredSubmoduleSystem.CondSuccCondition atTop (D.R.subInProof_76 x b) fun _ => D.R.T.subInProof φ (D.R.mvPolynomialEqLam x b) := by
  refine (ClosedSubmoduleSystem.rangeGtRel (fun t => (D.R.T.C Unit).inf_mem ?_ (D.R.T.scale_mem_C _ _ (D.R.mem _ ?_)))
    (D.R.antitoneInProof_6 aevalIffImpMap (Z.model.letIBGt hℓ).bGt (Z.hxModel hℓ D.R) hx b)).2 φ
  · exact D.R.U_zero ▸ D.R.mem _ aevalIffImpMap.zero
  · exact aevalIffImpMap.scale hx (Real.exp_pos t)

theorem stepIdentity_28 {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (b b' : ℝ) :
    D.grpOverPrimes_2.grpOver ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.grpOverPrimes_2.grpOver ((Z.F x).step b) ⊔ D.grpOverPrimes_2.grpOver ((Z.F x').step b') := by
  have mem : ∀ S : Z.M.Sub Unit, D.grpOverPrimes_2.grpOver S ∈ D.R.T.C Unit := fun S => (D.grpOverPrimes_2.pure S).1.1
  refine le_antisymm (ClosedSubmoduleSystem.sBound (mem _) ((D.R.T.C _).sup_mem (mem _) (mem _)) fun φ => ?_)
    (D.grpOverPrimes_2.grpOver.mono.le_map_sup _ _)
  rw [D.hGrpOverIdentity_3 x b hx, D.hGrpOverIdentity_3 x' b' hx', ClosedSubmoduleSystem.subInProof, sup_sup_distrib_right]
  exact D.R.T.toCompleteMeasuredSubmoduleSystem.eRealLeDeg (((D.atTopGt_5 hℓ hx b φ).submoduleEqTop (D.atTopGt_5 hℓ hx' b' φ)).mono
    (.of_forall (D.stepBoundInProof_43 hℓ hx hx' b b')) (.of_forall fun _ => le_rfl))

theorem submoduleSystemIdentity_18 {m : ℕ} (c : BlockCopies m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → PartitionPath MixedAlphabetIndex) (a : κ → ℝ) (h : ∀ i j, (x i j).IsFiltrationOn (c.I j)) :
    D.R.T.localRank (SubmoduleSystem.Sub.isUnitGtElim v fun i => D.R.mvPolynomialEqLam (c.pow (x i)) (a i)) =
      D.R.T.localRank (SubmoduleSystem.Sub.isUnitGtElim v fun i => D.R.mvPolynomialEqLam (PartitionPath.listSum (List.ofFn (x i))) (a i)) := by
  have key := D.R.submoduleSystemIdentity_9 aevalIffImpMap (Z.model.letIBGt hℓ).bGt (Z.hxModel hℓ D.R)
    (infinitePlaceInProof := {y : Fin m → PartitionPath MixedAlphabetIndex // ∀ j, (y j).IsFiltrationOn (c.I j)}) (fun y => PartitionPath.listSum (List.ofFn y.1))
    (fun y => c.pow y.1) (fun y => (c.ofFnInProof y.2).2) (fun y => (c.ofFnInProof y.2).1)
    ⟨⟨fun _ => PartitionPath.zero, fun _ => PartitionPath.aevalIff_6⟩, c.aevalIffIdentity_4.2, c.aevalIffIdentity_4.1⟩ 1 one_pos
    (fun v y ξ β hξ hvImpl => by
      simpa only [one_mul, (c.evalIffIdentity_9 (hξ _) _).1, (c.evalIffIdentity_9 (hξ _) _).2] using
        Z.powerInvariant_prime ℓ hℓ c v (fun i j => ((y i).1 j).dilate (ξ i)) β hvImpl fun i j => ((y i).2 j).evalIff (hξ i))
    v (fun i => ⟨x i, h i⟩) a zero_le_one
  simp only [one_mul] at key
  exact key
end LocalImpl
end PowerInvariantGaussianModel

end ArithmeticProofFramework
