module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.MassRep
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.InrBoundEqStep
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.ClosedSubPurePureData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

namespace PowerInvariantGaussianModel
variable (Z : PowerInvariantGaussianModel)

structure LocalImpl (ℓ : ℕ) where
  R : ClosedSubUZeroData PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ)
  act : R.T.Action (renamingGroup MixedAlphabetIndex)
  hActEqMove : ∀ (g : renamingGroup MixedAlphabetIndex) x, x.IsFinitelySupportedFiltration → act.app g (R.U x) = R.U (x.move g.1)
  grpOverPrimes_2 : ClosedSubPurePureData Z.M R.T
  hGrpOverIdentity_3 : ∀ x b, x.IsFinitelySupportedFiltration → grpOverPrimes_2.grpOver ((Z.F x).step b) = R.mvPolynomialEqLam x b

theorem rangeIdentity_114 : Set.range (subInProof_62 PartitionPath.IsFinitelySupportedFiltration Z.F) = subInProof_65 PartitionPath.IsFinitelySupportedFiltration Z.F := by
  ext U
  exact ⟨fun ⟨p, h⟩ => ⟨p.1.1, p.2, p.1.2, h.symm⟩, fun ⟨x, a, hx, h⟩ => ⟨(⟨x, hx⟩, a), h.symm⟩⟩

theorem powerSeriesEqMvPolynomial {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.LocalImpl ℓ) := by
  have hf := Z.model.letIBGt hℓ
  obtain ⟨R⟩ := uZero aevalIffImpMap Z.model hf
  obtain ⟨a, ha⟩ := R.subEqApp aevalIffImpMap hf.bGt
  have hp := Z.hxModel hℓ R
  obtain ⟨b, hb⟩ := existsAtomMapF Z.M Z.rep.mass R.T (subInProof_62 PartitionPath.IsFinitelySupportedFiltration Z.F) (fun p => R.mvPolynomialEqLam p.1.1 p.2)
    (fun ι _ => by rw [Z.rangeIdentity_114]; exact Z.gen ι)
    (fun p => (R.normIdentity_6 aevalIffImpMap hf.bGt hp p.1.2 p.2).1)
    ⟨(⟨_, aevalIffImpMap.zero⟩, 0), by
      change (Z.F PartitionPath.zero).step 0 = ⊤
      rw [Z.rep.zero]
      exact if_pos le_rfl, (R.aevalIffEqBot_2 aevalIffImpMap hf.bGt hp 0).trans (if_pos le_rfl)⟩
    fun v a => Z.inrBoundEqStep hℓ R v (fun i => (a i).1.1) (fun i => (a i).2) fun i => (a i).1.2
  exact ⟨⟨R, a, ha, b, fun x β hx => hb (⟨x, hx⟩, β)⟩⟩

namespace LocalImpl
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.LocalImpl ℓ)
include hℓ
theorem subgroupEquivProd : D.R.T.SubmoduleSystemSubCondition ℓ := D.R.subgroupEquivProd hℓ aevalIffImpMap Z.model
theorem actIdentity_2 (g : renamingGroup MixedAlphabetIndex) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.grpOverPrimes_2.grpOver S) = D.grpOverPrimes_2.grpOver ((Z.massRep.act.hom g).app ι S) := by
  refine D.grpOverPrimes_2.actIdentity_2 Z.rep.mass Z.massRep.act Z.massRep.rank_act D.act Z.gen ?_ g S
  rintro g _ ⟨x, b, hx, rfl⟩
  have e : (Z.massRep.act.hom g).app Unit ((Z.F x).step b) = (Z.F (x.move g.1)).step b :=
    Z.massRep.act_step_eq_step_move g x b hx
  refine Eq.trans ?_ (congrArg D.grpOverPrimes_2.grpOver e).symm
  rw [D.hGrpOverIdentity_3 x b hx, D.hGrpOverIdentity_3 _ b (hx.move g.2)]
  exact D.R.appEqMove aevalIffImpMap (Z.model.letIBGt hℓ).bGt (Z.hxModel hℓ D.R) D.act D.hActEqMove g hx b
end LocalImpl
end PowerInvariantGaussianModel

end ArithmeticProofFramework
