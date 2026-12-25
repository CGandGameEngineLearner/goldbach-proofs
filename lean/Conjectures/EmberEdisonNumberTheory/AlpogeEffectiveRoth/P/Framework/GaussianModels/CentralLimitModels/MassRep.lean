module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.PowEqMatrix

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

theorem differentialEqAevalAeval : HasGaussianChainLaw PartitionPath.IsFinitelySupportedFiltration Z.F := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  obtain ⟨p', q', r', h⟩ := Z.normal x x' hx hx'
  obtain ⟨left, prod, right⟩ := L2Filtration.powEqMatrix_3 (L := Z.M.Sub Unit) h
  have norm : ∀ {y : PartitionPath MixedAlphabetIndex}, y.IsFiltrationOn I → radius (Z.F y) ^ 2 = PartitionPath.entropyProfilePairing I y y := fun hy => by
    rw [(Z.rep.addEqRange aevalIffImpMap Z.model ⟨I, hy⟩).2, hy.normEqValuationBound]
  rw [conePairing, Z.rep.distEqValuationBound aevalIffImpMap Z.model hx hx' hc, PartitionPath.valuationBoundIdentity_2 hc.1 hc.2.1, norm hc.1,
    norm hc.2.1] at prod
  rw [h]
  exact lawLinearCombinationEq (by rw [← left, norm hc.1, hp]) (by linarith) (by rw [← right, norm hc.2.1, hr]) a b
theorem existsSubalgebraAlgebraicIndependent {m : ℕ} (c : BlockCopies m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ)
    (x : κ → Fin m → PartitionPath MixedAlphabetIndex) (a : κ → ℝ) (h : ∀ i j, (x i j).IsFiltrationOn (c.I j)) :
    FiniteMassSubmoduleSystem.rank (M := Z.M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) ((Z.F (c.pow (x i))).step (a i))) =
      FiniteMassSubmoduleSystem.rank (M := Z.M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i)
        ((Z.F (PartitionPath.listSum (List.ofFn (x i)))).step (a i))) := by
  let X : Option κ → Fin m → PartitionPath MixedAlphabetIndex := fun o => o.elim (fun _ => .zero) x
  have on : ∀ o j, (X o j).IsFiltrationOn (c.I j) := fun o j => by
    cases o
    exacts [PartitionPath.aevalIff_6, h _ j]
  rw [← FiniteMassSubmoduleSystem.submoduleSystemIdentity_7, ← FiniteMassSubmoduleSystem.submoduleSystemIdentity_7]
  refine Z.rep.submoduleSystemSub_14 aevalIffImpMap Z.model (fun o => PartitionPath.listSum (List.ofFn (X o)))
    (fun o => c.pow (X o)) (fun o => (c.ofFnInProof (on o)).2) (fun o => (c.ofFnInProof (on o)).1)
    ⟨none, c.aevalIffIdentity_4.2, c.aevalIffIdentity_4.1⟩ (fun o => ?_)
    (fun w s β hw => Z.powerInvariant_J c w (fun i => X (s i)) β hw fun i => on (s i)) v some a
  rw [← (c.ofFnInProof (on o)).2.normIff_4, ← (c.ofFnInProof (on o)).1.normIff_4, c.normEqOfFn (on o)]

def massRep : GaussianGeometry ℚ where
  M := Z.M
  mass := Z.rep.mass
  F := Z.F
  act := (Z.rep.subEqApp aevalIffImpMap Z.model Z.gen).choose
  rank_act := (Z.rep.subEqApp aevalIffImpMap Z.model Z.gen).choose_spec.1
  act_step_eq_step_move g x a h := (Z.rep.subEqApp aevalIffImpMap Z.model Z.gen).choose_spec.2 g x a h
  chain := Z.differentialEqAevalAeval
  normal := Z.normal
  scale _ _ hξ hx := Z.rep.evalIffEqScaleRoots aevalIffImpMap Z.model hx hξ
  add := Z.add
  lift := Z.lift
  dist_lift := Z.dist_lift
  power := Z.existsSubalgebraAlgebraicIndependent

end PowerInvariantGaussianModel

end ArithmeticProofFramework
