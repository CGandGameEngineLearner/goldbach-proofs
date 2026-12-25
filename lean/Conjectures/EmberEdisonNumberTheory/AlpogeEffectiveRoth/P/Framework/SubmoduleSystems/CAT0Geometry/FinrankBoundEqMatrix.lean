module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.ShiftConst
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.DistBound

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

section Icc
variable {b a : L} [hba : Fact (b ≤ a)]

theorem subIdentity_149 (T : Icc b a) (U : L) : val (T ⊓ isLocalRingResidueField b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have h₁ : T.1 ⊓ (U ⊓ a ⊔ b) = b ⊔ T.1 ⊓ U := by
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ T.2.1, inf_assoc, inf_eq_right.2 T.2.2, inf_comm]
  have h₂ := RealValuedLattice.val_sup_add_val_inf b (T.1 ⊓ U)
  rw [← inf_assoc, inf_eq_left.2 T.2.1] at h₂
  change val (T.1 ⊓ (U ⊓ a ⊔ b)) - val b = _
  rw [h₁]
  linarith

theorem matrixIdentity_684 (T : Icc b a) (x : L2Filtration L) : conePairing (ofLatticeElement T) (finrankBound b a x) = conePairing (ofLatticeElement T.1) x - conePairing (ofLatticeElement b) x := by
  simp only [stepIdentity_3]
  rw [← integral_sub (integrableGtStep _ x) (integrableGtStep _ x)]
  refine integral_congr_ae (.of_forall fun c => ?_)
  have h := subIdentity_149 T (x.step c)
  have h' := CompleteRankLattice.subIdentity_19 T
  dsimp only
  rw [show (finrankBound b a x).step c = isLocalRingResidueField b a (x.step c) from rfl]
  split_ifs <;> linarith

theorem finrankBoundEqMatrix (x : L2Filtration L) : (finrankBound b a x).firstMoment = conePairing (ofLatticeElement a) x - conePairing (ofLatticeElement b) x := by
  rw [← topIdentity_3, matrixIdentity_684]
  rfl

variable {x x' : L2Filtration L}

end Icc

end ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
