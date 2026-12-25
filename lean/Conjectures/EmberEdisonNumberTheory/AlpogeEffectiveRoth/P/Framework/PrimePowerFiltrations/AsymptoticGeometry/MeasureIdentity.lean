module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.MeasureExtOfIciEq

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CastLEProdNonnegTheory
open RadialMetricAction L2Filtration
variable {L : Type*} [CompleteRankLattice L] {n n' x y : L2Filtration L}

theorem measureIdentity_31 (x y : L2Filtration L) : (x ⊓ y).rankMeasure = (jointRankMeasure x y).map fun p => min p.1 p.2 :=
  measureExtOfIciEq _ fun a => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, stepIdentity_11, ← jointRankMeasure_Ici_prod_Ici]
    congr 1
    ext p
    simp [Prod.le_def]

theorem maxEqNatAbs (x y : L2Filtration L) (r : ℝ) :
    ∫ p, max (p.2 - p.1 - r) 0 ∂jointRankMeasure x y = y.firstMoment - (x.shift r ⊓ y).firstMoment := by
  have int : Integrable (fun p : ℝ × ℝ => min (p.1 + r) p.2) (jointRankMeasure x y) :=
    ((integrableGt_2 x y).add (integrable_const r)).inf (integrableGtMeasure_2 x y)
  rw [measureIdentity_6 x y, firstMoment, measureIdentity_31, integral_map (by fun_prop) (by fun_prop), measureIdentity_19,
    integral_map (by fun_prop) (by fun_prop), ← integral_sub (integrableGtMeasure_2 x y) int]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem addIdentity_454 (h : IsOpposite n n') (hx : PairingsCancelOnSteps n n' x) (hy : PairingsCancelOnSteps n n' y) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)).firstMoment = (x ⊓ y).firstMoment + n.firstMoment := by
  refine le_antisymm ?_ ?_
  · have le : (x ⊞₂ n) ⊓ (y ⊞₂ n) ⊞₂ n' ≤ x ⊓ y :=
      le_inf ((boxInclusion inf_le_left le_rfl).trans_eq (h.xIdentity_4 hx))
        ((boxInclusion inf_le_right le_rfl).trans_eq (h.xIdentity_4 hy))
    have := cardBound_15 le
    rw [addIdentity, h.eNNRealLeBall] at this
    linarith
  · rw [← addIdentity]
    exact cardBound_15 (le_inf (boxInclusion inf_le_left le_rfl) (boxInclusion inf_le_right le_rfl))

theorem natAbsInProof_13 (hx : PairingsCancelOnSteps n n' x) (r : ℝ) : PairingsCancelOnSteps n n' (x.shift r) := fun a => hx (a - r)

theorem measureIdentity_24 (h : IsOpposite n n') (hx : PairingsCancelOnSteps n n' x) (hy : PairingsCancelOnSteps n n' y) :
    ((jointRankMeasure (x ⊞₂ n) (y ⊞₂ n)).map fun q => q.1 - q.2) = (jointRankMeasure x y).map fun q => q.1 - q.2 := by
  have int : ∀ u v : L2Filtration L, Integrable (fun t => t) ((jointRankMeasure u v).map fun q => q.1 - q.2) := fun u v =>
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 ((integrableGt_2 u v).sub (integrableGtMeasure_2 u v))
  have cut : ∀ (u v : L2Filtration L) (r : ℝ), ∫ t, max (t - r) 0 ∂((jointRankMeasure u v).map fun q => q.1 - q.2) =
      u.firstMoment - (v.shift r ⊓ u).firstMoment := fun u v r => by
    rw [← maxEqNatAbs, measureIdentity_8 v u, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    rfl
  refine IntegrableConstIsFiniteMeasureTheory.measureExtOfIciEq_2 (int _ _) (int _ _) fun r => ?_
  rw [cut, cut, ← natAbsIdentity_2, addIdentity_454 h (natAbsInProof_13 hy r) hx, addIdentity]
  ring

end ArithmeticProofFramework.ResidueGeometry.CastLEProdNonnegTheory
