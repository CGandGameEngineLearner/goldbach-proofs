module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.ComapSubmodule

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.MeasurableSetIciMeasureRealComplTheory
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [CompleteRankLattice L]

theorem memLpInProof_3 (C : MeasurableSpaceMeasureFinCellData Ω L) {g : Ω → ℝ} (hg : Measurable g) {x : L2Filtration L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a) : MemLp g 2 C.ν := by
  have law : x.rankMeasure = C.ν.map g := L2Filtration.measureExtOfIciEq x fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, ← h]
    exact (C.hCellEqReal _ (hg measurableSet_Ici)).symm
  exact (law ▸ L2Filtration.memLpInProof x : MemLp (fun a : ℝ => a) 2 (C.ν.map g)).comp_of_map hg.aemeasurable

theorem fEqSubMembership (C : MeasurableSpaceMeasureFinCellData Ω L) {g : Ω → ℝ} (hg : Measurable g) {x x' : L2Filtration L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f : Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.subMembership f = x ∧ C.subMembership (-f) = x' := by
  have mem := memLpInProof_3 C hg fun a => (h a).1
  refine ⟨mem.toLp g, mem.coeFn_toLp, L2Filtration.ext (funext fun a => ?_), L2Filtration.ext (funext fun a => ?_)⟩
  · exact (C.subMembershipEqCell _ hg mem.coeFn_toLp a).trans (h a).1
  · exact (C.subMembershipEqCell _ hg.neg ((Lp.coeFn_neg _).trans mem.coeFn_toLp.neg) a).trans (h a).2

end ArithmeticProofFramework.MeasurableSetIciMeasureRealComplTheory
