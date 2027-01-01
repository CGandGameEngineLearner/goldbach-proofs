import Mass156
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N] [MeasurableSpace N]

namespace Chart
variable (C : Chart r N Q E) (H : Subgroup N)
def Fits (D : Finset (Lattice r)) := ∀ a ∈ D, (C.points H a).Finite ∧ C.stable H a

theorem flat {D : Finset (Lattice r)} (h : C.Fits H D) (hm : C.μ H ≠ ∞) :
    Flat (C.slice H) D (C.μ.real H) := by
  refine ⟨?_,fun a ha => C.slice_norm H (h a ha).1 (h a ha).2 hm⟩
  intro a ha b hb hn
  unfold slice
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro p hp
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro q hq
  have e : p ≠ q := by
    rintro rfl
    exact hn (((C.cell_iff H (h a ha).1 (h a ha).2 p).mp hp).1.symm.trans
      ((C.cell_iff H (h b hb).1 (h b hb).2 p).mp hq).1)
  rw [inner_smul_left,inner_smul_right,C.orth p q e,mul_zero,mul_zero]

theorem read_slice (a : Lattice r) (q : Q) :
    C.read (C.slice H a) q = if q ∈ C.cells H a then C.amp q else 0 := by
  simp [slice,map_sum,Finset.sum_apply,C.at_axis]

#print axioms flat
#print axioms read_slice
