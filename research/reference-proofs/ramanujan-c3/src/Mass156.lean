import Slices156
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
def slice (a : Lattice r) : E := ∑ q ∈ C.cells H a, C.amp q • C.axis q

theorem slice_norm {a : Lattice r} (hf : (C.points H a).Finite) (hs : C.stable H a)
    (hm : C.μ H ≠ ∞) : ‖C.slice H a‖^2 = C.μ.real H := by
  let f := fun q => (C.proj a) ⁻¹' {q}
  have hd : Set.PairwiseDisjoint (↑(C.cells H a)) f := by
    intro p _ q _ hp
    exact Set.disjoint_left.mpr fun _ h₁ h₂ => hp ((show _ = p from h₁).symm.trans h₂)
  have eq : (⋃ q ∈ C.cells H a, f q) = (H : Set N) := by
    ext g
    simp only [mem_iUnion]
    constructor
    · rintro ⟨q,hq,he⟩
      obtain ⟨ht,hh⟩ := (C.cell_iff H hf hs q).mp hq
      have e := C.section_eq q
      rw [ht] at e
      exact hs _ g (e.trans (show C.proj a g = q from he).symm) hh
    · intro hg
      refine ⟨C.proj a g,?_,rfl⟩
      rw [cells,dite_eq_left hf,Set.Finite.mem_toFinset]
      exact ⟨g,hg,rfl⟩
  have hfin : ∀ q ∈ C.cells H a, C.μ (f q) ≠ ∞ := by
    intro q hq
    apply ne_of_lt
    refine lt_of_le_of_lt (measure_mono ?_) (lt_top_iff_ne_top.mpr hm)
    rw [← eq]
    exact subset_iUnion₂_of_subset q hq (Subset.rfl)
  have ho : Orthogonal (C.cells H a) (fun q => C.amp q • C.axis q) := by
    intro p _ q _ hp
    rw [inner_smul_left,inner_smul_right,C.orth _ _ hp,mul_zero,mul_zero]
  unfold slice
  rw [parseval ho,← eq,measureReal_biUnion_finset hd (fun q _ => C.meas a q) hfin]
  apply Finset.sum_congr rfl
  intro q hq
  rw [norm_smul,C.unit,mul_one];exact (C.fiber a q ((C.cell_iff H hf hs q).mp hq).1).symm

#print axioms slice_norm
