import Flat156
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
def packet (D : Finset (Lattice r)) := ∑ a ∈ D, C.slice H a

theorem read_packet {D : Finset (Lattice r)} (h : C.Fits H D) (q : Q) :
    C.read (C.packet H D) q =
      if C.ht q ∈ D ∧ C.rep q ∈ H then C.amp q else 0 := by
  rw [packet,map_sum,Finset.sum_apply]
  have he : ∀ a ∈ D, C.read (C.slice H a) q =
      if C.ht q = a then (if C.rep q ∈ H then C.amp q else 0) else 0 := by
    intro a ha
    simp only [C.read_slice,(C.cell_iff H (h a ha).1 (h a ha).2 q)]
    simp only [ite_and]
  rw [Finset.sum_congr rfl he]
  simp [ite_and]

def step (u : Lattice r) (b : Lattice r → N) (q : Q) :=
  C.proj (C.ht q + u) (C.rep q * b (C.ht q))

theorem move_iff (m : ℕ) (u a : Lattice r) :
    a ∈ moveCube r m u ↔ a + u ∈ cube r m := by
  rw [moveCube,Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · intro hx
    exact ⟨_,hx,add_sub_cancel_right _ _⟩

#print axioms read_packet
#print axioms move_iff
