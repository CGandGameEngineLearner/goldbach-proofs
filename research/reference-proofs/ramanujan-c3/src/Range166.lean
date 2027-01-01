import Entries166
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {G : Type} [Group G] {F : Horosphere r N}

namespace Iw
variable (A : Iw F G)

attribute [local instance] Gauge.norm Gauge.ultra
namespace Gauge
variable {A : Iw F G} (R : A.Gauge)

def top (a : Lattice r) := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr
  (show Nonempty (Fin R.d) from ⟨⟨0,R.pos⟩⟩)) (fun i => R.wt i a)

theorem le_top (a : Lattice r) (i : Fin R.d) : R.wt i a ≤ R.top a :=
  Finset.le_sup' (fun j => R.wt j a) (Finset.mem_univ i)

theorem top_witness (a : Lattice r) : ∃ i, R.top a = R.wt i a := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup'
    (show (Finset.univ : Finset (Fin R.d)).Nonempty from ⟨⟨0,R.pos⟩,Finset.mem_univ _⟩)
    (fun i => R.wt i a)
  exact ⟨i,hi⟩

def width (a : Lattice r) := (R.top a + R.top (-a)).toNat

theorem width_int (a : Lattice r) : (R.width a : ℤ) = R.top a + R.top (-a) := by
  apply Int.toNat_of_nonneg
  let i : Fin R.d := ⟨0,R.pos⟩
  have h := R.le_top a i
  have e := R.le_top (-a) i
  rw [map_neg] at e
  omega

def level (a : Lattice r) (z : A.Z) := R.top a + (R.shift z).toAdd
#print axioms width_int
#print axioms top_witness
