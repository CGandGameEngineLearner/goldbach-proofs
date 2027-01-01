import Chamber166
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

variable {W : Type} [Group W] (P : WeylAction r W)

namespace Chamber
variable {A P} {C : A.Chamber P}

variable {R : A.Gauge} (H : C.Highest R)

theorem Highest.at_rep (a : Lattice r) (z : A.Z) :
    H.high (C.rep a z) = R.level a z := by
  let w := C.choose (C.lift a z)
  apply le_antisymm
  · rw [← H.lead,rep,H.weyl,H.torus,Gauge.level]
    exact add_le_add (R.le_top _ _) le_rfl
  · obtain ⟨i,hi⟩ := R.top_witness a
    have h := H.le a z ((H.perm w).symm i)
    have e : C.rep a z = C.move w (C.lift a z) := rfl
    rw [e,H.weyl,Equiv.apply_symm_apply,H.torus] at h
    rw [Gauge.level,hi]
    exact h
#print axioms Highest.at_rep
