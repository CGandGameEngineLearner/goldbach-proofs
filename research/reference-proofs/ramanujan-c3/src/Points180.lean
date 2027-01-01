import Same180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section

variable {E K : Type} [Field E] [NormedField K]

attribute [local instance] Slice.field Slice.finite
namespace Slice
variable (D L : Slice E K)

structure Point where
  hom : E →+* K
  mem : hom ∈ D.locus

instance : TopologicalSpace D.Point :=
  TopologicalSpace.induced (fun p : D.Point => (p.hom : E → K)) inferInstance

theorem continuous_read (x : E) : Continuous (fun p : D.Point => p.hom x) :=
  (continuous_apply x).comp (continuous_induced_dom (f := fun p : D.Point => (p.hom : E → K)))

def stage [IsAlgClosed K] (h : D.locus = L.locus) : Stage D.Point L.k K where
  j := L.j
  a := L.a
  b := L.b
  pos := L.pos
  lt := L.lt
  ordered := L.ordered
  left := L.left
  right := L.right
  g p := p.hom.comp L.emb
  cont x := D.continuous_read (L.emb x)
  range := by
    rw [← L.restriction,← h]
    ext g
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p.hom,p.mem,rfl⟩
    rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,hp⟩,rfl⟩
#print axioms stage
