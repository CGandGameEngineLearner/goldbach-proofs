import Enlarge181
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section

variable {E K : Type} [Field E] [NormedField K]

attribute [local instance] Slice.field Slice.finite

variable {C : Type} [Field C] {c : C →+* E} {j : C →+* K}
namespace Framed
variable (D L : Framed c j)
structure Point where
  hom : E →+* K
  mem : hom ∈ D.points

instance : TopologicalSpace D.Point :=
  TopologicalSpace.induced (fun p : D.Point => (p.hom : E → K)) inferInstance

theorem continuous_read (x : E) : Continuous (fun p : D.Point => p.hom x) :=
  (continuous_apply x).comp (continuous_induced_dom (f := fun p : D.Point => (p.hom : E → K)))

def stage [IsAlgClosed K] (h : D.points = L.points) : Stage D.Point L.k K where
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
    rw [← L.image,← h]
    ext g
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p.hom,p.mem,rfl⟩
    rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,hp⟩,rfl⟩
#print axioms stage

end Framed
structure AbsoluteFamily (c : C →+* E) (j : C →+* K) where
  I : Type
  base : I
  level : I → Framed c j
  common : ∀ i j, ∃ m, Nonempty ((level i).Above (level m)) ∧
    Nonempty ((level j).Above (level m))

namespace AbsoluteFamily
variable [IsAlgClosed K] [IsUltrametricDist K] (F : AbsoluteFamily c j)

abbrev Space := (F.level F.base).Point

omit [IsAlgClosed K] in
theorem common_locus (i : F.I) : (F.level F.base).points = (F.level i).points := by
  obtain ⟨m,⟨u⟩,⟨v⟩⟩ := F.common F.base i
  exact (Framed.same u).trans (Framed.same v).symm

def system : System F.Space K where
  I := F.I
  nonempty := ⟨F.base⟩
  k i := (F.level i).k
  field i := (F.level i).field
  finite i := (F.level i).finite
  layer i := (F.level F.base).stage (F.level i) (F.common_locus i)
  common := by
    intro i j
    obtain ⟨m,hi,hj⟩ := F.common i j
    refine ⟨m,fun r hr => ?_⟩
    have h : Nonempty ((F.level r).Above (F.level m)) := by
      rcases hr with rfl | rfl
      · exact hi
      exact hj
    obtain ⟨A⟩ := h
    refine ⟨A.φ,fun y => ?_⟩
    change y.hom.comp (F.level r).emb = (y.hom.comp (F.level m).emb).comp A.φ
    rw [RingHom.comp_assoc,A.factor]

variable [CompleteSpace K]
theorem no_split (f : BoundedContinuousFunction F.Space K)
    (hf : f ∈ F.system.completed) (he : IsIdempotentElem f) :
    f = 0 ∨ f = 1 := F.system.trivial f hf he
#print axioms no_split
