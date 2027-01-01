import Points180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section

variable {E K : Type} [Field E] [NormedField K]

attribute [local instance] Slice.field Slice.finite

structure Family (E K : Type) [Field E] [NormedField K] where
  I : Type
  base : I
  level : I → Slice E K
  common : ∀ i j, ∃ m, Nonempty ((level i).Above (level m)) ∧
    Nonempty ((level j).Above (level m))

namespace Family
variable [IsAlgClosed K] [IsUltrametricDist K] (F : Family E K)

abbrev Space := (F.level F.base).Point

omit [IsAlgClosed K] in
theorem common_locus (i : F.I) : (F.level F.base).locus = (F.level i).locus := by
  obtain ⟨m,⟨u⟩,⟨v⟩⟩ := F.common F.base i
  exact (Slice.same u).trans (Slice.same v).symm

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
