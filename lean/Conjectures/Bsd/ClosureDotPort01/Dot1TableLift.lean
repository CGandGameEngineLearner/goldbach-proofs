import Mathlib.Algebra.Algebra.Subalgebra.Lattice
/- [NEED-PC1] Internal/ambient table generator adapters; Mathlib v4.36 pin fc4f59e577feb1a4956671bc04ac18aaaf8cd842. -/
namespace Dot1Sha.Table
variable {R B I : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
def columnLift (t : I → B) (i : I) : Algebra.adjoin R (Set.range t) :=
  ⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
theorem lifts_generate (t : I → B) :
    Algebra.adjoin R (Set.range (columnLift (R := R) t)) = ⊤ := by
  let A := Algebra.adjoin R (Set.range t)
  apply Subalgebra.map_injective (f := A.val) Subtype.val_injective
  have h : A.val '' Set.range (columnLift (R := R) t) = Set.range t := by
    ext b
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨columnLift (R := R) t i, ⟨i, rfl⟩, rfl⟩
  rw [AlgHom.map_adjoin, h, Algebra.map_top, Subalgebra.range_val]
theorem singleton_to_ambient (A : Subalgebra R B) (a : A)
    (h : Algebra.adjoin R ({a} : Set A) = ⊤) :
    Algebra.adjoin R ({(a : B)} : Set B) = A := by
  calc
    _ = (Algebra.adjoin R ({a} : Set A)).map A.val :=
      (AlgHom.map_adjoin_singleton A.val a).symm
    _ = (⊤ : Subalgebra R A).map A.val := congrArg (Subalgebra.map A.val) h
    _ = A := (Algebra.map_top A.val).trans A.range_val
end Dot1Sha.Table
