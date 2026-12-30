import Specialize144
namespace ResearchSupport.Defs.Ramanujan.C3.Specialization
open GroupModel Matrix
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ}
  {A : Subalgebra K L} (f : A →ₐ[K] K)

open Matrix.GeneralLinearGroup

abbrev up (A : Subalgebra K L) := Matrix.GeneralLinearGroup.map (n := Fin n) A.val.toRingHom

theorem up_inj : Function.Injective (up (n := n) A) := by
  intro x y h
  apply Units.ext
  apply Matrix.ext; intro i j
  exact Subtype.ext (congrArg (fun g => g.val i j) h)

theorem lift_matrix (x : GLPoints n L) (hx : ∀ i, entriesInv x i ∈ A) :
    ∃ u : Matrix.GeneralLinearGroup (Fin n) A, up A u = x := by
  let a : Matrix (Fin n) (Fin n) A := fun i j => ⟨x.val i j,hx (true,i,j)⟩
  let b : Matrix (Fin n) (Fin n) A := fun i j => ⟨(x⁻¹).val i j,hx (false,i,j)⟩
  let e : Matrix (Fin n) (Fin n) A →+* Matrix (Fin n) (Fin n) L := A.val.toRingHom.mapMatrix
  have he : Function.Injective e := by
    intro c d h
    apply Matrix.ext; intro i j
    exact Subtype.ext (congrArg (fun g => g i j) h)
  have hab : a*b = 1 := by
    apply he
    rw [map_mul,map_one]
    exact x.val_inv
  have hba : b*a = 1 := by
    apply he
    rw [map_mul,map_one]
    exact x.inv_val
  exact ⟨⟨a,b,hab,hba⟩,Units.ext rfl⟩

#print axioms lift_matrix
#print axioms up_inj
