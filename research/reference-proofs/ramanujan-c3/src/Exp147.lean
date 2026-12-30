import Project147
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

open NormedSpace
abbrev V147 (m : ℕ) := Fin m → ℂ

def fromCLM : (V147 m →L[ℂ] V147 m) →ₐ[ℂ] Square m :=
  Matrix.toLinAlgEquiv'.symm.toAlgHom.comp
    ({ toFun := fun x => x.toLinearMap
       map_zero' := rfl
       map_one' := rfl
       map_add' := fun _ _ => rfl
       map_mul' := fun _ _ => rfl
       commutes' := fun _ => rfl } : (V147 m →L[ℂ] V147 m) →ₐ[ℂ] End ℂ (V147 m))

theorem exponential_closed (S : Subalgebra ℂ (Square m)) (X : Square m) (hx : X ∈ S)
    (z : ℂ) : (expMatrix X z).val ∈ S := by
  let R := S.comap (fromCLM (m := m))
  have he : toOp (lin X) ∈ R := by
    change Matrix.toLinAlgEquiv'.symm (Matrix.toLinAlgEquiv' X) ∈ S
    rwa [AlgEquiv.symm_apply_apply]
  have hc : IsClosed (R : Set (V147 m →L[ℂ] V147 m)) :=
    R.toSubmodule.isClosed_of_finiteDimensional
  have h := NormedSpace.exp_mem (R := ℂ) hc (R.smul_mem he z)
  have e : (expMatrix X z).val = fromCLM (exp (z • toOp (lin X))) := by
    apply Matrix.toLinAlgEquiv'.injective
    change lin (expMatrix X z).val = Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm (expLine (lin X) z))
    rw [exp_lin,AlgEquiv.apply_symm_apply]
  rw [e]
  exact h

#print axioms exponential_closed
