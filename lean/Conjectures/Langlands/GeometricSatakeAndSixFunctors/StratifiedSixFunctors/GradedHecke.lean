import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedRealization
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Finite weight sums on a discrete additive group. The multiplication is
convolution before evaluation at a character. -/


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory
open scoped Classical MonoidalCategory
open Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open scoped LFInfra.StratifiedSixFunctors.Graded

namespace Graded
variable {k Λ H : Type} [Field k] [AddCommGroup Λ] [Monoid H]

abbrev Hecke (k Λ : Type) [Field k] [AddCommGroup Λ] := AddMonoidAlgebra k Λ

def delta (k : Type) [Field k] (a : Λ) : Hecke k Λ :=
  AddMonoidAlgebra.single a 1

theorem delta_zero : delta k (0 : Λ) = 1 := rfl

theorem delta_add (a b : Λ) : delta k (a+b) = delta k a * delta k b := by
  rw [delta, delta, delta, AddMonoidAlgebra.single_mul_single, one_mul]

def point (k : Type) [Field k] (a : Λ) : Heart k Λ :=
  heart (line k (0,a)) (fun _ => rfl)

def traceFn (A : Heart k Λ) : Hecke k Λ :=
  ∑ i : A.obj.I, delta k (A.obj.wt i).2

theorem trace_point (a : Λ) : traceFn (point k a) = delta k a := by
  change (∑ _ : Unit, delta k a) = _
  exact Fintype.sum_unique _

theorem trace_unit : traceFn (𝟙_ (Heart k Λ)) = 1 := by
  change (∑ _ : Unit, delta k (0 : Λ)) = _
  rw [Fintype.sum_unique, delta_zero]

theorem trace_conv (A B : Heart k Λ) : traceFn (A ⊗ B) = traceFn A * traceFn B := by
  change (∑ i : A.obj.I × B.obj.I, delta k ((A.obj.wt i.1).2 + (B.obj.wt i.2).2)) = _
  simp only [Fintype.sum_prod_type, delta_add, traceFn, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

namespace Pairing
variable (p : Pairing k Λ H)

def evaluate (g : H) : Hecke k Λ →ₐ[k] k :=
  AddMonoidAlgebra.lift k k Λ
    { toFun := fun a => p.χ a.toAdd g
      map_one' := p.unit g
      map_mul' := fun a b => p.mul a.toAdd b.toAdd g }

@[simp] theorem integral (g : H) (a : Λ) :
    p.evaluate g (delta k a) = p.χ a g := by
  rw [evaluate, delta, AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- The matrix of the action is diagonal in the chosen homogeneous basis. -/
theorem read (g : H) (A : Heart k Λ) :
    p.evaluate g (traceFn A) = (p.onHeart.obj A).character g := by
  let X := A.obj
  change _ = LinearMap.trace k X.V (Eigen.act p.value X g)
  rw [LinearMap.trace_eq_matrix_trace _ X.b, Matrix.trace, traceFn, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral, Matrix.diag_apply, LinearMap.toMatrix_apply, Eigen.act_b]
  simp [value, X]

theorem fusion (g : H) (A B : Heart k Λ) :
    (p.onHeart.obj (A ⊗ B)).character g =
      (p.onHeart.obj A).character g * (p.onHeart.obj B).character g := by
  rw [← p.read, ← p.read, ← p.read, trace_conv, map_mul]

theorem unit_character (g : H) : (p.onHeart.obj (𝟙_ (Heart k Λ))).character g = 1 := by
  rw [← p.read, trace_unit, map_one]

end Pairing
end Graded
end LFInfra.StratifiedSixFunctors
end
