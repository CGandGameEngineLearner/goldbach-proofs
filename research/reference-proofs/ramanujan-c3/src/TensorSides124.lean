import ScalarAgreement123
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration TensorProduct
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def sideL : End ℂ V →ₐ[ℂ] End ℂ (V ⊗[ℂ] V) where
  toFun A := TensorProduct.map A 1
  map_zero' := by ext x y; simp
  map_one' := by ext x y; simp
  map_add' A B := by ext x y; simp [add_tmul]
  map_mul' A B := by ext x y; simp
  commutes' c := by ext x y; simp [Algebra.algebraMap_eq_smul_one,smul_tmul]
def sideR : End ℂ V →ₐ[ℂ] End ℂ (V ⊗[ℂ] V) where
  toFun A := TensorProduct.map 1 A
  map_zero' := by ext x y; simp
  map_one' := by ext x y; simp
  map_add' A B := by ext x y; simp [tmul_add]
  map_mul' A B := by ext x y; simp
  commutes' c := by ext x y; simp [Algebra.algebraMap_eq_smul_one]
theorem side_mul (A B : End ℂ V) : sideL A * sideR B = TensorProduct.map A B := by
  ext x y
  simp [sideL,sideR]
theorem sides_commute (A B : End ℂ V) : Commute (sideL A) (sideR B) := by
  change sideL A * sideR B = sideR B * sideL A
  ext x y
  simp [sideL,sideR]
#print axioms sides_commute
