import RawInvariants124
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration TensorProduct
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem tensor_unip (u : End ℂ V) (hu : IsNilpotent (u-1)) :
    IsNilpotent (TensorProduct.map u u - 1) := by
  have L : IsNilpotent (sideL u - 1) := by simpa using hu.map (sideL (V := V))
  have R : IsNilpotent (sideR u - 1) := by simpa using hu.map (sideR (V := V))
  have h : Commute (sideL u - 1) (sideR u) :=
    (sides_commute u u).sub_left (Commute.one_left _)
  rw [← side_mul,show sideL u * sideR u - 1 = (sideL u - 1) * sideR u + (sideR u - 1) by
    rw [sub_mul,one_mul,sub_add_sub_cancel]]
  exact (h.mul_left (Commute.refl _)).sub_right (Commute.one_right _) |>.isNilpotent_add
    (h.isNilpotent_mul_right L) R

theorem square_mul (A B : End ℂ V) :
    TensorProduct.map (A*B) (A*B) = TensorProduct.map A A * TensorProduct.map B B := by
  ext x y
  simp

theorem square_commute {A B : End ℂ V} (h : Commute A B) :
    Commute (TensorProduct.map A A) (TensorProduct.map B B) :=
  (square_mul A B).symm.trans (by rw [h.eq,square_mul])

#print axioms tensor_unip
#print axioms square_commute
