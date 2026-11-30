import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Basic.Real.Basic

/-! # The real degree-zero place lattice

Deleting one coordinate gives coordinates on degree-zero divisors integrally.
The deleted entry is recovered from the sum. Thus scalar extension to the
reals reads every coordinate of the original divisor with its original weight. -/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open LinearMap
open scoped TensorProduct Classical

variable (ι : Type) [Fintype ι]

/-- The sum of the coefficients of an integral place divisor. -/
abbrev placeAugmentation := Finsupp.lsum ℤ (fun _ : ι ↦ (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

variable {ι} (v₀ : ι)

/-- Restore the omitted coordinate by imposing sum zero. -/
private def fill (R : Type) [CommRing R] (y : {v // v ≠ v₀} → R) (v : ι) : R :=
  if h : v = v₀ then -∑ j, y j else y ⟨v,h⟩

private theorem sum_fill (R : Type) [CommRing R] (y : {v // v ≠ v₀} → R) :
    ∑ v, fill v₀ R y v = 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ v₀]
  have hs : (∑ v : {v // v ≠ v₀}, fill v₀ R y v.val) = ∑ v, y v :=
    Finset.sum_congr rfl fun v _ ↦ dite_eq_right v.property
  rw [hs, show fill v₀ R y v₀ = -∑ v, y v from dite_eq_left rfl, neg_add_cancel]

/-- Degree-zero functions agreeing away from one coordinate agree everywhere. -/
theorem eq_of_sum_of_rest {R : Type} [AddCommGroup R] {x y : ι → R}
    (hx : ∑ v, x v = 0) (hy : ∑ v, y v = 0) (h : ∀ v, v ≠ v₀ → x v = y v) : x = y := by
  funext v
  by_cases hv : v = v₀
  · subst v
    rw [Fintype.sum_eq_add_sum_subtype_ne _ v₀] at hx hy
    have he : (∑ v : {v // v ≠ v₀}, x v) = ∑ v : {v // v ≠ v₀}, y v :=
      Finset.sum_congr rfl (fun v _ ↦ h v v.property)
    rw [he] at hx
    exact add_right_cancel (hx.trans hy.symm)
  · exact h v hv

private theorem augmentation_apply (x : ι →₀ ℤ) : placeAugmentation ι x = ∑ i, x i := by
  change x.sum (fun _ n ↦ n) = _
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]

/-- Integral coordinates away from the chosen place. -/
def omitPlaceEquiv : ker (placeAugmentation ι) ≃ₗ[ℤ] ({v // v ≠ v₀} → ℤ) where
  toFun x v := x.val v
  invFun y := ⟨Finsupp.equivFunOnFinite.symm (fill v₀ ℤ y), by
    rw [mem_ker, augmentation_apply]
    exact sum_fill v₀ ℤ y⟩
  left_inv x := by
    apply Subtype.ext
    apply DFunLike.ext'
    change fill v₀ ℤ (fun v ↦ x.val v.val) = _
    apply eq_of_sum_of_rest v₀ (sum_fill v₀ ℤ _) ((augmentation_apply x.val).symm.trans x.property)
    intro v hv
    simp [fill, hv]
  right_inv y := by funext v; simp [fill, v.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Full real place coordinates of the integral degree-zero lattice. -/
def realPlaceValues : (ℝ ⊗[ℤ] ker (placeAugmentation ι)) →ₗ[ℝ] (ι → ℝ) :=
  let f : ker (placeAugmentation ι) →+ (ι → ℝ) :=
    { toFun x := fun v ↦ (x.val v : ℝ)
      map_add' x y := by ext; simp
      map_zero' := by ext; simp }
  f.toIntLinearMap.liftBaseChange ℝ

omit [Fintype ι] in
@[simp] theorem realPlaceValues_tmul (a : ℝ) (x : ker (placeAugmentation ι)) (v : ι) :
    realPlaceValues (a ⊗ₜ[ℤ] x) v = a * (x.val v : ℝ) := rfl

theorem sum_realPlaceValues (x : ℝ ⊗[ℤ] ker (placeAugmentation ι)) :
    ∑ v, realPlaceValues x v = 0 := by
  induction x with
  | tmul a x =>
    simp only [realPlaceValues_tmul, ← Finset.mul_sum, ← Int.cast_sum, ← augmentation_apply, show placeAugmentation ι x.val = 0 from x.property,
      Int.cast_zero, mul_zero]
  | add x y hx hy => simp [Finset.sum_add_distrib, hx, hy]

/-- The real coordinates after deletion are an isomorphism. -/
def realOmitPlaceEquiv : (ℝ ⊗[ℤ] ker (placeAugmentation ι)) ≃ₗ[ℝ] ({v // v ≠ v₀} → ℝ) :=
  (LinearEquiv.baseChange ℤ ℝ _ _ (omitPlaceEquiv v₀)).trans (TensorProduct.piScalarRight ℤ ℝ ℝ _)

theorem realOmitPlaceEquiv_apply (x : ℝ ⊗[ℤ] ker (placeAugmentation ι)) (v : {v // v ≠ v₀}) :
    realOmitPlaceEquiv v₀ x v = realPlaceValues x v.val := by
  induction x with
  | tmul a x =>
    change x.val v.val • a = a * (x.val v.val : ℝ)
    rw [zsmul_eq_mul, mul_comm]
  | add x y hx hy => simp [hx, hy]

include v₀ in
theorem realPlaceValues_injective : Function.Injective (@realPlaceValues ι) := by
  intro x y h
  apply (realOmitPlaceEquiv v₀).injective
  funext v
  rw [realOmitPlaceEquiv_apply, realOmitPlaceEquiv_apply, h]

end New.OddPart.RitterWeiss.Tate
