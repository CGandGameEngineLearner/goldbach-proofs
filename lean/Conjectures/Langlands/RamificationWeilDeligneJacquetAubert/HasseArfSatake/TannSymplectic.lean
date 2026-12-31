
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.TannVolume
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The symplectic generator

We prove alternation even in characteristic two, and use the matrix of a
pulled-back form to identify the stabilizer with Mathlib's symplectic group.
-/


noncomputable section

namespace LanglandsGaloisGeo.HasseArfSatake.Tannaka

universe u v


open scoped TensorProduct
open Word

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]

/-- Every preserved bilinear form supplies a contraction arrow. -/
theorem invariant_bilinear (P : (V ≃ₗ[K] V) → Prop) (a : (mixed P).Aut)
    (B : LinearMap.BilinForm K V) (hB : ∀ g, P g → ∀ x y, B (g x) (g y) = B x y)
    (x y : V) : B (eval P a x) (eval P a y) = B x y := by
  have h : ∀ g, P g → ∀ z : V ⊗[K] V,
      TensorProduct.lift B (TensorProduct.congr g g z) = TensorProduct.lift B z := by
    intro g hg z
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | tmul u v =>
      rw [TensorProduct.congr_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      exact hB g hg u v
  have e : TensorProduct.lift B (TensorProduct.congr (eval P a) (eval P a) (x ⊗ₜ[K] y)) =
      TensorProduct.lift B (x ⊗ₜ[K] y) :=
    invariant P a (w := tens gen gen) (TensorProduct.lift B) h (x ⊗ₜ[K] y)
  rw [TensorProduct.congr_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul] at e
  exact e

variable (K) (n : ℕ)

/-- Coordinates indexed by two Lagrangian halves. -/
def pairing : LinearMap.BilinForm K ((Fin n ⊕ Fin n) → K) :=
  (Matrix.J (Fin n) K).toBilin'

theorem pairing_nondegenerate : (pairing K n).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
    (Matrix.isUnit_det_J _ _).ne_zero

theorem pairing_alt : (pairing K n).IsAlt := by
  intro x
  rw [pairing, Matrix.toBilin'_apply]
  simp [Fintype.sum_sum_type, Matrix.J, Matrix.one_apply, ite_mul, mul_ite, mul_comm]

def symp (g : ((Fin n ⊕ Fin n) → K) ≃ₗ[K] ((Fin n ⊕ Fin n) → K)) : Prop :=
  ∀ x y, pairing K n (g x) (g y) = pairing K n x y

/-- The vector and matrix stabilizers coincide. -/
theorem symp_iff (g : ((Fin n ⊕ Fin n) → K) ≃ₗ[K] ((Fin n ⊕ Fin n) → K)) :
    symp K n g ↔ LinearMap.toMatrix' g.toLinearMap ∈ Matrix.symplecticGroup (Fin n) K := by
  have h : symp K n g ↔
      (pairing K n).comp g.toLinearMap g.toLinearMap = pairing K n :=
    ⟨fun h => LinearMap.BilinForm.ext h, fun e x y =>
      congrArg (fun B : LinearMap.BilinForm K ((Fin n ⊕ Fin n) → K) => B x y) e⟩
  rw [h, ← LinearMap.BilinForm.toMatrix'.injective.eq_iff,
    LinearMap.BilinForm.toMatrix'_comp, pairing, LinearMap.BilinForm.toMatrix'_toBilin',
    SymplecticGroup.mem_iff']

def spFiber := mixed (symp K n)

theorem eval_symp (a : (spFiber K n).Aut) : symp K n (eval (symp K n) a) :=
  invariant_bilinear (symp K n) a (pairing K n) (fun _ h => h)

def sympMatrix (g : Matrix.symplecticGroup (Fin n) K) :
    Matrix.GeneralLinearGroup (Fin n ⊕ Fin n) K :=
  Matrix.GeneralLinearGroup.mk'' g.val (SymplecticGroup.symplectic_det g.property)

/-- Reconstruction in all even dimensions. -/
def reconstructSp : (spFiber K n).Aut ≃* Matrix.symplecticGroup (Fin n) K where
  toFun a := ⟨LinearMap.toMatrix' (eval (symp K n) a).toLinearMap,
    (symp_iff K n _).mp (eval_symp K n a)⟩
  invFun g := extend (symp K n) (matrixAction K (sympMatrix K n g)) (by
    rw [symp_iff, matrixAction_toMatrix]
    exact g.property)
  left_inv a := by
    apply eval_injective (symp K n)
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.toMatrix'.injective
    rw [eval_extend, matrixAction_toMatrix]
    rfl
  right_inv g := by
    apply Subtype.ext
    exact matrixAction_toMatrix K (sympMatrix K n g)
  map_mul' a b := by
    apply Subtype.ext
    exact LinearMap.toMatrix'_comp (eval (symp K n) a).toLinearMap
      (eval (symp K n) b).toLinearMap

/-- A four-dimensional fibre with the contraction to the unit. -/
def reconstructSp₄ : (spFiber K 2).Aut ≃* Matrix.symplecticGroup (Fin 2) K :=
  reconstructSp K 2

end LanglandsGaloisGeo.HasseArfSatake.Tannaka
