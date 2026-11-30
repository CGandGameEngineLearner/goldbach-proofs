import New.Congruences.FirstOrder.RitterWeissAuxiliaryPlaces
import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# The lower comparison kernel after adjoining auxiliary places

A section of the old comparison subtracts the image of the auxiliary
coordinate. This exhibits the enlarged lower kernel as the product of
the old lower kernel and the quotient of the auxiliary term by its units.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.AuxiliaryPlaces

open LinearMap

private def kerCoprodEquiv {R M V N : Type} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (g : V →ₗ[R] N) (s : N →ₗ[R] M) (hs : Function.RightInverse s f) :
    ker (f.coprod g) ≃ₗ[R] (ker f × V) where
  toFun x := (⟨x.val.1 + s (g x.val.2), by
    change f (x.val.1 + s (g x.val.2)) = 0
    rw [map_add, hs]
    exact x.property⟩, x.val.2)
  invFun x := ⟨(x.1.val - s (g x.2), x.2), by
    change f (x.1.val - s (g x.2)) + g x.2 = 0
    rw [map_sub, hs, sub_add_cancel]
    exact x.1.property⟩
  left_inv x := Subtype.ext (Prod.ext (add_sub_cancel_right _ _) rfl)
  right_inv x := Prod.ext (Subtype.ext (sub_add_cancel _ _)) rfl
  map_add' x y := by
    refine Prod.ext ?_ (by rfl)
    apply Subtype.ext
    change x.val.1 + y.val.1 + s (g (x.val.2 + y.val.2)) = (x.val.1 + s (g x.val.2)) + (y.val.1 + s (g y.val.2))
    rw [map_add, map_add]
    abel
  map_smul' r x := by
    refine Prod.ext ?_ (by rfl)
    apply Subtype.ext
    change r • x.val.1 + s (g (r • x.val.2)) = r • (x.val.1 + s (g x.val.2))
    rw [map_smul, map_smul, smul_add]

variable {R L₀ L₁ G₀ G₁ V T : Type} [Ring R]
  [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup G₀] [Module R G₀] [AddCommGroup G₁] [Module R G₁]
  [AddCommGroup V] [Module R V] [AddCommGroup T] [Module R T]
  (P : TateSquare R L₀ L₁ G₀ G₁) (a : V →ₗ[R] G₀) (e : T →ₗ[R] V)
  (he : Function.Injective e) (j : T →ₗ[R] L₀) (hz : ∀ x, P.loc (j x) = 0)
  (hj : ∀ x, a (e x) = P.v (j x))

/-- Compute the enlarged integral lower kernel from the actual auxiliary unit inclusion. -/
def lowerKernelEquiv (s : G₁ →ₗ[R] L₁) (hs : Function.RightInverse s P.b) :
    ker (squareOfUnits P a e he j hz hj).b ≃ₗ[R] (ker P.b × (V ⧸ range e)) := by
  let Q := squareOfUnits P a e he j hz hj
  let g : (V ⧸ range e) →ₗ[R] G₁ := Q.b ∘ₗ inr R L₁ (V ⧸ range e)
  have h : Q.b = P.b.coprod g := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    simp [g, Q, square]
  change ker Q.b ≃ₗ[R] _
  rw [h]
  exact kerCoprodEquiv P.b g s hs

/-- For a product of injected local units, take the quotient coordinatewise. -/
def quotientLocalTerms {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] {U V : ι → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module A (U i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)] (u : ∀ i, U i →ₗ[A] V i) :
    ((∀ i, V i) ⧸ range (LinearMap.piMap u)) ≃ₗ[A] ∀ i, V i ⧸ range (u i) := by
  have hr : range (LinearMap.piMap u) = Submodule.pi Set.univ (fun i ↦ range (u i)) :=
    SetLike.ext' (Set.range_piMap (fun i ↦ (u i : U i → V i)))
  exact (Submodule.quotEquivOfEq _ _ hr).trans (Submodule.quotientPi (R := A) (fun i ↦ range (u i)))

end New.OddPart.RitterWeiss.AuxiliaryPlaces
