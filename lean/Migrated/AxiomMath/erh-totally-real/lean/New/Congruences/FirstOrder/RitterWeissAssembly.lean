import New.Congruences.FirstOrder.RitterWeissInduction
import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# Assembly of the local Ritter–Weiss complexes

In DKSW (61), the local complexes with nonzero degree-one term form a finite
product. All other local factors map to the global coefficients in degree
zero. This file assembles these two kinds of factors and computes the image
of the local cycles and the cokernel of the local differential.
-/

noncomputable section

namespace New.OddPart.RitterWeiss

open LinearMap
variable {R : Type*} [Ring R] {J : Type*} [Fintype J] {L B : J → Type*}
  [∀ j, AddCommGroup (L j)] [∀ j, Module R (L j)]
  [∀ j, AddCommGroup (B j)] [∀ j, Module R (B j)]
  {V E U : Type*} [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]
  [AddCommGroup U] [Module R U] (d : V →ₗ[R] E)
  (l : ∀ j, L j →ₗ[R] B j) (a : ∀ j, L j →ₗ[R] V) (b : ∀ j, B j →ₗ[R] E)
  (h : ∀ j x, b j (l j x) = d (a j x)) (u : U →ₗ[R] ker d)

/-- The product of the local differentials, including the zero differential
on the remaining local units. -/
def productDifferential : U × (∀ j, L j) →ₗ[R] (∀ j, B j) :=
  (LinearMap.pi fun j ↦ l j ∘ₗ proj j) ∘ₗ snd R U (∀ j, L j)

/-- Sum of the local comparison maps. -/
def sumLocal {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, Module R (A j)]
    {W : Type*} [AddCommGroup W] [Module R W] (v : ∀ j, A j →ₗ[R] W) :
    (∀ j, A j) →ₗ[R] W := ∑ j, v j ∘ₗ proj j

theorem sumLocal_apply {A : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, Module R (A j)]
    {W : Type*} [AddCommGroup W] [Module R W] (v : ∀ j, A j →ₗ[R] W) (x : ∀ j, A j) :
    sumLocal v x = ∑ j, v j (x j) := by simp [sumLocal]

/-- The local-to-global square with the full product of local factors. -/
def assemble : TateSquare R (U × (∀ j, L j)) (∀ j, B j) V E where
  loc := productDifferential l
  glob := d
  v := ((ker d).subtype ∘ₗ u).coprod (sumLocal a)
  b := sumLocal b
  comm x := by
    change sumLocal b (fun j ↦ l j (x.2 j)) = d ((u x.1).val + sumLocal a x.2)
    simp only [sumLocal_apply, map_add, map_sum, h, show d (u x.1).val = 0 from (u x.1).property,
      zero_add]

variable {U' : Type*} [AddCommGroup U'] [Module R U'] (u' : U' →ₗ[R] ker d)

private theorem assemble_boundary_le (hu : range u ≤ range u') :
    range (boundary (assemble d l a b h u)) ≤ range (boundary (assemble d l a b h u')) := by
  rintro _ ⟨⟨x, y⟩, rfl⟩
  obtain ⟨x', hx'⟩ := hu (LinearMap.mem_range_self u x)
  refine ⟨(x', y), Subtype.ext (Prod.ext rfl ?_)⟩
  change (u' x').val + sumLocal a y = (u x).val + sumLocal a y
  rw [hx']

/-- Degree-one cone cohomology depends on the image of the residual map.
The equivalence preserves the class of each compatible pair. -/
def nablaEquivOfResidualRange (hu : range u = range u') :
    Nabla (assemble d l a b h u) ≃ₗ[R] Nabla (assemble d l a b h u') :=
  Submodule.quotEquivOfEq _ _ (le_antisymm (assemble_boundary_le d l a b h u u' hu.le)
    (assemble_boundary_le d l a b h u' u hu.ge))

/-- Local cycles evaluated in the global coefficient module. -/
def coefficientAt (j : J) : ker (l j) →ₗ[R] ker d :=
  ((a j).comp (ker (l j)).subtype).codRestrict _ fun x ↦ by
    change d (a j x.val) = 0
    rw [← h, show l j x.val = 0 from x.property, map_zero]

theorem assemble_onKernels_range :
    range (onKernels (assemble d l a b h u)) =
    range u ⊔ ⨆ j, range (coefficientAt d l a b h j) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    let y (j : J) : ker (l j) := ⟨x.val.2 j, congrFun x.property j⟩
    have heq : onKernels (assemble d l a b h u) x =
        u x.val.1 + ∑ j, coefficientAt d l a b h j (y j) := by
      apply Subtype.ext
      change (u x.val.1).val + sumLocal a x.val.2 = _
      simp [sumLocal_apply, coefficientAt, y]
    rw [heq]
    change u x.val.1 + ∑ j, coefficientAt d l a b h j (y j) ∈
      (range u ⊔ ⨆ j, range (coefficientAt d l a b h j) : Submodule R (ker d))
    apply Submodule.add_mem
    · exact Submodule.mem_sup_left ⟨_, rfl⟩
    · apply Submodule.mem_sup_right
      apply Submodule.sum_mem
      exact fun j _ ↦ (le_iSup (fun j ↦ range (coefficientAt d l a b h j)) j : _ ≤ _) ⟨_, rfl⟩
  · apply sup_le
    · rintro _ ⟨z, rfl⟩
      refine ⟨⟨(z, 0), ?_⟩, ?_⟩
      · ext j
        exact map_zero (l j)
      · apply Subtype.ext
        change (u z).val + sumLocal a 0 = _
        simp
    · apply iSup_le
      intro j
      rintro _ ⟨z, rfl⟩
      refine ⟨⟨(0, Pi.single j z.val), ?_⟩, ?_⟩
      · funext i
        change l i (Pi.single j z.val i) = 0
        by_cases hi : i = j
        · subst i
          simp
        · simp [Pi.single_eq_of_ne hi]
      · apply Subtype.ext
        change (u 0).val + sumLocal a (Pi.single j z.val) = a j z.val
        rw [sumLocal_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hi
          simp [Pi.single_eq_of_ne hi]
        · simp

/-- Quotienting the product by its differential retains exactly the individual
local degree-one cohomology groups. -/
def localPlaceQuotient :
    ((∀ j, B j) ⧸ range (productDifferential (U := U) l)) ≃ₗ[R]
      (∀ j, B j ⧸ range (l j)) := by
  let π := LinearMap.pi fun j ↦ (range (l j)).mkQ ∘ₗ proj j
  have hπ : Function.Surjective π := by
    intro y
    choose x hx using fun j ↦ (range (l j)).mkQ_surjective (y j)
    exact ⟨x, funext hx⟩
  have hker : range (productDifferential (U := U) l) = ker π := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      funext j
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x.2 j, rfl⟩
    · intro hy
      have hi (j : J) : y j ∈ range (l j) := (Submodule.Quotient.mk_eq_zero _).1 (congrFun hy j)
      choose x hx using hi
      exact ⟨(0, x), funext hx⟩
  exact (Submodule.quotEquivOfEq _ _ hker).trans (π.quotKerEquivOfSurjective hπ)

end New.OddPart.RitterWeiss
