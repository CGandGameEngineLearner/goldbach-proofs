/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.Data.Finset.Basic

/-!
# Biproducts with all but one summand zero

A biproduct whose summands are all zero is zero, and a morphism into a biproduct all of whose
summands but one are zero is an isomorphism as soon as its component in the remaining summand
is one.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

namespace CategoryTheory.Limits

universe w v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {J : Type w} {f : J → C}
  [HasBiproduct f]

/-- A biproduct of zero objects is zero. -/
lemma biproduct.isZero_of_forall_isZero (h : ∀ j, IsZero (f j)) : IsZero (⨁ f) :=
  (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j ↦ (h j).eq_of_tgt _ _)

/-- A morphism `biproduct.lift g : W ⟶ ⨁ f` into a biproduct all of whose summands but `f k`
are zero is an isomorphism if its component `g k` is one: its inverse is `π_k ≫ (g k)⁻¹`. -/
lemma biproduct.isIso_lift_of_isZero {W : C} (g : ∀ j, W ⟶ f j) (k : J) [IsIso (g k)]
    (h : ∀ j, j ≠ k → IsZero (f j)) : IsIso (biproduct.lift g) := by
  classical
  refine ⟨biproduct.π f k ≫ inv (g k), by simp, biproduct.hom_ext _ _ fun j ↦ ?_⟩
  by_cases hj : j = k
  · subst hj
    simp
  · exact (h j hj).eq_of_tgt _ _

section FiniteSupport

variable {D : Type*} [Category* D] [HasZeroMorphisms D] {β : Type*} (f : β → D) (s : Finset β)
  [DecidableEq β] [HasBiproduct fun b : s ↦ f b]

/-- A product whose factors vanish outside a finite set `s` is the biproduct of the factors
indexed by `s`. -/
@[simps]
noncomputable def piIsoBiproductOfIsZero [HasProduct f] (hf : ∀ b ∉ s, IsZero (f b)) :
    ∏ᶜ f ≅ ⨁ fun b : s ↦ f b where
  hom := biproduct.lift fun b ↦ Pi.π f b
  inv := Pi.lift fun b ↦ if h : b ∈ s then biproduct.π (fun b : s ↦ f b) ⟨b, h⟩ else 0
  hom_inv_id := by
    refine Pi.hom_ext _ _ fun b ↦ ?_
    rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
    split_ifs with h
    · exact biproduct.lift_π _ _
    · exact (hf b h).eq_of_tgt _ _
  inv_hom_id := by
    refine biproduct.hom_ext _ _ fun b ↦ ?_
    simp [b.2]

/-- A coproduct whose summands vanish outside a finite set `s` is the biproduct of the summands
indexed by `s`. -/
@[simps]
noncomputable def sigmaIsoBiproductOfIsZero [HasCoproduct f] (hf : ∀ b ∉ s, IsZero (f b)) :
    ∐ f ≅ ⨁ fun b : s ↦ f b where
  hom := Sigma.desc fun b ↦ if h : b ∈ s then biproduct.ι (fun b : s ↦ f b) ⟨b, h⟩ else 0
  inv := biproduct.desc fun b ↦ Sigma.ι f b
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun b ↦ ?_
    rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    split_ifs with h
    · exact biproduct.ι_desc _ _
    · exact (hf b h).eq_of_src _ _
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun b ↦ ?_
    simp [b.2]

end FiniteSupport

end CategoryTheory.Limits
