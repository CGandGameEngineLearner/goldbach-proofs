import New.Derivatives.Vacuum.AbelianPower
import New.Derivatives.Vacuum.YuanZhangProductHeight

/-!
# Powers and iterated products of group objects

The powers `New.powObj X n` (products nested on the right) and the iterated products
`New.Arakelov.iterProd X n` (nested on the left) of a group object are isomorphic by a
homomorphism, and an isomorphism of group objects that is a homomorphism induces one of the
iterated products.

## Main statements

* `New.isAdditive_lift`: the pair of two homomorphisms is a homomorphism.
* `New.isAdditive_inv`: the inverse of an isomorphism that is a homomorphism is a homomorphism.
* `New.exists_iterProd_congr`, `New.exists_powObj_iso_iterProd`.
-/

noncomputable section

namespace New

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

variable {S : Scheme.{0}}

section Additive

variable {T A B : Over S} [AddObj T] [AddObj A] [AddObj B]

/-- The pair of two homomorphisms is a homomorphism to the product. -/
lemma isAdditive_lift (f : T ⟶ A) (g : T ⟶ B) [IsAdditive f] [IsAdditive g] :
    IsAdditive (lift f g) := by
  refine isAdditive_of_universal (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, lift_fst, AddMonObj.add_comp, AddMonObj.add_comp, Category.assoc,
      Category.assoc, lift_fst]
  · rw [Category.assoc, lift_snd, AddMonObj.add_comp, AddMonObj.add_comp, Category.assoc,
      Category.assoc, lift_snd]

/-- The inverse of an isomorphism that is a homomorphism is a homomorphism. -/
lemma isAdditive_inv (e : A ≅ B) [IsAdditive e.hom] : IsAdditive e.inv := by
  refine isAdditive_of_universal ((cancel_mono e.hom).1 ?_)
  rw [Category.assoc, e.inv_hom_id, Category.comp_id, AddMonObj.add_comp, Category.assoc,
    Category.assoc, e.inv_hom_id, Category.comp_id, Category.comp_id]

/-- An isomorphism of group objects that is a homomorphism induces an isomorphism of the iterated
products, which is a homomorphism in both directions. -/
theorem exists_iterProd_congr (j : A ≅ B) [IsAdditive j.hom] (n : ℕ) :
    ∃ e : Arakelov.iterProd A n ≅ Arakelov.iterProd B n, IsAdditive e.hom ∧ IsAdditive e.inv := by
  have hj : IsAdditive j.inv := isAdditive_inv j
  induction n with
  | zero => exact ⟨j, inferInstanceAs (IsAdditive j.hom), hj⟩
  | succ n ih =>
    obtain ⟨e, he, he'⟩ := ih
    have h_hom : IsAdditive (lift (fst (Arakelov.iterProd A n) A ≫ e.hom)
        (snd (Arakelov.iterProd A n) A ≫ j.hom)) := isAdditive_lift _ _
    have h_inv : IsAdditive (lift (fst (Arakelov.iterProd B n) B ≫ e.inv)
        (snd (Arakelov.iterProd B n) B ≫ j.inv)) := isAdditive_lift _ _
    have h1 : lift (fst (Arakelov.iterProd A n) A ≫ e.hom) (snd (Arakelov.iterProd A n) A ≫ j.hom) ≫
        lift (fst (Arakelov.iterProd B n) B ≫ e.inv) (snd (Arakelov.iterProd B n) B ≫ j.inv) =
        𝟙 (Arakelov.iterProd A n ⊗ A) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, ← Category.assoc, lift_fst, Category.assoc, e.hom_inv_id,
          Category.comp_id, Category.id_comp]
      · rw [Category.assoc, lift_snd, ← Category.assoc, lift_snd, Category.assoc, j.hom_inv_id,
          Category.comp_id, Category.id_comp]
    have h2 : lift (fst (Arakelov.iterProd B n) B ≫ e.inv) (snd (Arakelov.iterProd B n) B ≫ j.inv) ≫
        lift (fst (Arakelov.iterProd A n) A ≫ e.hom) (snd (Arakelov.iterProd A n) A ≫ j.hom) =
        𝟙 (Arakelov.iterProd B n ⊗ B) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, ← Category.assoc, lift_fst, Category.assoc, e.inv_hom_id,
          Category.comp_id, Category.id_comp]
      · rw [Category.assoc, lift_snd, ← Category.assoc, lift_snd, Category.assoc, j.inv_hom_id,
          Category.comp_id, Category.id_comp]
    exact ⟨{ hom := lift (fst (Arakelov.iterProd A n) A ≫ e.hom)
               (snd (Arakelov.iterProd A n) A ≫ j.hom)
             inv := lift (fst (Arakelov.iterProd B n) B ≫ e.inv)
               (snd (Arakelov.iterProd B n) B ≫ j.inv)
             hom_inv_id := h1
             inv_hom_id := h2 }, h_hom, h_inv⟩

end Additive

/-- The power `X^(n+1)` and the iterated product of `n + 1` copies of an abelian scheme `X` are
isomorphic by a homomorphism. -/
theorem exists_powObj_iso_iterProd (X : Over S) [IsAbelianScheme X] (n : ℕ) :
    ∃ e : powObj X n ≅ Arakelov.iterProd X n, IsAdditive e.hom ∧ IsAdditive e.inv := by
  induction n with
  | zero => exact ⟨Iso.refl X, inferInstanceAs (IsAdditive (𝟙 X)), inferInstanceAs (IsAdditive (𝟙 X))⟩
  | succ n ih =>
    obtain ⟨e, he, he'⟩ := ih
    have h_hom : IsAdditive (lift (snd X (powObj X n) ≫ e.hom) (fst X (powObj X n))) :=
      isAdditive_lift _ _
    have h_inv : IsAdditive (lift (snd (Arakelov.iterProd X n) X)
        (fst (Arakelov.iterProd X n) X ≫ e.inv)) := isAdditive_lift _ _
    have h1 : lift (snd X (powObj X n) ≫ e.hom) (fst X (powObj X n)) ≫
        lift (snd (Arakelov.iterProd X n) X) (fst (Arakelov.iterProd X n) X ≫ e.inv) =
        𝟙 (X ⊗ powObj X n) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, lift_snd, Category.id_comp]
      · rw [Category.assoc, lift_snd, ← Category.assoc, lift_fst, Category.assoc, e.hom_inv_id,
          Category.comp_id, Category.id_comp]
    have h2 : lift (snd (Arakelov.iterProd X n) X) (fst (Arakelov.iterProd X n) X ≫ e.inv) ≫
        lift (snd X (powObj X n) ≫ e.hom) (fst X (powObj X n)) =
        𝟙 (Arakelov.iterProd X n ⊗ X) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, ← Category.assoc, lift_snd, Category.assoc, e.inv_hom_id,
          Category.comp_id, Category.id_comp]
      · rw [Category.assoc, lift_snd, lift_fst, Category.id_comp]
    exact ⟨{ hom := lift (snd X (powObj X n) ≫ e.hom) (fst X (powObj X n))
             inv := lift (snd (Arakelov.iterProd X n) X) (fst (Arakelov.iterProd X n) X ≫ e.inv)
             hom_inv_id := h1
             inv_hom_id := h2 }, h_hom, h_inv⟩

end New
