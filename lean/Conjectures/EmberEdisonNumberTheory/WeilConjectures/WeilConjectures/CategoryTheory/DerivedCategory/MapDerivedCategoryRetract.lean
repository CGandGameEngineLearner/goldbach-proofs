/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Direct summands of exact functors on derived categories

Let `F` be a direct summand of a finite family of exact functors `G i`, in the sense that there
are `a i : F ⟶ G i` and `b i : G i ⟶ F` with `∑ i, a i ≫ b i = 𝟙 F`. Then any property of
objects of `D(D)` stable under finite products and retracts which holds for all
`(G i).mapDerivedCategory.obj N` also holds for `F.mapDerivedCategory.obj N`.

## Main statements

- `CategoryTheory.Functor.prop_mapDerivedCategory_obj_of_sum_eq_id`: properties stable under
  finite products and retracts pass to direct summands of exact functors.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

/-- Let `F` be a direct summand of a finite family of exact functors `G i`, in the sense that
there are `a i : F ⟶ G i` and `b i : G i ⟶ F` with `∑ i, a i ≫ b i = 𝟙 F`. Then any property
of objects of the derived category which is closed under finite products and retracts and holds
for all `(G i).mapDerivedCategory.obj N` also holds for `F.mapDerivedCategory.obj N`. -/
theorem prop_mapDerivedCategory_obj_of_sum_eq_id {ι : Type*} [Fintype ι]
    (P : ObjectProperty (DerivedCategory D)) [P.IsClosedUnderFiniteProducts]
    [P.IsStableUnderRetracts] (F : C ⥤ D) (G : ι → C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [∀ i, (G i).Additive] [∀ i, PreservesFiniteLimits (G i)]
    [∀ i, PreservesFiniteColimits (G i)]
    (a : ∀ i, F ⟶ G i) (b : ∀ i, G i ⟶ F) (h : ∑ i, a i ≫ b i = 𝟙 F)
    (N : DerivedCategory C) (hN : ∀ i, P ((G i).mapDerivedCategory.obj N)) :
    P (F.mapDerivedCategory.obj N) := by
  have hsum : ∑ i, (a i).mapDerivedCategory.app N ≫ (b i).mapDerivedCategory.app N = 𝟙 _ := by
    rw [← NatTrans.id_app, ← NatTrans.mapDerivedCategory_id, ← h,
      NatTrans.mapDerivedCategory_sum, NatTrans.app_sum]
    simp [NatTrans.mapDerivedCategory_comp]
  refine P.prop_of_retract
    { i := Pi.lift fun i ↦ (a i).mapDerivedCategory.app N
      r := ∑ i, Pi.π _ i ≫ (b i).mapDerivedCategory.app N
      retract := ?_ } (P.prop_product hN)
  simpa [Preadditive.comp_sum] using hsum

end CategoryTheory.Functor
