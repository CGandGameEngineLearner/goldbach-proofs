/-
Copyright (c) 2026 The Weil Conjectures contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Transporting counits along functors compatible with the units

Let `F ⊣ G` and `F' ⊣ G'` be adjunctions, with functors `N`, `M` and isomorphisms
`F ⋙ M ≅ N ⋙ F'`, `G ⋙ N ≅ M ⋙ G'` compatible with the units. Then `M` carries the counit of
`F ⊣ G` to that of `F' ⊣ G'` (`CategoryTheory.Adjunction.map_counit_app_of_unit_comp_eq`), and
adjoint transposes to adjoint transposes
(`CategoryTheory.Adjunction.map_homEquiv_symm_of_unit_comp_eq`).
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

namespace CategoryTheory.Adjunction

variable {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D']
  {F : C ⥤ D} {G : D ⥤ C} {F' : C' ⥤ D'} {G' : D' ⥤ C'}

/-- Given adjunctions `F ⊣ G` and `F' ⊣ G'`, functors `N : C ⥤ C'`, `M : D ⥤ D'` and
isomorphisms `e : F ⋙ M ≅ N ⋙ F'`, `a : G ⋙ N ≅ M ⋙ G'` compatible with the units, `M` of the
counit of `F ⊣ G` is `e`, followed by `F'` of `a` and the counit of `F' ⊣ G'`. -/
lemma map_counit_app_of_unit_comp_eq (adj : F ⊣ G) (adj' : F' ⊣ G') (N : C ⥤ C') (M : D ⥤ D')
    (e : F ⋙ M ≅ N ⋙ F') (a : G ⋙ N ≅ M ⋙ G')
    (hu : ∀ X, N.map (adj.unit.app X) ≫ a.hom.app (F.obj X) ≫
      G'.map (e.hom.app X) = adj'.unit.app (N.obj X)) (Y : D) :
    M.map (adj.counit.app Y) = e.hom.app (G.obj Y) ≫
      F'.map (a.hom.app Y) ≫ adj'.counit.app (M.obj Y) := by
  rw [← cancel_epi (e.inv.app (G.obj Y))]
  simp only [Iso.inv_hom_id_app_assoc]
  apply (adj'.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  conv_lhs => rw [← hu (G.obj Y)]
  simp only [Functor.map_comp, Category.assoc]
  rw [← G'.map_comp_assoc, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  have hn := a.hom.naturality (adj.counit.app Y)
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at hn
  erw [← hn]
  rw [← N.map_comp_assoc, adj.right_triangle_components]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  have hn' := adj'.unit.naturality (a.hom.app Y)
  dsimp only [Functor.comp_map, Functor.id_map] at hn'
  erw [← reassoc_of% hn', adj'.right_triangle_components, Category.comp_id]

/-- Under the hypotheses of `map_counit_app_of_unit_comp_eq`, `M` of the adjoint transpose of
`f : X ⟶ G Y` for `F ⊣ G` is `e`, followed by the adjoint transpose of `N f ≫ a` for
`F' ⊣ G'`. -/
lemma map_homEquiv_symm_of_unit_comp_eq (adj : F ⊣ G) (adj' : F' ⊣ G') (N : C ⥤ C')
    (M : D ⥤ D') (e : F ⋙ M ≅ N ⋙ F') (a : G ⋙ N ≅ M ⋙ G')
    (hu : ∀ X, N.map (adj.unit.app X) ≫ a.hom.app (F.obj X) ≫
      G'.map (e.hom.app X) = adj'.unit.app (N.obj X)) {X : C} {Y : D} (f : X ⟶ G.obj Y) :
    M.map ((adj.homEquiv X Y).symm f) =
      e.hom.app X ≫ (adj'.homEquiv (N.obj X) (M.obj Y)).symm (N.map f ≫ a.hom.app Y) := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp,
    map_counit_app_of_unit_comp_eq adj adj' N M e a hu, Functor.map_comp, Category.assoc]
  have hn := e.hom.naturality f
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  rw [reassoc_of% hn]

end CategoryTheory.Adjunction
