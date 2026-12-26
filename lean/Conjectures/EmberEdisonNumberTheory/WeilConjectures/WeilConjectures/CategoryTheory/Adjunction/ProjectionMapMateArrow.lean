/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.ProjectionMapMate
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Monoidal.TensorIso

/-!
# The right adjoint projection map transported along a square of adjunctions, as arrows

In the situation of `CategoryTheory.Adjunction.map_rightAdjointProjectionMap_comp_mateEquiv`
(adjunctions `F ⊣ G` and `F' ⊣ G'`, functors `N_D`, `N_C` with `α : N_D ⋙ F' ≅ F ⋙ N_C`, and
comparisons compatible with `α`), if the base change map `β`, the mate of `α`, is an isomorphism
at `M` and at `M ⊗ F L`, then `N_D` carries the projection map of `F ⊣ G` at `(M, L)` to the
projection map of `F' ⊣ G'` at `(N_C M, N_D L)` up to isomorphism of arrows.

## Main results

- `CategoryTheory.Adjunction.ComparisonCompatible.of_symm`: the compatibility condition
  `CategoryTheory.Adjunction.ComparisonCompatible` for monoidal categories, from the identity
  expressed with the inverse isomorphism `α.symm`, as produced by
  `CategoryTheory.Functor.map_leftDerivedTensorComparison_comp_eq_of_counit`.
- `CategoryTheory.Adjunction.arrowIsoRightAdjointProjectionMap`: the isomorphism of arrows
  between `N_D` of the projection map of `F ⊣ G` and the projection map of `F' ⊣ G'`.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

namespace CategoryTheory.Adjunction

open _root_.CategoryTheory.Functor MonoidalCategory

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']

section Monoidal

variable {_ : MonoidalCategory C} {_ : MonoidalCategory D} {_ : MonoidalCategory C'}
  {_ : MonoidalCategory D'}
  {F : D ⥤ C} {F' : D' ⥤ C'} {N_D : D ⥤ D'} {N_C : C ⥤ C'}

/-- The compatibility `CategoryTheory.Adjunction.ComparisonCompatible` of tensor comparisons
`φ`, `φ'` of `F`, `F'` and of tensor isomorphisms `m_C`, `m_D` of `N_C`, `N_D` with an
isomorphism `α : N_D ⋙ F' ≅ F ⋙ N_C` holds as soon as the composite
`F'(N_D(a ⊗ b)) ⟶ F'(N_D a ⊗ N_D b) ⟶ F'(N_D a) ⊗ F'(N_D b)` is the composite
`F'(N_D(a ⊗ b)) ≅ N_C(F(a ⊗ b)) ⟶ N_C(F a ⊗ F b) ⟶ N_C(F a) ⊗ N_C(F b) ≅ F'(N_D a) ⊗ F'(N_D b)`,
written with the inverse isomorphism `α.symm`. -/
lemma ComparisonCompatible.of_symm (α : N_D ⋙ F' ≅ F ⋙ N_C)
    (φ : (postcompose₂.obj F).obj (curriedTensor D) ⟶
      (((whiskeringLeft₂ C).obj F).obj F).obj (curriedTensor C))
    (φ' : (postcompose₂.obj F').obj (curriedTensor D') ⟶
      (((whiskeringLeft₂ C').obj F').obj F').obj (curriedTensor C'))
    (m_C : N_C.TensorIso) (m_D : N_D.TensorIso)
    (h : ∀ a b, F'.map ((m_D.hom.app a).app b) ≫ (φ'.app (N_D.obj a)).app (N_D.obj b) =
      α.symm.inv.app (a ⊗ b) ≫ N_C.map ((φ.app a).app b) ≫
        (m_C.hom.app (F.obj a)).app (F.obj b) ≫ (α.symm.hom.app a ⊗ₘ α.symm.hom.app b)) :
    ComparisonCompatible α φ φ' m_C m_D := by
  intro a b
  dsimp
  rw [← tensorHom_def, ← cancel_epi (α.hom.app (a ⊗ b)), Iso.hom_inv_id_app_assoc,
    reassoc_of% (h a b)]
  simp

end Monoidal

variable {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) {F' : D' ⥤ C'} {G' : C' ⥤ D'} (adj' : F' ⊣ G')
  {N_D : D ⥤ D'} {N_C : C ⥤ C'} {α : N_D ⋙ F' ≅ F ⋙ N_C}
  {T_C : C ⥤ C ⥤ C} {T_D : D ⥤ D ⥤ D} {T_C' : C' ⥤ C' ⥤ C'} {T_D' : D' ⥤ D' ⥤ D'}
  {φ : (postcompose₂.obj F).obj T_D ⟶ (((whiskeringLeft₂ C).obj F).obj F).obj T_C}
  {φ' : (postcompose₂.obj F').obj T_D' ⟶ (((whiskeringLeft₂ C').obj F').obj F').obj T_C'}
  {m_C : (postcompose₂.obj N_C).obj T_C ≅ (((whiskeringLeft₂ C').obj N_C).obj N_C).obj T_C'}
  {m_D : (postcompose₂.obj N_D).obj T_D ≅ (((whiskeringLeft₂ D').obj N_D).obj N_D).obj T_D'}

/-- If the base change map `β` (the mate of `α`) is an isomorphism at `M` and at `M ⊗ F L`, then
`N_D` carries the projection map `G M ⊗ L ⟶ G (M ⊗ F L)` of `adj` to the projection map
`G' (N_C M) ⊗ N_D L ⟶ G' (N_C M ⊗ F' (N_D L))` of `adj'`, as arrows: the isomorphisms are
`m_D` followed by `β ⊗ 1` on the sources and `β` followed by `G'(m_C ≫ 1 ⊗ α⁻¹)` on the
targets (`CategoryTheory.Adjunction.map_rightAdjointProjectionMap_comp_mateEquiv`). -/
noncomputable def arrowIsoRightAdjointProjectionMap (H : ComparisonCompatible α φ φ' m_C m_D)
    (M : C) (L : D) [IsIso ((mateEquiv adj adj' α.hom).app M)]
    [IsIso ((mateEquiv adj adj' α.hom).app ((T_C.obj M).obj (F.obj L)))] :
    Arrow.mk (N_D.map (((adj.rightAdjointProjectionMap φ).app M).app L)) ≅
      Arrow.mk (((adj'.rightAdjointProjectionMap φ').app (N_C.obj M)).app (N_D.obj L)) :=
  Arrow.isoMk ((m_D.app (G.obj M)).app L ≪≫
      (T_D'.mapIso (asIso ((mateEquiv adj adj' α.hom).app M))).app (N_D.obj L))
    (asIso ((mateEquiv adj adj' α.hom).app ((T_C.obj M).obj (F.obj L))) ≪≫
      G'.mapIso ((m_C.app M).app (F.obj L) ≪≫ (T_C'.obj (N_C.obj M)).mapIso (α.app L).symm))
    (by simpa using (map_rightAdjointProjectionMap_comp_mateEquiv adj adj' H M L).symm)

end CategoryTheory.Adjunction

namespace CategoryTheory

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Composing a morphism with an isomorphism on its target gives an isomorphic arrow. -/
@[simps!]
def Arrow.isoOfCompIso {X Y Z : C} (f : X ⟶ Y) (e : Y ≅ Z) : Arrow.mk (f ≫ e.hom) ≅ Arrow.mk f :=
  Arrow.isoMk (Iso.refl _) e.symm

/-- A natural transformation `η : B₁ ⟶ B₂` of bifunctors gives isomorphic arrows
`(η.app A).app L ≅ (η.app A').app L` for isomorphic objects `A ≅ A'`. -/
@[simps!]
def NatTrans.arrowIsoAppApp {B₁ B₂ : C ⥤ D ⥤ E} (η : B₁ ⟶ B₂) {A A' : C} (e : A ≅ A') (L : D) :
    Arrow.mk ((η.app A).app L) ≅ Arrow.mk ((η.app A').app L) :=
  Arrow.isoMk ((B₁.mapIso e).app L) ((B₂.mapIso e).app L) (by simp)

end CategoryTheory
