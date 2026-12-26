/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.ComparisonMateTransport
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.SixFunctors.MateIsoAlongEquivalences

/-!
# Invertibility of mates transported along equivalences

Consider two squares of left adjoints and comparison functors `Aᵢ` between their corners which
are equivalences, with comparison isomorphisms of the left adjoints forming a commutative cube.
Then a component of the mate of the first square is invertible as soon as the corresponding
component of the mate of the second square is.

## Main statements

* `CategoryTheory.isIso_mateEquiv_app_of_comparison`
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

open CategoryTheory

namespace CategoryTheory

variable {E₀ E₁ E₂ E₃ P₀ P₁ P₂ P₃ : Type*}
  [Category E₀] [Category E₁] [Category E₂] [Category E₃]
  [Category P₀] [Category P₁] [Category P₂] [Category P₃]
  {l : E₀ ⥤ E₁} {r : E₁ ⥤ E₀} {l' : E₂ ⥤ E₃} {r' : E₃ ⥤ E₂}
  {p : P₀ ⥤ P₁} {s : P₁ ⥤ P₀} {p' : P₂ ⥤ P₃} {s' : P₃ ⥤ P₂}
  {g : E₀ ⥤ E₂} {h : E₁ ⥤ E₃} {q : P₀ ⥤ P₂} {t : P₁ ⥤ P₃}
  {A₀ : E₀ ⥤ P₀} {A₁ : E₁ ⥤ P₁} {A₂ : E₂ ⥤ P₂} {A₃ : E₃ ⥤ P₃}

/-- A component of the mate of `θ` is invertible if the corresponding component of the mate of
`ϑ` is, when the comparison functors are equivalences and the comparison isomorphisms of the
left adjoints form a commutative cube. -/
theorem isIso_mateEquiv_app_of_comparison [A₀.IsEquivalence] [A₁.IsEquivalence]
    [A₂.IsEquivalence] [A₃.IsEquivalence] (e : l ⊣ r) (e' : l' ⊣ r')
    (d : p ⊣ s) (d' : p' ⊣ s') (a : l ⋙ A₁ ≅ A₀ ⋙ p) (a' : l' ⋙ A₃ ≅ A₂ ⋙ p')
    (c : g ⋙ A₂ ≅ A₀ ⋙ q) (c' : h ⋙ A₃ ≅ A₁ ⋙ t)
    (θ : g ⋙ l' ⟶ l ⋙ h) (ϑ : q ⋙ p' ⟶ p ⋙ t)
    (hsq : ∀ M, A₃.map (θ.app M) ≫ c'.hom.app (l.obj M) ≫ t.map (a.hom.app M) =
      a'.hom.app (g.obj M) ≫ p'.map (c.hom.app M) ≫ ϑ.app (A₀.obj M)) (K : E₁)
    (hK : IsIso ((mateEquiv d d' (TwoSquare.mk _ _ _ _ ϑ)).app (A₁.obj K))) :
    IsIso ((mateEquiv e e' (TwoSquare.mk _ _ _ _ θ)).app K) := by
  let b := mateEquiv e d (TwoSquare.mk _ _ _ _ a.inv)
  let b' := mateEquiv e' d' (TwoSquare.mk _ _ _ _ a'.inv)
  have hb : IsIso b := isIso_mateEquiv_of_isEquivalence_of_fullyFaithful e d A₀ A₁ a.symm
  have hb' : IsIso b' := isIso_mateEquiv_of_isEquivalence_of_fullyFaithful e' d' A₂ A₃ a'.symm
  have H := mateEquiv_app_comparison_transport e e' d d' a a' c c' (fun K ↦ b.app K)
    (fun K ↦ b'.app K) θ ϑ (fun K ↦ by
      rw [mateEquiv_counit]
      simp [TwoSquare.mk]) (fun K ↦ by
      rw [mateEquiv_counit]
      simp [TwoSquare.mk]) hsq K
  have : IsIso (A₂.map ((mateEquiv e e' (TwoSquare.mk _ _ _ _ θ)).app K) ≫ b'.app (h.obj K) ≫
      s'.map (c'.hom.app K)) := by
    rw [H]
    infer_instance
  have : IsIso (A₂.map ((mateEquiv e e' (TwoSquare.mk _ _ _ _ θ)).app K)) :=
    IsIso.of_isIso_comp_right _ (b'.app (h.obj K) ≫ s'.map (c'.hom.app K))
  exact isIso_of_fully_faithful A₂ _

omit [Category P₀] [Category P₁] [Category P₂] [Category P₃] in
/-- Whether a component of a mate is invertible does not change when both adjunctions are replaced
by adjunctions with isomorphic left adjoints and the square is conjugated accordingly. -/
theorem isIso_mateEquiv_app_iff_of_iso {l₁ : E₀ ⥤ E₁} {r₁ : E₁ ⥤ E₀} {l₂ : E₂ ⥤ E₃}
    {r₂ : E₃ ⥤ E₂} (adj₁ : l ⊣ r) (adj₂ : l' ⊣ r') (adj₁' : l₁ ⊣ r₁) (adj₂' : l₂ ⊣ r₂)
    {g₀ : E₀ ⥤ E₂} {h₀ : E₁ ⥤ E₃} (e₁ : l ≅ l₁) (e₂ : l' ≅ l₂) (eG : g₀ ≅ g) (eH : h ≅ h₀)
    (α : TwoSquare g l l' h) (K : E₁) :
    IsIso ((mateEquiv adj₁' adj₂'
      ((((α.whiskerTop eG.hom).whiskerBottom eH.hom).whiskerRight e₂.inv).whiskerLeft
        e₁.hom)).app K) ↔ IsIso ((mateEquiv adj₁ adj₂ α).app K) := by
  rw [conjugateEquiv_mateEquiv_vcomp adj₁' adj₁ adj₂',
    mateEquiv_conjugateEquiv_vcomp adj₁ adj₂ adj₂']
  simp only [TwoSquare.whiskerTop_app, TwoSquare.whiskerBottom_app,
    isIso_comp_left_iff, isIso_comp_right_iff]
  have ht : (mateEquiv adj₁ adj₂ (α.whiskerTop eG.hom)).app K =
      eG.hom.app (r.obj K) ≫ (mateEquiv adj₁ adj₂ α).app K := by
    simp [mateEquiv, TwoSquare.whiskerTop]
  have hb : (mateEquiv adj₁ adj₂ ((α.whiskerTop eG.hom).whiskerBottom eH.hom)).app K =
      (mateEquiv adj₁ adj₂ (α.whiskerTop eG.hom)).app K ≫ r'.map (eH.hom.app K) := by
    simp [mateEquiv, TwoSquare.whiskerBottom, ← Functor.map_comp, eH.hom.naturality]
  rw [hb, ht]
  simp only [isIso_comp_left_iff, isIso_comp_right_iff]

end CategoryTheory
