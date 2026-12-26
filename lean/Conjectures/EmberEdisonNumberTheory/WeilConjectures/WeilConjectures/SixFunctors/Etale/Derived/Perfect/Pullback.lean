/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Perfect.Dual
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.Comparison

/-!
# Internal hom out of a dualizable étale complex versus pullback

## Main statements

- `AlgebraicGeometry.Etale.DerivedCategory.nonempty_iso_leftDerivedUpperStar_derivedHom`: the
  internal hom with a dualizable first variable commutes with pullback.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u' u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A]

variable (X : Scheme.{u})

namespace Etale.DerivedCategory

variable {A X}

/-- **Internal Hom versus pullback for a dualizable first variable.** For a morphism of schemes
`g : Y' ⟶ X`, a dualizable `M` and any `N` in `D(X_ét)`, the canonical comparison

`Lg^* RHom_Λ(M, N) ⟶ RHom_Λ(Lg^* M, Lg^* N)`

is an isomorphism. -/
theorem nonempty_iso_leftDerivedUpperStar_derivedHom [Etale.UpperStarPreservesFlat A]
    {Y' : Scheme.{u}} (g : Y' ⟶ X)
    {M : _root_.DerivedCategory (Sheaf X.smallEtaleTopology A)} (hM : IsDualizable M)
    (N : _root_.DerivedCategory (Sheaf X.smallEtaleTopology A)) :
    Nonempty ((L((g)^*[A])).obj ((RHom(X)[A].obj (op M)).obj N) ≅
      (RHom(Y')[A].obj (op ((L((g)^*[A])).obj M))).obj ((L((g)^*[A])).obj N)) := by
  obtain ⟨_⟩ := hM
  obtain ⟨_⟩ := nonempty_exactPairing_swap M Mᘁ
  obtain ⟨_⟩ := nonempty_monoidal_leftDerivedUpperStar A g
  let _ := ExactPairing.map L((g)^*[A]) Mᘁ M
  exact ⟨L((g)^*[A]).mapIso (MonoidalClosed.ihomObjIsoTensor Mᘁ M N) ≪≫
    (Functor.Monoidal.μIso L((g)^*[A]) Mᘁ N).symm ≪≫
    (MonoidalClosed.ihomObjIsoTensor _ _ _).symm⟩

end Etale.DerivedCategory

end AlgebraicGeometry
