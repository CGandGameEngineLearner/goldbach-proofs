/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SpTowerP1.EtaleWords.TowerP1EtaleOperations
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Cartier.CartierReductionDataSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Diagonal.DiagonalTowerSystem
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ExactUnboundedExchange
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.UpperLowerStar
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.BaseChange.Square
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerStarProjection
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.UpperLowerStar.FlatModuleCat
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.ModuleCat.AB

/-! # Ordinary etale words for the projective-line tower comparison

These are formulas in the ordinary etale derived categories. The diagonal is the
positive supported Cartier Kummer boundary; the trace is the second projection
of the inverse unit/Chern splitting. No adjunction unit is selected instead.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
universe u
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ProEtale.SpTowerP1.EtaleWords

variable (A : Type (u + 1)) [CommRing A]

variable [Finite A] (N : ℕ) (hN : 0 < N) (hA : (N : A) = 0)

/-- The ordinary shifted finite Tate line, at the actual annihilating exponent. -/
abbrev line (T : Scheme.{u}) := (Etale.ordinaryFiniteLine A N hA T)⟦(2 : ℤ)⟧

/-- The positive supported Cartier class in total-derived direct-image coordinates. -/
def delta (S : Scheme.{u}) (hD : (diagonalImmersion S).ker.IsInvertible)
    (hW : IsUnit (N : Γ(diagonalSurface S, ⊤))) :
    (push A (diagonalImmersion S)).obj (Etale.ordinaryFiniteUnit A (ProjectiveLine S)) ⟶
      line A N hA (diagonalSurface S) :=
  Etale.supportedExactDerivedMap (Etale.lowerStar (ModuleCat.{u + 1} A) (diagonalImmersion S))
    (Etale.ordinaryFiniteConstant A (ProjectiveLine S))
    (Scheme.finiteEtaleTateLine (diagonalSurface S) N A hA)
    (cartierReducedEtale A N hN hA (diagonalImmersion S) hD hW)

end AlgebraicGeometry.ProEtale.SpTowerP1.EtaleWords
