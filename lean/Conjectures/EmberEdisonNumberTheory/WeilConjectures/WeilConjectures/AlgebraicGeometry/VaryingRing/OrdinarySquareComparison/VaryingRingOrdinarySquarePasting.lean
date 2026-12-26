/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.VaryingRing.VaryingRingOrdinaryEvaluationComparisons

/-! Pasting of two ordinary realization comparison equations.

## References

* W. Zheng, *Six operations and Lefschetz--Verdier formula for Deligne--Mumford stacks*,
  Construction 4.1
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section
set_option autoImplicit false
open CategoryTheory
namespace AlgebraicGeometry.ProEtale.VaryingRing

/-- Comparison equations for consecutive natural transformations compose. -/
theorem OrdinarySquareComparison.trans
    {A B C D M A' B' C' D' M' : Type*}
    [Category A] [Category B] [Category C] [Category D]
    [Category M] [Category M']
    [Category A'] [Category B'] [Category C'] [Category D']
    {EA : A ⥤ A'} {EB : B ⥤ B'} {EC : C ⥤ C'} {ED : D ⥤ D'}
    {R₀ : C ⥤ A} {P₀ : D ⥤ B} {K : A ⥤ B} {I : C ⥤ D}
    {r : C' ⥤ A'} {p : D' ⥤ B'} {k : A' ⥤ B'} {i : C' ⥤ D'}
    (eR : R₀ ⋙ EA ≅ EC ⋙ r) (eP : P₀ ⋙ EB ≅ ED ⋙ p)
    (eK : K ⋙ EB ≅ EA ⋙ k) (eI : I ⋙ ED ≅ EC ⋙ i)
    {EM : M ⥤ M'} {A₀ : C ⥤ M} {B₀ : M ⥤ B}
    {a₀ : C' ⥤ M'} {b₀ : M' ⥤ B'}
    (eA : A₀ ⋙ EM ≅ EC ⋙ a₀) (eB : B₀ ⋙ EB ≅ EM ⋙ b₀)
    (β : I ⋙ P₀ ⟶ A₀ ⋙ B₀) (β' : i ⋙ p ⟶ a₀ ⋙ b₀)
    (θ : A₀ ⋙ B₀ ⟶ R₀ ⋙ K) (θ' : a₀ ⋙ b₀ ⟶ r ⋙ k)
    (hb : OrdinarySquareComparison eA eP eB eI β β')
    (hs : OrdinarySquareComparison eR eB eK eA θ θ') :
    OrdinarySquareComparison eR eP eK eI (β ≫ θ) (β' ≫ θ') := by
  constructor
  intro N
  simp only [NatTrans.comp_app, Functor.map_comp, Category.assoc]
  rw [hs.equation N, reassoc_of% (hb.equation N)]

end AlgebraicGeometry.ProEtale.VaryingRing
