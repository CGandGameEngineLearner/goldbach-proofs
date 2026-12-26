/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.Cohomology
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.LowerShriekFunctoriality

/-!
# Composition and base change for the compact-support direct image of Weil complexes

The composition and base change isomorphisms for the direct image with compact support `Rf₀!`
of Weil complexes (`AlgebraicGeometry.WeilComplex.derivedLowerShriek`), recorded here as inputs
of the Fourier trace formula. They are deduced from their statements in
`WeilConjectures.WeilSheaf.LowerShriekFunctoriality`. The Grothendieck–Lefschetz trace formula
used by the Fourier trace formula is
`AlgebraicGeometry.WeilComplex.sum_trace_compactlySupportedCohomology_eq_sum_traceFunction`,
in `WeilConjectures.ZetaFunction.WeilObjectComparison`.

## Main statements

- `AlgebraicGeometry.WeilComplex.nonempty_iso_derivedLowerShriek_comp`: `R(gf)₀! ≅ Rg₀! Rf₀!`.
- `AlgebraicGeometry.WeilComplex.nonempty_iso_derivedLowerShriek_upperStar`: compact-support
  base change `g^* Rf₀! ≅ Rf'₀! g'^*` along a cartesian square.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.WeilComplex

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

/-- The composition isomorphism: for separated quasi-compact morphisms `f : X ⟶ Y`,
`g : Y ⟶ Z` locally of finite type of `k₀`-schemes of finite type, `R(g ∘ f)₀! ≅ Rg₀! ∘ Rf₀!` as
functors of Weil complexes. -/
theorem nonempty_iso_derivedLowerShriek_comp {X Y Z : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k₀))] [Y.Over (Spec (CommRingCat.of k₀))]
    [Z.Over (Spec (CommRingCat.of k₀))] (f : X ⟶ Y) (g : Y ⟶ Z)
    [f.IsOver (Spec (CommRingCat.of k₀))] [g.IsOver (Spec (CommRingCat.of k₀))]
    [(f ≫ g).IsOver (Spec (CommRingCat.of k₀))]
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g]
    [LocallyOfFiniteType (Y ↘ Spec (CommRingCat.of k₀))]
    [QuasiCompact (Y ↘ Spec (CommRingCat.of k₀))]
    [QuasiSeparated (Y ↘ Spec (CommRingCat.of k₀))]
    [LocallyOfFiniteType (Z ↘ Spec (CommRingCat.of k₀))]
    [QuasiCompact (Z ↘ Spec (CommRingCat.of k₀))]
    [QuasiSeparated (Z ↘ Spec (CommRingCat.of k₀))] :
    Nonempty (derivedLowerShriek k₀ l (f ≫ g) ≅
      derivedLowerShriek k₀ l f ⋙ derivedLowerShriek k₀ l g) :=
  nonempty_derivedLowerShriek_comp_iso f g

/-- Compactly supported base change: for a cartesian square of `k₀`-schemes

```
  X' ──g'──▶ X
  │f'        │f
  ▼          ▼
  Y' ──g───▶ Y
```

with `f` and `f'` separated quasi-compact locally of finite type, compact-support base change
`g^* Rf₀! ≅ Rf'₀! g'^*` holds as an isomorphism of functors of Weil complexes. -/
theorem nonempty_iso_derivedLowerShriek_upperStar {X Y X' Y' : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of k₀))] [Y.Over (Spec (CommRingCat.of k₀))]
    [X'.Over (Spec (CommRingCat.of k₀))] [Y'.Over (Spec (CommRingCat.of k₀))]
    (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X) (h : IsPullback g' f' f g)
    [f.IsOver (Spec (CommRingCat.of k₀))] [g.IsOver (Spec (CommRingCat.of k₀))]
    [f'.IsOver (Spec (CommRingCat.of k₀))] [g'.IsOver (Spec (CommRingCat.of k₀))]
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    [IsSeparated f'] [LocallyOfFiniteType f'] [QuasiCompact f']
    [LocallyOfFiniteType (Y ↘ Spec (CommRingCat.of k₀))]
    [QuasiCompact (Y ↘ Spec (CommRingCat.of k₀))]
    [QuasiSeparated (Y ↘ Spec (CommRingCat.of k₀))]
    [LocallyOfFiniteType (Y' ↘ Spec (CommRingCat.of k₀))]
    [QuasiCompact (Y' ↘ Spec (CommRingCat.of k₀))]
    [QuasiSeparated (Y' ↘ Spec (CommRingCat.of k₀))] :
    Nonempty (derivedLowerShriek k₀ l f ⋙ upperStar g ≅
      upperStar g' ⋙ derivedLowerShriek k₀ l f') :=
  nonempty_upperStar_derivedLowerShriek_iso h

end AlgebraicGeometry.WeilComplex
