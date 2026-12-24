import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Definitions/Curve/PlaneModel.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open IntermediateField MvPolynomial

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

structure IsIrreducibleEquation (G : MvPolynomial (Fin 2) k) (x y : K) : Prop where

  irreducible : Irreducible G

  transcendental : Transcendental k x

  aeval_eq_zero : aeval ![x, y] G = 0

structure IsPlaneModel (G : MvPolynomial (Fin 2) k) (x y : K) :
    Prop extends IsIrreducibleEquation G x y where

  adjoin_eq_top : k⟮x, y⟯ = ⊤

end Curve
