import Mathlib

/-
Adapted from Pablo Soberón's formalization of A. Lopez and P. Soberón,
Asymptotically sharp bounds for the number of Tverberg partitions, arXiv:2612.22686.
SPDX-License-Identifier: Apache-2.0
License: https://www.apache.org/licenses/LICENSE-2.0
Source and license at the exact revision:
https://github.com/psoberon-math/asymptotic-sierksma-lean/tree/1709524d166daa31cb7108233faaafb819f62c0e
Each named section corresponds to the source file of that name in AsymptoticSierksma.
Changed module boundaries, library interfaces, selected proofs and instances for
the 4.36 environment. The quantitative prime input is furnished separately by
the public SubfishMediumPnt theorem. Only the affine lower bounds are targeted.
-/

/-! ### Definitions -/
section PortDefinitions
open scoped BigOperators
namespace AsymptoticSierksma

/-- Coefficients of bivariate polynomials of degree less than `(p-1)/2`
in each variable. The coordinates are ordinary monomial coefficients. -/
abbrev PolyBox (p : ℕ) := Fin ((p - 1) / 2) × Fin ((p - 1) / 2) → ZMod p

/-- Ordinary evaluation of the coefficient array at `(x,y)`. -/
def evalBox (p : ℕ) (P : PolyBox p) (x y : ZMod p) : ZMod p :=
  ∑ i, ∑ j, P (i, j) * x ^ i.val * y ^ j.val

/-- Appendix A's actual pairing: the natural residue order, with weight
`x-y+1`. The sum is over `0 ≤ x < y < p`, not over all ordered pairs. -/
def pairing (p : ℕ) (P Q : PolyBox p) : ZMod p :=
  ∑ x : Fin p, ∑ y : Fin p,
    if x.val < y.val then
      ((x.val : ZMod p) - (y.val : ZMod p) + 1) *
        evalBox p P x.val y.val * evalBox p Q x.val y.val
    else 0

end AsymptoticSierksma
end PortDefinitions
