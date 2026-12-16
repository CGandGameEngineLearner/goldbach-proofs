module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section
open Finset
namespace EHP

/-- Error from translating a polynomial of degree at most m by a height of
absolute value at most H, when B bounds the unshifted coefficients. -/
def sliceHeightTail {K : Type*} [Semiring K] (m j : ℕ) (B : ℕ → K) (H : K) : K :=
  ∑ l ∈ range (m-j), ((l+1+j).choose j : K)*B (l+1+j)*H^(l+1)

/-- Bounds for the coefficients of the rotated first derivative divided by the degree. -/
def derivativeSliceCaps {K : Type*} [Field K] (m : ℕ) (caps : ℕ → K) (j : ℕ) : K :=
  ((j+1 : ℕ) : K) / ((m+1 : ℕ) : K) * caps (j+1)

/-- The reciprocal-root product test on the full height interval of radius H.
The degree of the derivative is m. X and S bound the two imaginary parts below. -/
def sliceProductTest {K : Type*} [Field K] [LinearOrder K] (m : ℕ)
    (caps : ℕ → K) (H X S : K) : Prop :=
  let B := derivativeSliceCaps m caps
  let D := S/((m+1 : ℕ) : K) - sliceHeightTail m 0 B H
  let A := B 1 + sliceHeightTail m 1 B H
  let Z := 2*(B 2 + sliceHeightTail m 2 B H)
  0 < X ∧ 0 < D ∧ (A^2/D+Z)^m < (m:K)^m*X^2*D^(m-2)

end EHP
