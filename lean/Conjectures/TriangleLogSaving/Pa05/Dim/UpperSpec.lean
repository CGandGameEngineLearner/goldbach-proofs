import Conjectures.TriangleLogSaving.Pa05.Dim.Base

/- SPDX-License-Identifier: Apache-2.0
   Compact finite tests for the directions remaining after adding one row.
   An equal-score additional row rules out a pair through the nonzero
   minor and rules out all triples except the listed coplanar ones. -/
namespace CollisionSpan
open XFour Finset

def upperSpec (A : Finset ℕ) (p : ℕ → ℤ) (L : Finset ℕ) (n : ℕ) : Prop :=
  let i := coord n 0
  let j := coord n 1
  let h := coord n 2
  if h = 181 then
    u i * p j - u j * p i ≠ 0 ∧ (fits (r i) A → fits (r j) A → n ∈ L)
  else
    p i * minor j h - p j * minor i h + p h * minor i j = 0 →
      u i * p j - u j * p i ≠ 0 ∧ n ∈ L
instance (A : Finset ℕ) (p : ℕ → ℤ) (L : Finset ℕ) (n : ℕ) :
    Decidable (upperSpec A p L n) := by
  unfold upperSpec
  dsimp only
  infer_instance

end CollisionSpan
