import Conjectures.TriangleLogSaving.Pa05.Dim.Data
import Conjectures.TriangleLogSaving.Pa05.Dim.UpperSpec

/- SPDX-License-Identifier: Apache-2.0
   The finite checks for a repair. A pair needs a common midpoint
   with the new cut. A triple instead annihilates the extra readout. -/
namespace CollisionSpan
open XFour Finset

def responseCheck (k : ℕ) : Prop :=
  den k ≠ 0 ∧ (∑ i ∈ I, extra k i) = weightSum k ∧
  ∀ x ∈ D, weightSum k - 2 * (∑ i ∈ pts x, extra k i) =
    if x ∈ fix k then -(den k) else den k
instance (k : ℕ) : Decidable (responseCheck k) := by
  unfold responseCheck; infer_instance

def seedCheck (k n : ℕ) : Prop :=
  n < 682 ∧ goodSeed (S n) (valAt k n) ∧
  (coord n 2 ≠ 181 → (∑ i ∈ S n, extra k i * valAt k n i) = 0) ∧
  (coord n 2 = 181 → coord n 0 ∈ I ∧ coord n 1 ∈ I ∧
    fits (r (coord n 0)) (r (coord n 1)) ∧
    fits (r (coord n 0)) (fix k) ∧ fits (r (coord n 1)) (fix k))
instance (k n : ℕ) : Decidable (seedCheck k n) := by
  unfold seedCheck; infer_instance

def criterion (k : ℕ) : Prop :=
  fix k ⊆ D ∧ (fix k).card ≤ 4 ∧ responseCheck k ∧
  (∀ n ∈ lit k, seedCheck k n) ∧
  ∀ n ∈ range 682, upperSpec (fix k) (extra k) (lit k) n
instance (k : ℕ) : Decidable (criterion k) := by
  unfold criterion; infer_instance

end CollisionSpan
