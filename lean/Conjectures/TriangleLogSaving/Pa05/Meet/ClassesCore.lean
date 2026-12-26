import Conjectures.TriangleLogSaving.Pa05.Meet.Cases

/- SPDX-License-Identifier: Apache-2.0
   A finite alternative for each ordered representative. -/
namespace CollisionSpan.PairChecks
open XFour Finset

def classified (k l : ℕ) : Prop :=
  (∀ n ∈ core, independentAt k l n) ∨ (∃ p ∈ cases5, p.1 = k ∧ p.2.1 = l)
instance (k l : ℕ) : Decidable (classified k l) := by
  unfold classified
  infer_instance

def checked (a b : ℕ) := ∀ k ∈ Ico a b, ∀ l ∈ Ico (k+1) 42, classified k l
instance (a b : ℕ) : Decidable (checked a b) := by
  unfold checked
  infer_instance

end CollisionSpan.PairChecks
