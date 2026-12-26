import Conjectures.TriangleLogSaving.Ou02.Base
import Conjectures.TriangleLogSaving.Ou01.Relations

namespace OU02
open Finset PairErasure

/-- Integer entries of the left inverse constructed for OU01. -/
def coef (x i : ℕ) : ℤ := (Rank.digit (Rank.W i) x : ℤ) - 1073741824

/-- Pair the new signed row with column i of the left inverse. -/
def value (C : Finset ℕ) (i : ℕ) : ℤ :=
  (∑ x ∈ D, coef x i) - 2 * ∑ x ∈ C, coef x i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private theorem zero_test :
    ∀ i ∈ fam, z 171 i ≠ 0 ∧ ((List.range 171).map fun x => coef x i).sum = 0 := by
  decide +kernel

theorem z_ne_zero {i : ℕ} (hi : i ∈ fam) : z 171 i ≠ 0 :=
  (zero_test i hi).1

theorem total_zero {i : ℕ} (hi : i ∈ fam) : (∑ x ∈ D, coef x i) = 0 := by
  have h := (zero_test i hi).2
  rw [← List.sum_toFinset (fun x => coef x i) List.nodup_range, List.toFinset_range] at h
  exact h

end OU02
