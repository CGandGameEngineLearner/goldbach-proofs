import Mathlib
import Conjectures.Oeis.A000142.Product
import Conjectures.Oeis.A000142.Endpoint

/- SPDX-License-Identifier: Apache-2.0
Adapted for triangular factorials from Brocard-Ramanujan (Erdos 398),
Copyright 2026 Florent Tariolle. Original files under the Apache License 2.0.
https://github.com/Tariolle/brocard-ramanujan/tree/palomar/erdos-398
The degree-six arguments adapt OAI/NumberTheory/Beal/Cyclic/DegreeSixBound.lean
from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
Changes include the local numerical proof, new factorial relation, namespace,
and linking to Goldbach's verified port. See https://www.apache.org/licenses/LICENSE-2.0
-/

namespace TriProof

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real

/-- Applying the two orientations to m and m+1 with product twice a factorial
    leaves a finite set of indices. -/
theorem bound_of_height (hglobal : Global Shape.Local) {n m : ℕ}
    (he : 2 * n.factorial = m * (m+1)) : n < 104976 := by
  by_contra! hn
  have hm : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    rw [hz, zero_mul] at he
    exact (Nat.mul_ne_zero (by decide) (Nat.factorial_ne_zero n)) he
  have hp : PrimitiveSum m (m+1) 1 :=
    ⟨hm, by omega, by omega, by simp [Nat.coprime_self_add_right],
      by simp, by simp, Or.inr (Or.inl rfl)⟩
  have h := TriFactorial.pair_bound hglobal (by omega : 15 ≤ n) hp he
  rw [logHt, max_eq_left (show 1 ≤ m+1 by omega), max_eq_right (show m ≤ m+1 by omega)] at h
  exact not_lt_of_ge h (endpoint hn hm he)

end TriProof
