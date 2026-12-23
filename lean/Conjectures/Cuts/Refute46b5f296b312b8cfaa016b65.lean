import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book103
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Assembly
-- SPDX-License-Identifier: Apache-2.0

/-!
The simultaneous double product conjecture is false. We combine
a triangular selection of rows with the square exponent theorem of
OpenAI, *The matrix multiplication exponent is nine fourths* (2026).
The modules Book000 through Book103 port its proof to version 4.36.
-/

open OAI.LinearAlgebra.MatrixExponent

theorem Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65 : ¬ (
by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ n : ℕ, M < n ∧ ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H), (n : ℝ)^(2-ε) ≤ Nat.card H ∧ (Nat.card H : ℝ) ≤ (n : ℝ)^(2+ε) ∧ (∀ i, (n : ℝ)^(2-ε) ≤ ((A i).card : ℝ)*(B i).card) ∧ (∀ i, ∀ x ∈ A i, ∀ y ∈ B i, ∀ u ∈ A i, ∀ v ∈ B i, x+y=u+v → x=u ∧ y=v) ∧ ∀ i j k, j ≠ k → ∀ x ∈ A i, ∀ y ∈ B i, ∀ u ∈ A j, ∀ v ∈ B k, x+y ≠ u+v
) := by
  apply DoubleProduct.incompatible (by rw [omega_eq]; norm_num) (admissible_three ℂ)
  intro F _ n r hn hR hc
  exact (not_lt_of_ge (omega_eq F).ge) (omega_lt_of_rank hn hR hc)
