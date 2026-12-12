import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith

namespace Conjectures.Goldbach

/-- Extend two one-sided endpoint budgets across a cell using monotonicity of the sum.
The main term may vary across the cell and the two budgets may differ. -/
theorem BmorBracketTransfer {S M : ℕ → ℝ} (hS : Monotone S)
    {l n u : ℕ} (hln : l ≤ n) (hnu : n ≤ u) {left right : ℝ}
    (hleft : M l - S l ≤ left) (hright : S u - M u ≤ right) :
    |S n - M n| ≤ max (left + (M n - M l)) (right + (M u - M n)) := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h := le_max_left (left + (M n - M l)) (right + (M u - M n))
    linarith only [h, hleft, hS hln]
  · have h := le_max_right (left + (M n - M l)) (right + (M u - M n))
    linarith only [h, hright, hS hnu]

namespace BmorBracketTransfer_aux

noncomputable def psi (q a n : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
    ArithmeticFunction.vonMangoldt k

theorem psi_mono (q a : ℕ) : Monotone (psi q a) := by
  intro l u hlu
  unfold psi
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hlu))
  · intro k _ _
    exact ArithmeticFunction.vonMangoldt_nonneg

theorem psi_error_of_bracket {q a l n u : ℕ} (hln : l ≤ n) (hnu : n ≤ u)
    {left right : ℝ} (hleft : (l : ℝ) / q.totient - psi q a l ≤ left)
    (hright : psi q a u - (u : ℝ) / q.totient ≤ right) :
    |psi q a n - (n : ℝ) / q.totient| ≤
      max (left + ((n : ℝ) - (l : ℝ)) / q.totient)
        (right + ((u : ℝ) - (n : ℝ)) / q.totient) := by
  simpa only [sub_div] using
    (BmorBracketTransfer (M := fun i => (i : ℝ) / q.totient)
      (psi_mono q a) hln hnu hleft hright)

end BmorBracketTransfer_aux

end Conjectures.Goldbach
