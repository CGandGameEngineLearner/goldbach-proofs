import Mathlib

namespace Conjectures.Goldbach.ExceptionZeroWeightAux

private lemma log_prime_pos {k : ℕ} (hk : Nat.Prime k) : 0 < Real.log (k : ℝ) := by
  apply Real.log_pos
  exact_mod_cast hk.one_lt

private lemma w_nonneg (k : ℕ) :
    0 ≤ (if Nat.Prime k then Real.log (k : ℝ) else 0) := by
  split_ifs with hk
  · exact (log_prime_pos hk).le
  · exact le_rfl

private lemma prod_nonneg (n k : ℕ) :
    0 ≤ (if Nat.Prime k then Real.log (k : ℝ) else 0) *
      (if Nat.Prime (n - k) then Real.log ((n - k : ℕ) : ℝ) else 0) :=
  mul_nonneg (w_nonneg k) (w_nonneg (n - k))

private lemma prod_eq_zero_iff (n k : ℕ) :
    (if Nat.Prime k then Real.log (k : ℝ) else 0) *
      (if Nat.Prime (n - k) then Real.log ((n - k : ℕ) : ℝ) else 0) = 0 ↔
      ¬ (Nat.Prime k ∧ Nat.Prime (n - k)) := by
  by_cases hk : Nat.Prime k <;> by_cases hnk : Nat.Prime (n - k)
  · simp only [hk, hnk, ite_true, and_self, not_true_eq_false, iff_false]
    exact mul_ne_zero (log_prime_pos hk).ne' (log_prime_pos hnk).ne'
  · simp [hk, hnk]
  · simp [hk, hnk]
  · simp [hk, hnk]

end Conjectures.Goldbach.ExceptionZeroWeightAux

theorem Conjectures.Goldbach.ExceptionZeroWeight :
    let reps := fun n : ℕ => (Finset.range (n+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
    let w := fun k : ℕ => if Nat.Prime k then Real.log (k:ℝ) else 0
    let conv := fun (u v : ℕ → ℝ) (n : ℕ) => Finset.sum (Finset.range (n+1)) (fun k => u k*v (n-k))
    ∀ n, (reps n).card=0 ↔ conv w w n=0 := by
  intro reps w conv n
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  change (∀ k ∈ Finset.range (n + 1), ¬ (Nat.Prime k ∧ Nat.Prime (n - k))) ↔
    Finset.sum (Finset.range (n + 1)) (fun k => w k * w (n - k)) = 0
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    Conjectures.Goldbach.ExceptionZeroWeightAux.prod_nonneg n k)]
  constructor
  · intro h k hk
    exact (Conjectures.Goldbach.ExceptionZeroWeightAux.prod_eq_zero_iff n k).mpr (h k hk)
  · intro h k hk
    exact (Conjectures.Goldbach.ExceptionZeroWeightAux.prod_eq_zero_iff n k).mp (h k hk)
