import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open Finset

theorem Conjectures.Goldbach.RoughS0SelbergEulerFactorAndDualityCore : (by
  classical
  exact
    (∀ (p : ℝ), 1 < p →
      (1 - 1 / p - 1 / p + 1 / p) / ((1 - 1 / p) * (1 - 1 / p)) = 1 + 1 / (p - 1) ∧
      p / (p - 1) = 1 + 1 / (p - 1) ∧
      (1 - 1 / p - 1 / p) / ((1 - 1 / p) * (1 - 1 / p)) = 1 - 1 / (p - 1) ^ 2 ∧
      p * (p - 2) / (p - 1) ^ 2 = 1 - 1 / (p - 1) ^ 2) ∧
    ((1 + 1 / ((2 : ℝ) - 1) = 2)) ∧
    (∀ (N : ℕ) (S : Finset ℕ) (Lam LamR : ℕ → ℝ),
      let Δ : ℕ → ℝ := fun n => Lam n - LamR n;
      (∀ n ∈ S, 2 * N - n ∈ S ∧ n ≤ 2 * N) →
      (∑ n ∈ S, Lam n * Lam (2 * N - n)) =
        (∑ n ∈ S, LamR n * LamR (2 * N - n)) +
        2 * (∑ n ∈ S, LamR n * Δ (2 * N - n)) +
        (∑ n ∈ S, Δ n * Δ (2 * N - n))) ∧
    (∀ (S : Finset ℕ) (Lam LamR : ℕ → ℝ),
      (∑ n ∈ S, (Lam n - LamR n) ^ 2) =
        (∑ n ∈ S, (Lam n) ^ 2) - 2 * (∑ n ∈ S, Lam n * LamR n) + (∑ n ∈ S, (LamR n) ^ 2)) ∧
    (∀ (R2 M Dphys Dfreq err1 err2 : ℝ),
      |R2 - (M + Dphys)| ≤ err1 → |R2 - (M + Dfreq)| ≤ err2 →
      |Dphys - Dfreq| ≤ err1 + err2)) := by
  classical
  refine ⟨?_,by norm_num,?_,?_,?_⟩
  · intro p hp
    have h : 0 < p := by linarith
    have hk : 0 < p-1 := by linarith
    have ht : 0 < 1 - 1/p := sub_pos.mpr ((div_lt_iff₀ h).mpr (by linarith))
    refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring
  · intro N S f g d h
    have he : (∑ n ∈ S, d n * g (2*N-n)) = ∑ n ∈ S, g n * d (2*N-n) := by
      refine sum_bij' (fun n _ => 2*N-n) (fun n _ => 2*N-n)
        (fun n hn => (h n hn).1) (fun n hn => (h n hn).1) ?_ ?_ ?_
      · intro n hn
        exact Nat.sub_sub_self (h n hn).2
      · intro n hn
        exact Nat.sub_sub_self (h n hn).2
      · intro n hn
        rw [Nat.sub_sub_self (h n hn).2,mul_comm]
    rw [show 2*(∑ n ∈ S, g n*d (2*N-n)) = (∑ n ∈ S, d n*g (2*N-n)) + (∑ n ∈ S, g n*d (2*N-n)) by rw [he]; ring,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    unfold d
    ring
  · intro S f g
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  · intro R M P F a b ha hb
    rw [abs_le] at *
    constructor <;> linarith
