import Mathlib

open Finset

theorem Conjectures.OddPerfect.NonEulerComponentOddAbundancy : (∀ p a : ℕ, Nat.Prime p → p % 2 = 1 → 2 ≤ a → a % 2 = 0 → Odd (∑ i ∈ Finset.range (a + 1), p ^ i) ∧ 2 * (∑ i ∈ Finset.range (a + 1), p ^ i) ≤ 3 * p ^ a ∧ p ^ a < ∑ i ∈ Finset.range (a + 1), p ^ i) := by
  intro p a hp po ha ea
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have parity (n : ℕ) : (∑ i ∈ range n, p^i) % 2 = n % 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := Nat.odd_iff.mp ((Nat.odd_iff.mpr po).pow (n := n))
      rw [sum_range_succ,Nat.add_mod,ih,h]
      omega
  have bound (n : ℕ) : 2 * (∑ i ∈ range (n+1), p^i) ≤ 3 * p^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ _ (n+1),pow_succ]
      have := Nat.mul_le_mul_left (p^n) h3
      omega
  refine ⟨Nat.odd_iff.mpr (by rw [parity]; omega),bound a,?_⟩
  have h : 0 < ∑ i ∈ range a, p^i :=
    sum_pos' (fun i _ => Nat.zero_le _) ⟨0,mem_range.mpr (by omega),by simp⟩
  rw [sum_range_succ]
  omega
