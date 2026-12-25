import Mathlib

open Finset

theorem Conjectures.Collatz.ArcRareCost : (by
  classical
  exact (let seg : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun n x a =>
      (∀ i : ℕ, i ≤ n → x i % 2 = 1) ∧
      (∀ i : ℕ, i < n → 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let arc : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop := fun K x a =>
      0 < K ∧ seg (K - 1) x a ∧ Set.InjOn x (Set.Iio K);
    let E : ℕ → (ℕ → ℕ) → ℕ := fun K a => ∑ i ∈ Finset.range (K - 1), (a i - 2);
    let b : ℕ → (ℕ → ℕ) → ℕ := fun K a =>
      ((Finset.range (K - 1)).filter fun i => 3 ≤ a i).card;
    ∀ (K : ℕ) (x a : ℕ → ℕ) (m M : ℕ), arc K x a →
      0 < m → (∀ i : ℕ, i < K → m ≤ x i ∧ x i ≤ M) →
      M ^ 200 ≤ m ^ 200 * K ^ 7 → K ^ (25 * b K a) ≤ 2 ^ (14 * K) →
      50 * E K a < K)) := by
  intro seg arc E b K x a m M h hm box narrow few
  let S := (range (K-1)).filter fun i => 3 ≤ a i
  have eq : (∑ i ∈ S, (a i-2)) = E K a := sum_filter_of_ne (by intros; omega)
  have cap (i : ℕ) (hi : i ∈ S) : 2 ^ (a i - 2) * m ≤ M := by
    obtain ⟨hr,ha⟩ := mem_filter.mp hi
    have u := mem_range.mp hr
    have lo := (box (i+1) (by omega)).1
    have hi' := box i (by omega)
    have q := Nat.mul_le_mul_left (2 ^ a i) lo
    rw [(h.2.1.2 i u).2] at q
    have e : 2^a i = 4 * 2^(a i-2) := by
      rw [show (4:ℕ) = 2^2 by decide,← pow_add, Nat.add_sub_of_le (by omega)]
    rw [e,mul_assoc] at q
    omega
  have r := prod_le_prod cap
  rw [prod_mul_distrib, prod_pow_eq_pow_sum,eq,prod_const,prod_const] at r
  have cost : 2^E K a * m^b K a ≤ M^b K a := r
  have hc : 2^(E K a * 200) ≤ (K^7)^(b K a) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (m^200)^b K a by positivity)
    rw [pow_mul,pow_right_comm m,← mul_pow, mul_comm _ ((m^_)^200), ← pow_right_comm m,← mul_pow]
    apply (Nat.pow_le_pow_left cost 200).trans
    rw [pow_right_comm]
    exact Nat.pow_le_pow_left narrow _
  have e := Nat.pow_le_pow_left hc 25
  rw [← pow_mul,← pow_mul,mul_comm (b K a) 25,pow_right_comm K] at e
  have z := e.trans (Nat.pow_le_pow_left few 7)
  rw [← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at z
  have := h.1
  omega
