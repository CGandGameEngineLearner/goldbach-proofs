import Mathlib

private theorem roughLengthBounds {m : ℕ} (hm : 1 < m) (h : m < m.minFac ^ 5) :
    1 ≤ m.primeFactorsList.length ∧ m.primeFactorsList.length ≤ 4 ∧
      (m.Prime ↔ m.primeFactorsList.length = 1) := by
  have hprod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  have hl (L : List ℕ) (hh : ∀ p ∈ L, m.minFac ≤ p) :
      m.minFac ^ L.length ≤ L.prod := by
    induction L with
    | nil => simp
    | cons p L ih =>
      rw [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (hh p (by simp)) (ih (fun q hq => hh q (by simp [hq])))
  have hb : m.minFac ^ m.primeFactorsList.length ≤ m := by
    refine (hl m.primeFactorsList ?_).trans_eq hprod
    intro p hp
    exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp)
  refine ⟨List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil m).mpr hm), ?_, ?_⟩
  · by_contra hn
    have hp := (Nat.minFac_prime (show m ≠ 1 by omega)).pos
    exact (not_le.mpr h) ((Nat.pow_le_pow_right hp (show 5 ≤ m.primeFactorsList.length by omega)).trans hb)
  · constructor
    · intro hp
      rw [Nat.primeFactorsList_prime hp]
      rfl
    · intro he
      obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp he
      have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := m) (by rw [hp]; simp)
      rw [hp, List.prod_singleton] at hprod
      exact hprod ▸ hpp

private theorem roughSumIdentity (n : ℕ) (S : Finset ℕ)
    (hS : ∀ x ∈ S, 1 < n - x ∧ n < (n-x).minFac ^ 5)
    (w : ℕ → ℝ) :
    (∑ x ∈ S, (-1 : ℝ) ^ (n-x).primeFactorsList.length * w x) +
      2 * (∑ x ∈ S.filter (fun x => (n-x).primeFactorsList.length = 3), w x) =
    (∑ x ∈ S, w x) - 2 * (∑ x ∈ S.filter (fun x => (n-x).Prime), w x) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hm,hn⟩ := hS x hx
  obtain ⟨hl,hu,hp⟩ := roughLengthBounds hm (lt_of_le_of_lt (Nat.sub_le n x) hn)
  simp only [hp]
  have hc : (n-x).primeFactorsList.length = 1 ∨ (n-x).primeFactorsList.length = 2 ∨
      (n-x).primeFactorsList.length = 3 ∨ (n-x).primeFactorsList.length = 4 := by omega
  rcases hc with hc | hc | hc | hc <;> rw [hc] <;> norm_num <;> ring

theorem Conjectures.Goldbach.RedSignedCountInversion : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let W (n : ℕ) := (Finset.range n).filter fun p => n < 3*p ∧ 3*p < 2*n
  let R (n : ℕ) := (W n).filter fun p => 1 < n-p ∧ n < (n-p).minFac^5
  let P (n : ℕ) := (R n).filter Nat.Prime
  let l (n : ℕ) := Real.log n
  let U (n : ℕ) := n / (3 * l n ^ 2) * ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ)
  let om (m : ℕ) := m.primeFactorsList.length
  let lam (m : ℕ) := (-1:ℝ)^om m
  let ad (m : ℕ) := m.primeFactorsList.countP fun q => decide (m.minFac*q^2 ≤ m)
  let wt (m : ℕ) : ℝ := (2 - (ad m:ℝ))*(1-lam m)
  let A (n : ℕ) := ∑ p ∈ P n, wt (n-p)
  let B (n : ℕ) := ∑ p ∈ P n, l p / l n
  let T (n : ℕ) := (P n).filter fun p => om (n-p) = 3
  let loss (n : ℕ) := ((T n).filter fun p => ad (n-p) = 3).card
  let band (m : ℕ) (n : ℕ) : ℕ :=
    if m.minFac^40 ≤ n^9 then 0 else if m.minFac^4 ≤ n then 1 else 2
  let tri (n j : ℕ) := ((T n).filter fun p => band (n-p) n = j).card
  let cut (n : ℕ) := Nat.sqrt (Nat.sqrt n)
  let v (n x : ℕ) := ∑ d ∈ x.divisors.filter (· ≤ cut n),
    (ArithmeticFunction.moebius d : ℝ) * (l (x/d) - ∑ e ∈ (x/d).divisors.filter (· ≤ cut n), ArithmeticFunction.vonMangoldt e)
  let a (n d : ℕ) := ∑ k ∈ d.divisors.filter (cut n < ·), (ArithmeticFunction.moebius k : ℝ)
  let I₁ (n : ℕ) := ∑ x ∈ R n, v n x * lam (n-x) / l n
  let I₂ (n : ℕ) := ∑ x ∈ R n, ∑ e ∈ x.divisors.filter (cut n < ·),
    a n (x/e) * ArithmeticFunction.vonMangoldt e * lam (n-x) / l n
  let pp (n : ℕ) := ∑ x ∈ (R n).filter (fun x => ¬ x.Prime), ArithmeticFunction.vonMangoldt x
  let pair (n : ℕ) := ((P n).filter fun p => (n-p).Prime).card
  let Y (n : ℕ) := ∑ x ∈ P n, lam (n-x) * (l x/l n)
  let Z (n : ℕ) := ∑ x ∈ (P n).filter (fun x => (n-x).Prime), l x/l n
  let D (n : ℕ) := ∑ x ∈ T n, l x/l n
  let E (n : ℕ) := pp n / l n
  exact Ev fun n => ∀ b : ℝ, (Y n + 2*D n ≤ b ↔ B n - b ≤ 2*Z n)) := by
  classical
  refine ⟨40003, le_rfl, ?_⟩
  intro n _ _ b
  let S := (((Finset.range n).filter (fun p => n < 3*p ∧ 3*p < 2*n)).filter
    (fun p => 1 < n-p ∧ n < (n-p).minFac^5)).filter Nat.Prime
  let w := fun x : ℕ => Real.log x / Real.log n
  have hS : ∀ x ∈ S, 1 < n - x ∧ n < (n-x).minFac ^ 5 := by
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  change (∑ x ∈ S, (-1 : ℝ) ^ (n-x).primeFactorsList.length * w x) +
      2 * (∑ x ∈ S.filter (fun x => (n-x).primeFactorsList.length = 3), w x) ≤ b ↔
    (∑ x ∈ S, w x) - b ≤ 2 * (∑ x ∈ S.filter (fun x => (n-x).Prime), w x)
  rw [roughSumIdentity n S hS w]
  constructor <;> intro h <;> linarith
