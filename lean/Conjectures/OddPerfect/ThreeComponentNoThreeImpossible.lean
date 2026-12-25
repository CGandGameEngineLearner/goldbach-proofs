import Mathlib

private lemma shortSum {p : ℕ} (hp : 5 ≤ p) (a : ℕ) :
    4 * (∑ i ∈ Finset.range (a+1), p^i) < 5*p^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h := Nat.mul_le_mul_left (p^a) hp
    omega

theorem Conjectures.OddPerfect.ThreeComponentNoThreeImpossible : (∀ p a q b r c : ℕ, Nat.Prime p → p % 4 = 1 → a % 4 = 1 → Nat.Prime q → 5 ≤ q → 2 ≤ b → b % 2 = 0 → Nat.Prime r → 5 ≤ r → 2 ≤ c → c % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), q ^ i) * (∑ i ∈ Finset.range (c + 1), r ^ i) ≠ 2 * p ^ a * q ^ b * r ^ c) := by
  intro p a q b r c hp h _ _ hq _ _ _ hr _ _
  have p5 : 5 ≤ p := by have := hp.two_le; omega
  have h1 := Nat.mul_lt_mul_of_lt_of_lt (shortSum p5 a) (shortSum hq b)
  have h2 := Nat.mul_lt_mul_of_lt_of_lt h1 (shortSum hr c)
  intro eq
  rw [show ∀ x y z : ℕ, (4*x)*(4*y)*(4*z) = 64*(x*y*z) by intros; ring, eq] at h2
  linarith only [h2, Nat.zero_le (p^a*q^b*r^c)]
