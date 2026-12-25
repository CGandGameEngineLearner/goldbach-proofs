import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Parity

private lemma pow_mod_four_of_mod_one (p n : ℕ) (hp : p % 4 = 1) :
    p ^ n % 4 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih, hp]

private lemma sum_pow_mod_four_of_mod_one (p a : ℕ) (hp : p % 4 = 1) :
    (∑ i ∈ Finset.range (a + 1), p ^ i) % 4 = (a + 1) % 4 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, pow_mod_four_of_mod_one p (a + 1) hp]
    omega

private lemma pow_mod_four_of_mod_three (p n : ℕ) (hp : p % 4 = 3) :
    p ^ n % 4 = if n % 2 = 0 then 1 else 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih, hp]
    by_cases hn : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [hn, h1]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp [hn, h1]

private lemma sum_pow_mod_four_of_mod_three (p a : ℕ) (hp : p % 4 = 3) :
    (∑ i ∈ Finset.range (a + 1), p ^ i) % 4 = if a % 2 = 0 then 1 else 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, pow_mod_four_of_mod_three p (a + 1) hp]
    by_cases ha : a % 2 = 0
    · have h1 : (a + 1) % 2 ≠ 0 := by omega
      simp [ha, h1]
    · have h1 : (a + 1) % 2 = 0 := by omega
      simp [ha, h1]

theorem Conjectures.OddPerfect.EulerComponentModFour :
    (∀ p a : ℕ, Odd p →
      ((∑ i ∈ Finset.range (a + 1), p ^ i) % 4 = 2 ↔ p % 4 = 1 ∧ a % 4 = 1) ∧
      (Odd (∑ i ∈ Finset.range (a + 1), p ^ i) ↔ Even a)) := by
  intro p a hp
  rw [Nat.odd_iff] at hp
  rw [Nat.odd_iff, Nat.even_iff]
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with h1 | h3
  · have hsum := sum_pow_mod_four_of_mod_one p a h1
    refine ⟨?_, ?_⟩
    · constructor
      · intro h
        exact ⟨h1, by omega⟩
      · rintro ⟨_, ha⟩
        omega
    · constructor <;> intro h <;> omega
  · have hsum := sum_pow_mod_four_of_mod_three p a h3
    by_cases ha : a % 2 = 0
    · simp [ha] at hsum
      refine ⟨?_, ?_⟩
      · constructor
        · intro h; omega
        · rintro ⟨h1, _⟩; omega
      · constructor <;> intro h <;> omega
    · simp [ha] at hsum
      refine ⟨?_, ?_⟩
      · constructor
        · intro h; omega
        · rintro ⟨h1, _⟩; omega
      · constructor <;> intro h <;> omega
