import Mathlib

theorem Conjectures.Goldbach.PowTwoGoldbachFiniteExceptions : (by
  classical
  exact let G := fun n : ℕ => ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2^n; ((∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → G n) ↔ {n : ℕ | 2 ≤ n ∧ ¬ G n}.Finite)) := by
  dsimp only
  constructor
  · rintro ⟨N, -, hall⟩
    refine (Set.finite_lt_nat N).subset ?_
    rintro n ⟨-, hnot⟩
    by_contra h
    exact hnot (hall n (Nat.le_of_not_lt h))
  · intro hfin
    let S := hfin.toFinset
    refine ⟨max 2 (S.sup id + 1), le_max_left _ _, ?_⟩
    intro n hn
    by_contra hnot
    have hmem : n ∈ S := hfin.mem_toFinset.mpr ⟨le_trans (le_max_left _ _) hn, hnot⟩
    have hle : n ≤ S.sup id := Finset.le_sup (f := id) hmem
    have : S.sup id + 1 ≤ n := le_trans (le_max_right _ _) hn
    omega
