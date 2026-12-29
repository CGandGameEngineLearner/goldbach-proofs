import Mathlib

namespace Conjectures.Goldbach

theorem GlnBlindness :
    (by classical exact ∀ N : ℕ, 6 ≤ N → Even N →
      ∃ (x y : ℕ → ℝ) (σ : Equiv.Perm ℕ),
        (∀ n, σ n ≤ N ↔ n ≤ N) ∧ (∀ n, y n = x (σ n)) ∧
        (∀ n, x n = 0 ∨ x n = 1) ∧ (∀ n, x n = 1 → n.Prime) ∧
        (∀ k : ℕ, (∑ n ∈ (Finset.range (N + 1)), x n ^ k) =
          ∑ n ∈ (Finset.range (N + 1)), y n ^ k) ∧
        (∑ n ∈ (Finset.range (N + 1)), x n * x (N-n)) = 0 ∧
        (∑ n ∈ (Finset.range (N + 1)), y n * y (N-n)) = 1) := by
  classical
  intro N hN hEven
  let m : ℕ := N / 2
  let σ : Equiv.Perm ℕ := Equiv.swap 2 m
  let x : ℕ → ℝ := fun n => if n = 2 then 1 else 0
  let y : ℕ → ℝ := fun n => x (σ n)
  have h2m : 2 * m = N := Nat.two_mul_div_two_of_even hEven
  have hm2 : m ≠ 2 := by omega
  have hmN : m ≤ N := by omega
  have h2N : 2 ≤ N := by omega
  refine ⟨x, y, σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hσN : σ n ≤ N ↔ n ≤ N := by
      simp only [σ, Equiv.swap_apply_def]
      by_cases hn2 : n = 2
      · subst n
        simp [hmN, h2N]
      · by_cases hnm : n = m
        · subst n
          simp [hm2, hmN, h2N]
        · simp [hn2, hnm]
    exact hσN
  · intro n
    rfl
  · intro n
    unfold x
    split_ifs <;> simp
  · intro n hn
    have hn2 : n = 2 := by
      by_contra h
      simp [x, h] at hn
    rw [hn2]
    exact Nat.prime_two
  · intro k
    by_cases hk : k = 0
    · subst k
      simp [x, y]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hx1 : (∑ n ∈ Finset.range (N + 1), x n ^ k) = 1 := by
        rw [Finset.sum_eq_single 2]
        · simp [x]
        · intro b hb hb2
          simp [x, hb2, zero_pow hk]
        · intro hnot
          exfalso
          apply hnot
          simp only [Finset.mem_range]
          omega
      have hy1 : (∑ n ∈ Finset.range (N + 1), y n ^ k) = 1 := by
        rw [Finset.sum_eq_single m]
        · have hσm : σ m = 2 := by simp [σ]
          simp [y, x, hσm]
        · intro b hb hbm
          have hσb : σ b ≠ 2 := by
            intro h
            apply hbm
            simpa [σ] using congrArg σ h
          simp [y, x, hσb, zero_pow hk]
        · intro hnot
          exfalso
          apply hnot
          simp only [Finset.mem_range]
          omega
      rw [hx1, hy1]
  · apply Finset.sum_eq_zero
    intro n hn
    by_cases h2 : n = 2
    · subst n
      have hN2 : N - 2 ≠ 2 := by omega
      simp [x, hN2]
    · simp [x, h2]
  · rw [Finset.sum_eq_single m]
    · have hNm : N - m = m := by omega
      have hσm : σ m = 2 := by simp [σ]
      simp [y, x, hNm, hσm]
    · intro b hb hbm
      have hσb : σ b ≠ 2 := by
        intro h
        apply hbm
        simpa [σ] using congrArg σ h
      simp [y, x, hσb]
    · intro hnot
      exfalso
      apply hnot
      simp only [Finset.mem_range]
      omega

end Conjectures.Goldbach
