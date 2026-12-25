import Mathlib

theorem Conjectures.OddPerfect.EulerComponentAbundancyBound : (∀ p a : ℕ, Nat.Prime p → p % 4 = 1 → a % 4 = 1 → 4 * (∑ i ∈ Finset.range (a + 1), p ^ i) ≤ 5 * p ^ a ∧ p ^ a < ∑ i ∈ Finset.range (a + 1), p ^ i) := by
  intro p a hp hp4 ha4
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have key : ∀ a : ℕ, 4 * (∑ i ∈ Finset.range (a + 1), p ^ i) ≤ 5 * p ^ a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.sum_range_succ]
      have h1 : 5 * p ^ a ≤ p ^ (a + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hp5
      nlinarith [ih, h1, pow_pos (show 0 < p by omega) a]
  refine ⟨key a, ?_⟩
  have ha1 : 1 ≤ a := by omega
  rw [Finset.sum_range_succ]
  have hmem : 0 ∈ Finset.range a := Finset.mem_range.mpr ha1
  have hle : p ^ 0 ≤ ∑ i ∈ Finset.range a, p ^ i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le _) hmem
  simp at hle
  omega
