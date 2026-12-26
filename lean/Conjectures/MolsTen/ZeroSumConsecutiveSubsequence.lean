import Mathlib

theorem Conjectures.MolsTen.ZeroSumConsecutiveSubsequence : ∀ (n : ℕ) (a : ℕ → ℤ), 0 < n → ∃ i j : ℕ, i < j ∧ j ≤ n ∧ (n : ℤ) ∣ ∑ k ∈ Finset.Ico i j, a k := by
  intro n a hn
  haveI : NeZero n := ⟨ne_of_gt hn⟩
  set S : ℕ → ℤ := fun t => ∑ k ∈ Finset.range t, a k with hS
  set f : Fin (n + 1) → ZMod n := fun t => (S t.val : ZMod n) with hf
  have hcard : Fintype.card (ZMod n) < Fintype.card (Fin (n + 1)) := by
    simp [ZMod.card n]
  obtain ⟨u, v, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hval : u.val ≠ v.val := fun h => hne (Fin.ext h)
  have key : ∀ i j : ℕ, i < j → j ≤ n → (S i : ZMod n) = (S j : ZMod n) →
      ∃ i' j' : ℕ, i' < j' ∧ j' ≤ n ∧ (n : ℤ) ∣ ∑ k ∈ Finset.Ico i' j', a k := by
    intro i j hij hjn hEq'
    refine ⟨i, j, hij, hjn, ?_⟩
    have hsum : ∑ k ∈ Finset.Ico i j, a k = S j - S i := by
      rw [hS]
      exact Finset.sum_Ico_eq_sub a (le_of_lt hij)
    rw [hsum]
    have hzero : ((S j - S i : ℤ) : ZMod n) = 0 := by
      rw [Int.cast_sub, ← hEq']
      simp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (S j - S i) n).mp hzero
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · exact key u.val v.val hlt (Nat.le_of_lt_succ v.isLt) hEq
  · exact key v.val u.val hgt (Nat.le_of_lt_succ u.isLt) hEq.symm
