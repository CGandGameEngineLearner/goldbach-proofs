import Mathlib



theorem Conjectures.Collatz.BoostTransfer : (by
  classical
  exact (let G : ℕ → ℕ → ℕ → ℕ := fun k => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1) (fun h g n z => ∑ b ∈ Finset.Icc 1 n, if (2 ^ b * z) % 3 = 1 ∧ (h = 0 ∨ (2 ^ b * z) % 9 ≠ 1) then g (n - b) ((2 ^ b * z - 1) / 3) else 0) k; ∀ n t k D p q z : ℕ, 0 < D → D ≤ k → k ≤ n → z % 3 ≠ 0 → (∀ s u : ℕ, s ≤ n - (k - D) → u % 3 ≠ 0 → p * G D s u ≤ q * G D (s + t) u) → p * G k n z ≤ q * G k (n + t) z)) := by
  intro G n t k D p q z hD hk hkn hz hyp
  clear hkn
  induction k, hk using Nat.le_induction generalizing n z with
  | base => exact hyp n z (by omega) hz
  | succ k hk ih =>
    change p * (∑ b ∈ Finset.Icc 1 n, if (2^b*z) % 3 = 1 ∧ (k = 0 ∨ (2^b*z) % 9 ≠ 1)
      then G k (n-b) ((2^b*z-1)/3) else 0) ≤ q * (∑ b ∈ Finset.Icc 1 (n+t),
        if (2^b*z) % 3 = 1 ∧ (k = 0 ∨ (2^b*z) % 9 ≠ 1) then G k (n+t-b) ((2^b*z-1)/3) else 0)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc (le_refl 1) (Nat.le_add_right n t)))
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨hb,hbn⟩ := Finset.mem_Icc.mp hb
    split_ifs with h
    · rw [show n+t-b = n-b+t by omega]
      have u : ((2^b*z-1)/3) % 3 ≠ 0 := by omega
      exact ih _ _ u fun s v hs hv => hyp s v (by omega) hv
    · simp
