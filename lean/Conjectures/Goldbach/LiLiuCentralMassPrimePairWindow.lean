import Mathlib

theorem Conjectures.Goldbach.LiLiuCentralMassPrimePairWindow : (∀ N m : ℕ,
  64 ≤ N → Even N → 1 ≤ m → m < N →
  (3 : ℝ) / 8 ≤ (m : ℝ) / (N : ℝ) → (m : ℝ) / (N : ℝ) ≤ (5 : ℝ) / 8 →
  Nat.Prime m → Nat.Prime (N - m) →
  3 * N ≤ 8 * m ∧ 8 * m ≤ 5 * N ∧
  3 * N ≤ 8 * (N - m) ∧ 8 * (N - m) ≤ 5 * N ∧
  Odd m ∧ Odd (N - m) ∧ m + (N - m) = N ∧
  (Nat.Coprime m (N - m) ∨ m = N - m) ∧
  (m = N - m → 2 * m = N) ∧
  9 * (N * N) ≤ 64 * (m * (N - m)) ∧
  64 * (m * (N - m)) ≤ 25 * (N * N) ∧
  0 < Real.log (m : ℝ) ∧ 0 < Real.log ((N - m) : ℝ) ∧
  0 < Real.log (m : ℝ) * Real.log ((N - m) : ℝ) ∧
  (∀ r : ℕ, Nat.Prime r → r ∣ N → r = m → m = N - m) ∧
  (∀ r : ℕ, Nat.Prime r → r ∣ N → r = N - m → m = N - m)) := by
  intro N m hN _heven hm1 hmN hlo hhi hp hq
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1r : 3 * (N : ℝ) ≤ 8 * (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hlo (le_of_lt hNR)
    rw [div_mul_cancel₀ _ (ne_of_gt hNR)] at h
    linarith
  have h2r : 8 * (m : ℝ) ≤ 5 * (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hhi (le_of_lt hNR)
    rw [div_mul_cancel₀ _ (ne_of_gt hNR)] at h
    linarith
  have h1 : 3 * N ≤ 8 * m := by
    have h : ((3 * N : ℕ) : ℝ) ≤ ((8 * m : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  have h2 : 8 * m ≤ 5 * N := by
    have h : ((8 * m : ℕ) : ℝ) ≤ ((5 * N : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  have hsum : m + (N - m) = N := by omega
  have h3 : 3 * N ≤ 8 * (N - m) := by omega
  have h4 : 8 * (N - m) ≤ 5 * N := by omega
  have hm24 : 24 ≤ m := by omega
  have hk24 : 24 ≤ N - m := by omega
  have hodd1 : Odd m := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact Nat.odd_iff.mpr h
  have hodd2 : Odd (N - m) := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact Nat.odd_iff.mpr h
  have hcop : Nat.Coprime m (N - m) ∨ m = N - m := by
    by_cases h : m = N - m
    · exact Or.inr h
    · exact Or.inl ((Nat.coprime_primes hp hq).mpr h)
  have hdiag : m = N - m → 2 * m = N := by
    intro h
    omega
  have hprod1 : 9 * (N * N) ≤ 64 * (m * (N - m)) := by
    have h := Nat.mul_le_mul h1 h3
    calc 9 * (N * N) = (3 * N) * (3 * N) := by ring
      _ ≤ (8 * m) * (8 * (N - m)) := h
      _ = 64 * (m * (N - m)) := by ring
  have hprod2 : 64 * (m * (N - m)) ≤ 25 * (N * N) := by
    have h := Nat.mul_le_mul h2 h4
    calc 64 * (m * (N - m)) = (8 * m) * (8 * (N - m)) := by ring
      _ ≤ (5 * N) * (5 * N) := h
      _ = 25 * (N * N) := by ring
  have hlog1 : 0 < Real.log (m : ℝ) :=
    Real.log_pos (show (1 : ℝ) < (m : ℝ) by exact_mod_cast (by omega : 1 < m))
  have hlog2 : 0 < Real.log ((N - m) : ℝ) := by
    apply Real.log_pos
    have h : (1 : ℝ) < ((N - m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 < N - m)
    rwa [Nat.cast_sub hmN.le] at h
  have hlog3 : 0 < Real.log (m : ℝ) * Real.log ((N - m) : ℝ) :=
    mul_pos hlog1 hlog2
  have hr1 : ∀ r : ℕ, Nat.Prime r → r ∣ N → r = m → m = N - m := by
    intro r _hr hrN hrm
    rw [hrm] at hrN
    have hdvd : m ∣ N - m := by
      rcases hrN with ⟨a, ha⟩
      refine ⟨a - 1, ?_⟩
      rw [Nat.mul_sub, Nat.mul_one, ← ha]
    rcases hq.eq_one_or_self_of_dvd m hdvd with h | h
    · omega
    · exact h
  have hr2 : ∀ r : ℕ, Nat.Prime r → r ∣ N → r = N - m → m = N - m := by
    intro r _hr hrN hrm
    rw [hrm] at hrN
    have hdvd : N - m ∣ m := by
      rcases hrN with ⟨a, ha⟩
      refine ⟨a - 1, ?_⟩
      rw [Nat.mul_sub, Nat.mul_one, ← ha]
      omega
    rcases hp.eq_one_or_self_of_dvd (N - m) hdvd with h | h
    · omega
    · exact h.symm
  exact ⟨h1, h2, h3, h4, hodd1, hodd2, hsum, hcop, hdiag, hprod1, hprod2,
    hlog1, hlog2, hlog3, hr1, hr2⟩
