import Mathlib



theorem Conjectures.Collatz.MomentFutureRecords : (by
  classical
  exact ∀ (C : ℕ → ℝ) (L a : ℝ), 1 < a → a < L →
      C 0 = 1 → (∀ s j, C (s + j) ≤ C s * C j) →
      (∀ n, L ^ n ≤ C n) → ∀ N : ℕ,
      (N : ℝ) * Real.log (L / a) ≤
        (((Finset.range N).filter (fun s => ∀ h : ℕ, C s * a ^ h ≤ C (s + h))).card : ℝ) *
          Real.log (C 1 / a)) := by
  classical
  intro C L a ha hL h0 sub low N
  have pa : 0 < a := by linarith
  have pL : 0 < L := pa.trans hL
  have pos (i) : 0 < C i := lt_of_lt_of_le (pow_pos pL i) (low i)
  let good := fun s => ∀ h : ℕ, C s * a^h ≤ C (s+h)
  let k := fun n => ((Finset.range n).filter good).card
  have step : 0 ≤ Real.log (C 1 / a) := Real.log_nonneg ((one_le_div pa).2
    (hL.le.trans (by simpa using low 1)))
  have cost (n : ℕ) : ∃ m ≥ n, Real.log (C m) - m * Real.log a ≤ k n * Real.log (C 1 / a) := by
    induction n with
    | zero => exact ⟨0,le_rfl,by simp [h0,k]⟩
    | succ n ih =>
      obtain ⟨m,hm,b⟩ := ih
      by_cases he : n = m
      · subst m
        by_cases g : good n
        · refine ⟨n+1,le_rfl,?_⟩
          have ek : k (n+1) = k n + 1 := by simp [k, Finset.range_add_one,Finset.filter_insert,g]
          have u := Real.log_le_log (pos _) (sub n 1)
          rw [Real.log_mul (pos n).ne' (pos 1).ne'] at u
          rw [ek,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one]
          rw [Real.log_div (pos 1).ne' pa.ne'] at b ⊢
          linarith
        · unfold good at g
          push Not at g
          obtain ⟨h,hb⟩ := g
          have hpos : h ≠ 0 := by rintro rfl; simp at hb
          have ek : k (n+1) = k n := by
            have ng : ¬ good n := fun t => hb.not_ge (t h)
            simp [k,Finset.range_add_one,Finset.filter_insert,ng]
          have u := Real.log_le_log (pos _) hb.le
          rw [Real.log_mul (pos n).ne' (pow_pos pa h).ne',Real.log_pow] at u
          exact ⟨n+h,by omega,by rw [ek,Nat.cast_add]; linarith⟩
      · refine ⟨m,by omega,b.trans (mul_le_mul_of_nonneg_right ?_ step)⟩
        exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter good
          (Finset.range_mono (Nat.le_succ n))))
  obtain ⟨m,hm,b⟩ := cost N
  have lb := Real.log_le_log (pow_pos pL m) (low m)
  rw [Real.log_pow] at lb
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm : (N : ℝ) ≤ m)
    (Real.log_nonneg ((one_le_div pa).2 hL.le))
  apply h.trans
  rw [Real.log_div pL.ne' pa.ne']
  exact le_trans (by linarith : (m:ℝ) * (Real.log L - Real.log a) ≤ Real.log (C m) - m * Real.log a) b
