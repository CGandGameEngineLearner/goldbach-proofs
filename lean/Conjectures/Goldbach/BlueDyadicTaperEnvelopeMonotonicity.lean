import Mathlib

theorem Conjectures.Goldbach.BlueDyadicTaperEnvelopeMonotonicity : (∀ (X : ℝ) (f : ℕ → ℝ) (m n : ℕ),
  1 < X →
  (∀ k : ℕ, f k = if (k : ℝ) ≤ Real.sqrt X then 1
    else if (k : ℝ) ≤ X then Real.log (X / (k : ℝ)) / Real.log (Real.sqrt X)
    else 0) →
  m ≤ n →
  0 ≤ f n ∧ f n ≤ 1 ∧ f n ^ 2 ≤ f n ∧ f n * (1 - f n) ≥ 0 ∧
  ((n : ℝ) ≤ Real.sqrt X → f n = 1) ∧
  (X < (n : ℝ) → f n = 0) ∧
  (Real.sqrt X < (n : ℝ) → (n : ℝ) ≤ X → f n < 1) ∧
  f n ≤ f m ∧ 0 ≤ f m ∧ f m ≤ 1) := by
  intro X f m n hX hf hmn
  have hX0 : (0 : ℝ) < X := by linarith
  have hs1 : (1 : ℝ) < Real.sqrt X := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hX
    rwa [Real.sqrt_one] at h
  have hs0 : (0 : ℝ) < Real.sqrt X := by linarith
  have hlog : 0 < Real.log (Real.sqrt X) := Real.log_pos hs1
  have hsq : (Real.sqrt X) ^ 2 = X := Real.sq_sqrt (le_of_lt hX0)
  have hmid : ∀ k : ℕ, Real.sqrt X < (k : ℝ) → (k : ℝ) ≤ X →
      f k = Real.log (X / (k : ℝ)) / Real.log (Real.sqrt X) ∧
      0 ≤ f k ∧ f k < 1 := by
    intro k hk1 hk2
    have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
    have hfk : f k = Real.log (X / (k : ℝ)) / Real.log (Real.sqrt X) := by
      rw [hf k, if_neg (not_le.mpr hk1), if_pos hk2]
    have hXk1 : (1 : ℝ) ≤ X / (k : ℝ) := by
      rw [le_div_iff₀ hk0]
      simpa using hk2
    have hlog_nonneg : 0 ≤ Real.log (X / (k : ℝ)) :=
      Real.log_nonneg hXk1
    have hXk_pos : (0 : ℝ) < X / (k : ℝ) := div_pos hX0 hk0
    have hXk_lt : X / (k : ℝ) < Real.sqrt X := by
      rw [div_lt_iff₀ hk0]
      have h : Real.sqrt X * Real.sqrt X < Real.sqrt X * (k : ℝ) :=
        mul_lt_mul_of_pos_left hk1 hs0
      have h2 : Real.sqrt X * Real.sqrt X = X := by
        rw [← sq]; exact hsq
      linarith
    have hlog_lt : Real.log (X / (k : ℝ)) < Real.log (Real.sqrt X) :=
      Real.log_lt_log hXk_pos hXk_lt
    refine ⟨hfk, ?_, ?_⟩
    · rw [hfk]
      exact div_nonneg hlog_nonneg (le_of_lt hlog)
    · rw [hfk, div_lt_one hlog]
      exact hlog_lt
  have hval : ∀ k : ℕ, 0 ≤ f k ∧ f k ≤ 1 ∧
      ((k : ℝ) ≤ Real.sqrt X → f k = 1) ∧
      (X < (k : ℝ) → f k = 0) ∧
      (Real.sqrt X < (k : ℝ) → (k : ℝ) ≤ X → f k < 1) := by
    intro k
    have hfirst : (k : ℝ) ≤ Real.sqrt X → f k = 1 := by
      intro hk
      rw [hf k, if_pos hk]
    have hlast : X < (k : ℝ) → f k = 0 := by
      intro hk
      have h1 : ¬ (k : ℝ) ≤ Real.sqrt X := by
        intro hle
        have hsX : Real.sqrt X ≤ X := by nlinarith [hsq, hs1]
        linarith
      rw [hf k, if_neg h1, if_neg (not_le.mpr hk)]
    have hmidk : Real.sqrt X < (k : ℝ) → (k : ℝ) ≤ X → f k < 1 :=
      fun h1 h2 => (hmid k h1 h2).2.2
    have hb : 0 ≤ f k ∧ f k ≤ 1 := by
      by_cases h1 : (k : ℝ) ≤ Real.sqrt X
      · rw [hfirst h1]; constructor <;> norm_num
      · by_cases h2 : (k : ℝ) ≤ X
        · have h := hmid k (not_le.mp h1) h2
          exact ⟨h.2.1, le_of_lt h.2.2⟩
        · rw [hlast (not_le.mp h2)]; constructor <;> norm_num
    exact ⟨hb.1, hb.2, hfirst, hlast, hmidk⟩
  have hn := hval n
  have hm := hval m
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hmono : f n ≤ f m := by
    by_cases hn1 : (n : ℝ) ≤ Real.sqrt X
    · have hm1 : (m : ℝ) ≤ Real.sqrt X := le_trans hmnR hn1
      rw [hn.2.2.1 hn1, hm.2.2.1 hm1]
    · by_cases hn2 : (n : ℝ) ≤ X
      · have hns : Real.sqrt X < (n : ℝ) := not_le.mp hn1
        by_cases hm1 : (m : ℝ) ≤ Real.sqrt X
        · rw [hm.2.2.1 hm1]
          exact hn.2.1
        · have hms : Real.sqrt X < (m : ℝ) := not_le.mp hm1
          have hm2 : (m : ℝ) ≤ X := le_trans hmnR hn2
          have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
          have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
          rw [(hmid n hns hn2).1, (hmid m hms hm2).1]
          have h : X / (n : ℝ) ≤ X / (m : ℝ) :=
            div_le_div_of_nonneg_left (le_of_lt hX0) hm0 hmnR
          have hlogle : Real.log (X / (n : ℝ)) ≤ Real.log (X / (m : ℝ)) :=
            Real.log_le_log (div_pos hX0 hn0) h
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hlogle
            (inv_nonneg.mpr (le_of_lt hlog))
      · have hnX : X < (n : ℝ) := not_le.mp hn2
        rw [hn.2.2.2.1 hnX]
        exact hm.1
  refine ⟨hn.1, hn.2.1, ?_, ?_, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2,
    hmono, hm.1, hm.2.1⟩
  · nlinarith [hn.1, hn.2.1]
  · nlinarith [hn.1, hn.2.1]
