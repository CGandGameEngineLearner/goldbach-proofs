import Mathlib

-- child 1 zh: 长窗情形（2H ≤ X）上的同一结论，自带常数 B1, C1 与阈值 T1。
-- child 1 en: The same conclusion on long windows (2H <= X), with its own constants B1, C1 and threshold T1.
-- child 2 zh: 短窗情形（X < 2H）上的同一结论，自带常数 B2, C2 与阈值 T2。
-- child 2 en: The same conclusion on short windows (X < 2H), with its own constants B2, C2 and threshold T2.

theorem Conjectures.Cuts.Cut2390b98ab2ab5390b463c3b1
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → x7 ^ (2 : ℕ) ≤ x6 → (2 : ℕ) * x7 ≤ x6 → ↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3 ≤ ↑x7 → ↑{x12 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card ≤ x4 * ↑x7 / Real.log ↑x6 ^ x1)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → x7 ^ (2 : ℕ) ≤ x6 → x6 < (2 : ℕ) * x7 → ↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3 ≤ ↑x7 → ↑{x12 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card ≤ x4 * ↑x7 / Real.log ↑x6 ^ x1) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → x7 ^ (2 : ℕ) ≤ x6 → ↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3 ≤ ↑x7 → ↑{x12 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card ≤ x4 * ↑x7 / Real.log ↑x6 ^ x1) := by
  intro A hA
  obtain ⟨B1, C1, hB1, hC1, T1, hT1⟩ := h₁ A hA
  obtain ⟨B2, C2, hB2, hC2, T2, hT2⟩ := h₂ A hA
  refine ⟨max B1 B2, max C1 C2, lt_of_lt_of_le hB1 (le_max_left _ _),
    lt_of_lt_of_le hC1 (le_max_left _ _), max (max T1 T2) 3, ?_⟩
  intro X H hTX hHX hH2 hpre
  have hX1 : T1 ≤ X :=
    le_trans (le_trans (le_max_left T1 T2) (le_max_left (max T1 T2) 3)) hTX
  have hX2 : T2 ≤ X :=
    le_trans (le_trans (le_max_right T1 T2) (le_max_left (max T1 T2) 3)) hTX
  have hCmax : (0 : ℝ) < max C1 C2 := lt_of_lt_of_le hC1 (le_max_left _ _)
  by_cases hX3 : 3 ≤ X
  · have hXR : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
      rw [Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < (X : ℝ))]
      linarith [Real.exp_one_lt_three]
    have hpre1 : (X : ℝ) ^ (7 / 120 : ℝ) * Real.log (X : ℝ) ^ B1 ≤ (H : ℝ) := by
      have hmono : Real.log (X : ℝ) ^ B1 ≤ Real.log (X : ℝ) ^ max B1 B2 :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left B1 B2)
      have hnn : (0 : ℝ) ≤ (X : ℝ) ^ (7 / 120 : ℝ) := Real.rpow_nonneg (by positivity) _
      exact le_trans (mul_le_mul_of_nonneg_left hmono hnn) hpre
    have hpre2 : (X : ℝ) ^ (7 / 120 : ℝ) * Real.log (X : ℝ) ^ B2 ≤ (H : ℝ) := by
      have hmono : Real.log (X : ℝ) ^ B2 ≤ Real.log (X : ℝ) ^ max B1 B2 :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right B1 B2)
      have hnn : (0 : ℝ) ≤ (X : ℝ) ^ (7 / 120 : ℝ) := Real.rpow_nonneg (by positivity) _
      exact le_trans (mul_le_mul_of_nonneg_left hmono hnn) hpre
    have hL : (0 : ℝ) < Real.log (X : ℝ) ^ A := Real.rpow_pos_of_pos (by linarith) A
    have hstep : C1 * (H : ℝ) / Real.log (X : ℝ) ^ A ≤
        max C1 C2 * (H : ℝ) / Real.log (X : ℝ) ^ A := by
      have hmul : C1 * (H : ℝ) ≤ max C1 C2 * (H : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left C1 C2) (by positivity)
      exact div_le_div_of_nonneg_right hmul hL.le
    have hstep2 : C2 * (H : ℝ) / Real.log (X : ℝ) ^ A ≤
        max C1 C2 * (H : ℝ) / Real.log (X : ℝ) ^ A := by
      have hmul : C2 * (H : ℝ) ≤ max C1 C2 * (H : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right C1 C2) (by positivity)
      exact div_le_div_of_nonneg_right hmul hL.le
    by_cases hbig : 2 * H ≤ X
    · exact le_trans (hT1 X H hX1 hHX hH2 hbig hpre1) hstep
    · have hsmall : X < 2 * H := by omega
      exact le_trans (hT2 X H hX2 hHX hH2 hsmall hpre2) hstep2
  · have hXle : X ≤ 2 := by omega
    have hempty : (Finset.Icc (X - H) X).filter (fun x12 => (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro a ha hcon
      rw [Finset.mem_Icc] at ha
      omega
    have hlog0 : (0 : ℝ) ≤ Real.log (X : ℝ) := by
      rcases Nat.lt_or_ge X 1 with h | h
      · have hz : X = 0 := by omega
        subst hz
        simp
      · exact Real.log_nonneg (by exact_mod_cast h)
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg hCmax.le (by positivity)) (Real.rpow_nonneg hlog0 A)
