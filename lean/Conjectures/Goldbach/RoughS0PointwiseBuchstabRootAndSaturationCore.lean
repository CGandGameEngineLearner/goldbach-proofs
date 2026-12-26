import Mathlib

theorem Conjectures.Goldbach.RoughS0PointwiseBuchstabRootAndSaturationCore : (by
  classical
  exact
    (let th1 : ℝ → ℝ := fun t => 1 - (7 / 32 + 3 * t) / 2;
      (th1 (19 / 96) = 19 / 32 ∧ (th1 (19 / 96) - 19 / 96) / (19 / 96) = 2) ∧
      (∀ t : ℝ, 25 / 128 < t → t < 19 / 96 → 2 < (th1 t - t) / t)) ∧
    (∀ s : ℝ, 1 / 3 ≤ s → s ≤ 1 / 2 →
      let thII : ℝ := min (1 - s) ((57 / 32 + 3 * s) / 5)
      (thII ≤ 153 / 256 ∧ 512 / 153 ≤ 2 / thII) ∧
      (s = 103 / 256 → thII = 153 / 256 ∧ 2 / thII = 512 / 153) ∧
      (2 / thII < 3404 / 1000 ↔ 31493 / 81696 < s ∧ s < 351 / 851)) ∧
    ((9 / 10000 : ℝ) <
      ∫ t in (25 / 128 : ℝ)..(19 / 96 : ℝ),
        2 * Real.log (((1 - (7 / 32 + 3 * t) / 2 - t) / t) - 1) /
          (t * (1 - (7 / 32 + 3 * t) / 2 - t))) ∧
    ((512 / 153 : ℝ) < 3404 / 1000 ∧
      1 + (439 / 1000 : ℝ) / (1 - 439 / 1000) < 17826 / 10000 ∧
      1 + (439 / 1000 : ℝ) / (1 - 439 / 1000) < 1 + (4394 / 10000 : ℝ) / (1 - 4394 / 10000))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    dsimp only
    refine ⟨by norm_num, ?_⟩
    intro t ht1 ht2
    rw [lt_div_iff₀ (by linarith)]
    linarith
  · -- Part 2
    intro s hs1 hs2
    dsimp only
    have hth_pos : 0 < min (1 - s) ((57 / 32 + 3 * s) / 5) := by
      exact lt_min (by linarith) (by linarith)
    have hth_le : min (1 - s) ((57 / 32 + 3 * s) / 5) ≤ 153 / 256 := by
      by_cases h : s ≤ 103 / 256
      · exact (min_le_right _ _).trans (by linarith)
      · exact (min_le_left _ _).trans (by linarith)
    refine ⟨⟨hth_le, ?_⟩, ?_, ?_⟩
    · rw [le_div_iff₀ hth_pos]
      linarith
    · intro hs
      subst hs
      norm_num
    · rw [div_lt_iff₀ hth_pos]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · by_contra hs_le
          have hs_le' : s ≤ 31493 / 81696 := not_lt.mp hs_le
          have hmin : min (1 - s) ((57 / 32 + 3 * s) / 5) ≤ (57 / 32 + 3 * s) / 5 := min_le_right _ _
          linarith
        · by_contra hs_ge
          have hs_ge' : 351 / 851 ≤ s := not_lt.mp hs_ge
          have hmin : min (1 - s) ((57 / 32 + 3 * s) / 5) ≤ 1 - s := min_le_left _ _
          linarith
      · rintro ⟨hl, hr⟩
        have : 2 / (3404 / 1000 : ℝ) < min (1 - s) ((57 / 32 + 3 * s) / 5) :=
          lt_min (by linarith) (by linarith)
        linarith
  · -- Part 3
    let a : ℝ := 25 / 128
    let m : ℝ := 151 / 768
    let b : ℝ := 19 / 96
    let A : ℝ → ℝ := fun t => ((1 - (7 / 32 + 3 * t) / 2 - t) / t) - 1
    let D : ℝ → ℝ := fun t => t * (1 - (7 / 32 + 3 * t) / 2 - t)
    let f : ℝ → ℝ := fun t => 2 * Real.log (A t) / D t
    have ham : a ≤ m := by norm_num [a, m]
    have hmb : m ≤ b := by norm_num [m, b]
    have hA_ge_one : ∀ t ∈ Set.Icc a b, 1 ≤ A t := by
      intro t ⟨ht1, ht2⟩
      have ht_pos : 0 < t := by norm_num [a] at ht1; linarith
      dsimp only [A]
      have : (2 : ℝ) ≤ (1 - (7 / 32 + 3 * t) / 2 - t) / t := by
        rw [le_div_iff₀ ht_pos]
        norm_num [b] at ht2
        linarith
      linarith
    have hD_pos : ∀ t ∈ Set.Icc a b, 0 < D t := by
      intro t ⟨ht1, ht2⟩
      dsimp only [D]
      norm_num [a, b] at ht1 ht2
      nlinarith
    have hcont : ContinuousOn f (Set.Icc a b) := by
      intro t ht
      have ht_ne : t ≠ 0 := by
        have ht1 := ht.1
        norm_num [a] at ht1
        linarith
      have hA_ne : A t ≠ 0 := by
        have := hA_ge_one t ht
        linarith
      have hD_ne : D t ≠ 0 := (hD_pos t ht).ne'
      have hAc : ContinuousAt A t := by
        dsimp only [A]
        fun_prop (disch := assumption)
      have hDc : ContinuousAt D t := by
        dsimp only [D]
        fun_prop
      have hfc : ContinuousAt f t := by
        dsimp only [f]
        exact (continuousAt_const.mul (hAc.log hA_ne)).div hDc hD_ne
      exact hfc.continuousWithinAt
    have hint_am : IntervalIntegrable f MeasureTheory.volume a m :=
      (hcont.mono (Set.Icc_subset_Icc_right hmb)).intervalIntegrable_of_Icc ham
    have hint_mb : IntervalIntegrable f MeasureTheory.volume m b :=
      (hcont.mono (Set.Icc_subset_Icc_left ham)).intervalIntegrable_of_Icc hmb
    have hsplit : (∫ t in a..b, f t) = (∫ t in a..m, f t) + (∫ t in m..b, f t) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_am hint_mb).symm
    have hmb_nonneg : 0 ≤ ∫ t in m..b, f t := by
      apply intervalIntegral.integral_nonneg hmb
      intro t ht
      have htab : t ∈ Set.Icc a b := ⟨ham.trans ht.1, ht.2⟩
      dsimp only [f]
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (hA_ge_one t htab)))
        (hD_pos t htab).le
    let c : ℝ := 2 * (9 / 311) / D a
    have hbound : ∀ t ∈ Set.Icc a m, c ≤ f t := by
      intro t ⟨ht1, ht2⟩
      have htab : t ∈ Set.Icc a b := ⟨ht1, ht2.trans hmb⟩
      have ht_pos : 0 < t := by norm_num [a] at ht1; linarith
      have hA_ge : (311 / 302 : ℝ) ≤ A t := by
        dsimp only [A]
        rw [show (311 / 302 : ℝ) = (613 / 302) - 1 by norm_num, sub_le_sub_iff_right,
          le_div_iff₀ ht_pos]
        norm_num [m] at ht2
        linarith
      have hlog : (9 / 311 : ℝ) ≤ Real.log (A t) := by
        have hpos : 0 < A t := by linarith
        have hinv : (A t)⁻¹ ≤ (302 / 311 : ℝ) := by
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 311 / 302) hA_ge
          norm_num at this
          linarith
        have h1 := Real.one_sub_inv_le_log_of_pos hpos
        linarith
      have hD_le : D t ≤ D a := by
        dsimp only [D]
        norm_num [a, m] at ht1 ht2 ⊢
        nlinarith
      have hDa_pos : 0 < D a := hD_pos a ⟨le_rfl, ham.trans hmb⟩
      dsimp only [c, f]
      exact div_le_div₀ (mul_nonneg (by norm_num) (by linarith)) (by linarith) (hD_pos t htab) hD_le
    have ham_ge : (m - a) * c ≤ ∫ t in a..m, f t := by
      have hconst : (∫ _ in a..m, c) = (m - a) * c := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hconst]
      exact intervalIntegral.integral_mono_on ham intervalIntegrable_const hint_am hbound
    have hnum : (9 / 10000 : ℝ) < (m - a) * c := by
      dsimp only [a, m, c, D]
      norm_num
    change (9 / 10000 : ℝ) < ∫ t in a..b, f t
    rw [hsplit]
    exact lt_of_lt_of_le hnum (ham_ge.trans (le_add_of_nonneg_right hmb_nonneg))
  · -- Part 4
    norm_num
