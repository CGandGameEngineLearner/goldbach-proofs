import Mathlib

theorem partLit1 : (∀ (t : ℝ),
      let thKS : ℝ := 7 / 32
      let b1 : ℝ := (1 + t) / 2
      let b2 : ℝ := (1 - (3 / 2 - 2 * thKS) * t) / (1 + thKS)
      let b3 : ℝ := 1 - (thKS + 3 * t) / 2
      let th1 : ℝ := min b1 (min b2 b3)
      (0 ≤ t → t ≤ 25 / 128 → th1 = b1) ∧
      (25 / 128 ≤ t → t ≤ 57 / 224 → th1 = b3 ∧ 2 * t ≤ th1) ∧
      (57 / 224 ≤ t → th1 ≤ 2 * t)) := by
  intro t
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro _ ht
    apply min_eq_left
    apply le_min
    · rw [le_div_iff₀ (by norm_num)]
      linarith
    · linarith
  · intro hl hu
    have h : 1 - (7 / 32 + 3 * t) / 2 ≤ (1 - (3 / 2 - 2 * (7 / 32)) * t) / (1 + 7 / 32) := by
      rw [le_div_iff₀ (by norm_num)]
      linarith
    rw [min_eq_right h]
    have h' : 1 - (7 / 32 + 3 * t) / 2 ≤ (1 + t) / 2 := by linarith
    rw [min_eq_right h']
    exact ⟨rfl, by linarith⟩
  · intro ht
    exact (min_le_of_right_le (min_le_of_right_le (by linarith)))

private theorem litTwoIntegral : (∀ (a b t0 t1 : ℝ),
      0 < a → 0 < t0 → t0 ≤ t1 →
      (∀ t ∈ Set.Icc t0 t1, 0 < a - b * t) →
      (∫ t in t0..t1, 1 / (t * (a - b * t))) =
        (1 / a) * (Real.log (t1 / (a - b * t1)) - Real.log (t0 / (a - b * t0)))) := by
  intro a b t0 t1 ha h0 h01 hp
  have h1 := h0.trans_le h01
  rw [Real.log_div h1.ne' (hp t1 ⟨h01, le_rfl⟩).ne',
    Real.log_div h0.ne' (hp t0 ⟨le_rfl, h01⟩).ne', mul_sub]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (1 / a) * (Real.log t - Real.log (a - b * t)))
  · rw [Set.uIcc_of_le h01]
    intro t ht
    have ht0 := (h0.trans_le ht.1).ne'
    have hd := (hp t ht).ne'
    have hdv := (((hasDerivAt_id' t).log ht0).sub
      ((((hasDerivAt_id' t).const_mul b).const_sub a).log hd)).const_mul (1 / a)
    convert hdv using 1
    rw [mul_one, neg_div, sub_neg_eq_add, div_add_div _ _ ht0 hd]
    rw [show 1 * (a - b * t) + t * b = a by ring]
    field_simp [hd]
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h01]
    exact continuousOn_const.div
      (continuousOn_id.mul (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
      (fun t ht => (mul_pos (h0.trans_le ht.1) (hp t ht)).ne')

theorem partLit2 : (∀ (β : ℝ), 0 < β → β < 1 / 2 →
      4 * (∫ t in β..(1 / 2 : ℝ), 1 / (t * (1 - t))) = 4 * Real.log ((1 - β) / β)) := by
  intro β hβ hb
  have h := litTwoIntegral 1 1 β (1/2) (by norm_num) hβ hb.le (by
    intro t ht
    linarith [ht.2])
  simp only [one_mul, div_one] at h
  rw [h, show (1/2:ℝ)/(1-1/2) = 1 by norm_num, Real.log_one, zero_sub,
    ← Real.log_inv, inv_div]

theorem partLit3 : (∀ (s : ℝ), 4 ≤ s →
      0 ≤ ∫ t in (4 : ℝ)..s, (1 / (t - 1)) * (∫ w in (2 : ℝ)..(t - 2), Real.log (w - 1) / w)) := by
  intro s hs
  refine intervalIntegral.integral_nonneg hs ?_
  intro t ht
  have ht4 : 4 ≤ t := ht.1
  refine mul_nonneg (div_nonneg (by norm_num) (by linarith)) ?_
  refine intervalIntegral.integral_nonneg (by linarith : (2 : ℝ) ≤ t - 2) ?_
  intro w hw
  have hw2 : 2 ≤ w := hw.1
  exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)

private theorem lit4IntegralAux : (∀ (a b t0 t1 : ℝ),
      0 < a → 0 < t0 → t0 ≤ t1 →
      (∀ t ∈ Set.Icc t0 t1, 0 < a - b * t) →
      (∫ t in t0..t1, 1 / (t * (a - b * t))) =
        (1 / a) * (Real.log (t1 / (a - b * t1)) - Real.log (t0 / (a - b * t0)))) := by
  intro a b t0 t1 ha h0 h01 hp
  have h1 := h0.trans_le h01
  rw [Real.log_div h1.ne' (hp t1 ⟨h01, le_rfl⟩).ne',
    Real.log_div h0.ne' (hp t0 ⟨le_rfl, h01⟩).ne', mul_sub]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (1 / a) * (Real.log t - Real.log (a - b * t)))
  · rw [Set.uIcc_of_le h01]
    intro t ht
    have ht0 := (h0.trans_le ht.1).ne'
    have hd := (hp t ht).ne'
    have hdv := (((hasDerivAt_id' t).log ht0).sub
      ((((hasDerivAt_id' t).const_mul b).const_sub a).log hd)).const_mul (1 / a)
    convert hdv using 1
    rw [mul_one, neg_div, sub_neg_eq_add, div_add_div _ _ ht0 hd]
    rw [show 1 * (a - b * t) + t * b = a by ring]
    field_simp [hd]
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h01]
    exact continuousOn_const.div
      (continuousOn_id.mul (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
      (fun t ht => (mul_pos (h0.trans_le ht.1) (hp t ht)).ne')

theorem partLit4 : (∀ (a b c : ℝ), 0 < c → 0 < a → a < b → b < 1 - c →
      (∫ t2 in a..b, 1 / (t2 * (1 - c - t2))) =
        (1 / (1 - c)) * Real.log ((b * (1 - c - a)) / (a * (1 - c - b)))) := by
  intro a b c hc ha hab hbc
  have hca : 0 < 1 - c - a := by linarith
  have hcb : 0 < 1 - c - b := by linarith
  have hb := ha.trans hab
  have h := lit4IntegralAux (1-c) 1 a b (by linarith) ha hab.le (by
    intro t ht
    rw [one_mul]
    exact sub_pos.mpr (lt_of_le_of_lt ht.2 hbc))
  simp only [one_mul] at h
  rw [h, ← Real.log_div (div_pos hb hcb).ne' (div_pos ha hca).ne']
  congr 2
  field_simp

theorem Conjectures.Goldbach.RoughS0LichtmanPiecewiseAndChenT5Core : (by
  classical
  exact
    (∀ (t : ℝ),
      let thKS : ℝ := 7 / 32
      let b1 : ℝ := (1 + t) / 2
      let b2 : ℝ := (1 - (3 / 2 - 2 * thKS) * t) / (1 + thKS)
      let b3 : ℝ := 1 - (thKS + 3 * t) / 2
      let th1 : ℝ := min b1 (min b2 b3)
      (0 ≤ t → t ≤ 25 / 128 → th1 = b1) ∧
      (25 / 128 ≤ t → t ≤ 57 / 224 → th1 = b3 ∧ 2 * t ≤ th1) ∧
      (57 / 224 ≤ t → th1 ≤ 2 * t)) ∧
    (∀ (β : ℝ), 0 < β → β < 1 / 2 →
      4 * (∫ t in β..(1 / 2 : ℝ), 1 / (t * (1 - t))) = 4 * Real.log ((1 - β) / β)) ∧
    (∀ (s : ℝ), 4 ≤ s →
      0 ≤ ∫ t in (4 : ℝ)..s, (1 / (t - 1)) * (∫ w in (2 : ℝ)..(t - 2), Real.log (w - 1) / w)) ∧
    (∀ (a b c : ℝ), 0 < c → 0 < a → a < b → b < 1 - c →
      (∫ t2 in a..b, 1 / (t2 * (1 - c - t2))) =
        (1 / (1 - c)) * Real.log ((b * (1 - c - a)) / (a * (1 - c - b))))) := by
  exact ⟨partLit1, partLit2, partLit3, partLit4⟩
