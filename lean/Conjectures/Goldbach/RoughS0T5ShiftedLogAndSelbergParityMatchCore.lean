import Mathlib

theorem partShift1 : (∀ (β : ℝ), 0 < β → β < 1 / 2 →
      (∫ t in β..(1 / 2 : ℝ), 2 / (t * (1 - t) ^ 2)) =
        2 * Real.log ((1 - β) / β) + 2 * (2 - 1 / (1 - β))) := by
  intro β hβ hb
  have hr : 0 < 1 - β := by linarith
  let F := fun t : ℝ => 2 * (Real.log t - Real.log (1-t) + (1-t)⁻¹)
  have he : 2 * Real.log ((1 - β) / β) + 2 * (2 - 1 / (1 - β)) =
      F (1/2) - F β := by
    dsimp [F]
    rw [Real.log_div hr.ne' hβ.ne', show (1:ℝ)-1/2 = 1/2 by norm_num]
    ring
  rw [he]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
  · rw [Set.uIcc_of_le hb.le]
    intro t ht
    have hp := hβ.trans_le ht.1
    have hq : 0 < 1 - t := by linarith [ht.2]
    have hu := (hasDerivAt_id' t).const_sub (1:ℝ)
    have hd := ((((hasDerivAt_id' t).log hp.ne').sub (hu.log hq.ne')).add
      (hu.inv hq.ne')).const_mul 2
    convert hd using 1
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hb.le]
    apply continuousOn_const.div (continuousOn_id.mul ((continuousOn_const.sub continuousOn_id).pow 2))
    intro t ht
    have hp := hβ.trans_le ht.1
    have hq : 0 < 1 - t := by linarith [ht.2]
    exact (mul_pos hp (pow_pos hq 2)).ne'

theorem partShift2 : (∀ (β : ℝ), 0 < β → β < 1 / 2 →
      (∫ t in β..(1 / 2 : ℝ), 2 / (t * (1 - t) ^ 2)) <
        4 * Real.log ((1 - β) / β)) := by
  intro β hβ hb
  rw [partShift1 β hβ hb]
  have hp : 0 < 1-β := by linarith
  have hq : β/(1-β) < 1 := (div_lt_one hp).mpr (by linarith)
  have h := Real.log_lt_sub_one_of_pos (div_pos hβ hp) hq.ne
  rw [show β / (1-β) = ((1-β)/β)⁻¹ by rw [inv_div], Real.log_inv,
      inv_div] at h
  have eq : β/(1-β) = 1/(1-β)-1 := by field_simp; ring
  linarith

private theorem shiftThreeIntegral : (∀ (a b t0 t1 : ℝ),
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



theorem partShift3 : (∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
      (∫ t in (ε / 2)..ε, (1 - t) / (t * (1 - t))) = Real.log 2) := by
  intro ε h hu
  have a := shiftThreeIntegral 1 0 (ε / 2) ε (by norm_num) (by positivity) (by linarith) (by simp)
  simp only [zero_mul, sub_zero, mul_one, div_one, one_mul] at a
  calc
    _ = ∫ t in (ε / 2)..ε, 1 / t := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (by linarith : ε / 2 ≤ ε)]
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have h1 : 0 < 1 - t := by linarith [ht.2]
      field_simp
    _ = _ := by
      rw [a, Real.log_div h.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      ring

theorem partShift4 : (∀ (t u : ℝ), 0 ≤ u → u ≤ t → t ≤ 25 / 128 →
      3 / 256 ≤ (1 - (7 / 32 + 3 * t) / 2) - (t + 2 * u)) := by
  intro t u h h' h''
  linarith

theorem Conjectures.Goldbach.RoughS0T5ShiftedLogAndSelbergParityMatchCore : (by
  classical
  exact
    (∀ (β : ℝ), 0 < β → β < 1 / 2 →
      (∫ t in β..(1 / 2 : ℝ), 2 / (t * (1 - t) ^ 2)) =
        2 * Real.log ((1 - β) / β) + 2 * (2 - 1 / (1 - β))) ∧
    (∀ (β : ℝ), 0 < β → β < 1 / 2 →
      (∫ t in β..(1 / 2 : ℝ), 2 / (t * (1 - t) ^ 2)) <
        4 * Real.log ((1 - β) / β)) ∧
    (∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
      (∫ t in (ε / 2)..ε, (1 - t) / (t * (1 - t))) = Real.log 2) ∧
    (∀ (t u : ℝ), 0 ≤ u → u ≤ t → t ≤ 25 / 128 →
      3 / 256 ≤ (1 - (7 / 32 + 3 * t) / 2) - (t + 2 * u))) := by
  exact ⟨partShift1, partShift2, partShift3, partShift4⟩
