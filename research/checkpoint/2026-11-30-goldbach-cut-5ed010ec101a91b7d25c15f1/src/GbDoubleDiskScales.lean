import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

namespace GoldbachDoubleDiskScales

/-- Doubling the physical row cap can be absorbed into the reference scale.
The conductor and label bounds keep exactly the same values. -/
theorem double_disk_scales (Z k r ν : ℝ) (hZ : 1 < Z)
    (hk : 0 ≤ k) (hr : 0 ≤ r) (hν : 0 ≤ ν)
    (hRow : k + 2 * r ≤ 99901 / 100000) :
    ∃ k' r' ν' : ℝ, 0 ≤ k' ∧ 0 ≤ r' ∧ 0 ≤ ν' ∧
      (4 * Z) ^ k' = 2 * Z ^ k ∧ (4 * Z) ^ r' = Z ^ r ∧ (4 * Z) ^ ν' = Z ^ ν ∧
      k' + 2 * r' ≤ 99901 / 100000 ∧
      Z ^ (1 - ν - r) ≤ (4 * Z) ^ (1 - ν' - r') ∧
      (4 * Z) ^ (1 - r' + 663 / 4000) =
        (4 : ℝ) ^ (1 + 663 / 4000 : ℝ) * Z ^ (1 - r + 663 / 4000) := by
  let B : ℝ := 4 * Z
  have hB : 1 < B := by unfold B; linarith only [hZ]
  have hz := zero_lt_one.trans hZ
  have hb := zero_lt_one.trans hB
  let k' := Real.logb B (2 * Z ^ k)
  let r' := Real.logb B (Z ^ r)
  let ν' := Real.logb B (Z ^ ν)
  have hk' : B ^ k' = 2 * Z ^ k := Real.rpow_logb hb hB.ne' (by positivity)
  have hr' : B ^ r' = Z ^ r := Real.rpow_logb hb hB.ne' (by positivity)
  have hν' : B ^ ν' = Z ^ ν := Real.rpow_logb hb hB.ne' (by positivity)
  have hK1 : 1 ≤ 2 * Z ^ k := by linarith only [Real.one_le_rpow hZ.le hk]
  refine ⟨k', r', ν', Real.logb_nonneg hB hK1, Real.logb_nonneg hB (Real.one_le_rpow hZ.le hr),
    Real.logb_nonneg hB (Real.one_le_rpow hZ.le hν), hk', hr', hν', ?_, ?_, ?_⟩
  · change k' + 2 * r' ≤ 99901 / 100000
    apply (Real.rpow_le_rpow_left_iff hB).mp
    have hSq (v a : ℝ) (hv : 0 ≤ v) : v ^ (2 * a) = (v ^ a) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
      congr 1
      push_cast
      ring
    have hFour : 2 ≤ (4 : ℝ) ^ (99901 / 100000 : ℝ) := by
      calc
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc
      _ = (2 : ℝ) * Z ^ (k + 2 * r) := by
        rw [Real.rpow_add hb, hSq B r' hb.le, hk', hr', Real.rpow_add hz, hSq Z r hz.le]
        ring
      _ ≤ 2 * Z ^ (99901 / 100000 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ.le hRow) (by norm_num)
      _ ≤ (4 : ℝ) ^ (99901 / 100000 : ℝ) * Z ^ (99901 / 100000 : ℝ) :=
        mul_le_mul_of_nonneg_right hFour (by positivity)
      _ = _ := (Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) hz.le).symm
  · change _ ≤ B ^ (1 - ν' - r')
    rw [Real.rpow_sub hz, Real.rpow_sub hz, Real.rpow_one,
      Real.rpow_sub hb, Real.rpow_sub hb, Real.rpow_one, hν', hr']
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by dsimp [B]; linarith only [hz])
      (by positivity)) (by positivity)
  · change B ^ (1 - r' + 663 / 4000) = _
    rw [show (1 - r' + 663 / 4000 : ℝ) = (1 + 663 / 4000) - r' by ring,
      Real.rpow_sub hb, hr', show (1 - r + 663 / 4000 : ℝ) = (1 + 663 / 4000) - r by ring,
      Real.rpow_sub hz]
    dsimp only [B]
    rw [Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) hz.le]
    ring

#print axioms double_disk_scales

end GoldbachDoubleDiskScales
