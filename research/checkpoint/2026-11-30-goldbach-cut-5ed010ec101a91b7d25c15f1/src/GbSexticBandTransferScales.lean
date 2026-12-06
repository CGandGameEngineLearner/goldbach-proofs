import GbSexticNativeTransfer

open GoldbachSexticPhaseBins GoldbachSexticTransferEnvelope

namespace GoldbachSexticBandTransferScales

theorem excess_one_le (k : BinKey) : 1 ≤ excessScale k := by
  unfold excessScale
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

theorem excess_mul_radical_le {B : ℝ} (hB : 0 ≤ B) (k : BinKey) :
    excessScale k * radicalScale B k ≤ B := by
  have hp := excessScale_pos k
  rcases radicalScale_choices B k with h | h
  · rw [h, ← mul_div_assoc]
    exact (div_le_iff₀ (by positivity : 0 < 2 * excessScale k)).2 (by nlinarith [mul_nonneg hp.le hB])
  · rw [h]
    have he : excessScale k * (2 * (B / (2 * excessScale k))) = B := by field_simp
    rw [he]

theorem crossed_row_scale {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (k l : BinKey) (j : ℕ) :
    4 * excessScale l * (2 : ℝ) ^ j ≤
      (4 * B ^ 2 / A) * (A * (2 : ℝ) ^ j / (radicalScale B k * radicalScale B l)) / excessScale k := by
  have hp := excessScale_pos k
  have hs := radicalScale_pos hB k
  have ht := radicalScale_pos hB l
  apply (le_div_iff₀ hp).2
  rw [show 4 * B ^ 2 / A * (A * 2 ^ j / (radicalScale B k * radicalScale B l)) =
    (4 * B ^ 2 * (2 : ℝ) ^ j) / (radicalScale B k * radicalScale B l) by field_simp]
  apply (le_div_iff₀ (mul_pos hs ht)).2
  calc
    _ = (4 * (2 : ℝ) ^ j) * ((excessScale k * radicalScale B k) * (excessScale l * radicalScale B l)) := by ring
    _ ≤ (4 * (2 : ℝ) ^ j) * (B * B) := mul_le_mul_of_nonneg_left
      (mul_le_mul (excess_mul_radical_le hB.le k) (excess_mul_radical_le hB.le l) (mul_nonneg (excessScale_pos l).le ht.le) hB.le)
      (by positivity)
    _ = _ := by ring

theorem quotient_scale_le {B G : ℝ} (hB : 0 < B) (hG : 1 ≤ G) (k : BinKey) :
    2 * radicalScale B k / G ≤ (4 * B) / excessScale k := by
  have hp := excessScale_pos k
  have hG0 := zero_lt_one.trans_le hG
  apply (le_div_iff₀ hp).2
  calc
    _ = 2 * (excessScale k * radicalScale B k) / G := by ring
    _ ≤ 2 * B / G := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (excess_mul_radical_le hB.le k) (by norm_num)) hG0.le
    _ ≤ 4 * B := (div_le_iff₀ hG0).2 (by nlinarith [mul_nonneg hB.le (sub_nonneg.mpr hG)])

theorem absorb_row_divisor {α ε K L : ℝ} (hε : 0 ≤ ε) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    K ^ ε * completedBound α ε K L ≤ completedBound α (2 * ε) K L := by
  have hK0 := zero_lt_one.trans_le hK
  have hL0 := zero_lt_one.trans_le hL
  have hKL := mul_pos hK0 hL0
  have hpow : K ^ ε ≤ (K * L) ^ ε :=
    Real.rpow_le_rpow hK0.le (le_mul_of_one_le_right hK0.le hL) hε
  unfold completedBound
  rw [show 2 * ε = ε + ε by ring, Real.rpow_add hKL, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)

theorem normalized_side_energy {α ε K L B V D H : ℝ}
    (hε : 0 ≤ ε) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hB : 0 < B) (hV : 0 ≤ V) (hH : 0 ≤ H) :
    (D * K ^ ε) * (H * completedBound α ε K L) * (2 * V / B) * (D * (8 * B) ^ ε) ≤
      (2 * D ^ 2 * H * (8 * B) ^ ε / B) * (V * completedBound α (2 * ε) K L) := by
  let C := 2 * D ^ 2 * H * (8 * B) ^ ε / B
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  calc
    _ = (C * V) * (K ^ ε * completedBound α ε K L) := by dsimp only [C]; ring
    _ ≤ (C * V) * completedBound α (2 * ε) K L :=
      mul_le_mul_of_nonneg_left (absorb_row_divisor hε hK hL) (mul_nonneg hC hV)
    _ = _ := by dsimp only [C]; ring


end GoldbachSexticBandTransferScales

#print axioms GoldbachSexticBandTransferScales.crossed_row_scale
#print axioms GoldbachSexticBandTransferScales.quotient_scale_le
#print axioms GoldbachSexticBandTransferScales.normalized_side_energy
