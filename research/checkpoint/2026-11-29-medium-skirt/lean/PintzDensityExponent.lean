import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace PintzDensityExponent

/-- For a modulus cutoff of exponent `17/48`, the classical density exponent
suffices through the complete zero band beyond distance `1/14` from one. -/
theorem margins {h : ℝ} (h₀ : 1 / 14 ≤ h) (h₁ : h ≤ 1 / 2) :
    0 ≤ 3 * h / (1 + h) ∧ 3 * h / (1 + h) ≤ 1 ∧
      (2 * (17 / 48)) * (3 * h / (1 + h)) - 2 * h ≤ -(1 / 840) := by
  have hh : 0 < h := by linarith
  have hden : 0 < 1 + h := by positivity
  refine ⟨by positivity, (div_le_iff₀ hden).2 (by linarith), ?_⟩
  have hquot : (17 / 8 : ℝ) / (1 + h) ≤ 119 / 60 := by
    apply (div_le_iff₀ hden).2
    linarith
  calc
    _ = h * ((17 / 8 : ℝ) / (1 + h) - 2) := by ring
    _ ≤ h * (119 / 60 - 2) := mul_le_mul_of_nonneg_left (sub_le_sub_right hquot _) hh.le
    _ ≤ _ := by linarith

/-- Absorb the classical density bound for a single conductor/height band into a
fixed power saving before counting the logarithmically many bands. `K` can
include logarithmic factors from the density theorem. -/
theorem band_le {X R M h K count : ℝ}
    (hX : 1 ≤ X) (hR : 0 ≤ R) (hP : R ≤ X ^ (17 / 48 : ℝ)) (hM : 1 ≤ M)
    (h₀ : 1 / 14 ≤ h) (h₁ : h ≤ 1 / 2) (hK : 0 ≤ K)
    (hCount : count ≤ K * (R * X ^ (17 / 48 : ℝ) * M) ^ (3 * h / (1 + h))) :
    X * M⁻¹ * count * X ^ (-2 * h) ≤ K * X ^ (839 / 840 : ℝ) := by
  let d := 3 * h / (1 + h)
  obtain ⟨hd, hd₁, hmargin⟩ := margins h₀ h₁
  have hXp : 0 < X := by linarith
  have hMp : 0 < M := by linarith
  have hXpow : 0 ≤ X ^ (17 / 48 : ℝ) := by positivity
  have hPow : (R * X ^ (17 / 48 : ℝ) * M) ^ d ≤
      X ^ ((2 * (17 / 48)) * d) * M ^ d := calc
    _ ≤ (X ^ (17 / 48 : ℝ) * X ^ (17 / 48 : ℝ) * M) ^ d := by
      exact Real.rpow_le_rpow (by positivity) (by gcongr) hd
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_add hXp,
        ← Real.rpow_mul hXp.le]
      norm_num
  have hMpow : M ^ d ≤ M := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hM hd₁)
  have hCount' : count ≤ K * (X ^ ((2 * (17 / 48)) * d) * M) :=
    hCount.trans (mul_le_mul_of_nonneg_left
      (hPow.trans (mul_le_mul_of_nonneg_left hMpow (by positivity))) hK)
  calc
    _ ≤ X * M⁻¹ * (K * (X ^ ((2 * (17 / 48)) * d) * M)) * X ^ (-2 * h) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hCount' (by positivity)
    _ = K * (X ^ (1 : ℝ) * X ^ ((2 * (17 / 48)) * d) * X ^ (-2 * h)) := by
      rw [Real.rpow_one]
      field_simp
    _ ≤ _ := by
      rw [← Real.rpow_add hXp, ← Real.rpow_add hXp]
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX ?_) hK
      change (2 * (17 / 48)) * d - 2 * h ≤ -(1 / 840) at hmargin
      linarith

/-- The ordinary count suffices for zeros at distance at least two fifths from one.
This avoids using the Montgomery bound near the boundary of its parameter range. -/
theorem deep_band_le {X R M h K count : ℝ}
    (hX : 1 ≤ X) (hR : R ≤ X ^ (17 / 48 : ℝ)) (hM : 1 ≤ M)
    (h₀ : 2 / 5 ≤ h) (hK : 0 ≤ K)
    (hCount : count ≤ K * (R * X ^ (17 / 48 : ℝ) * M)) :
    X * M⁻¹ * count * X ^ (-2 * h) ≤ K * X ^ (109 / 120 : ℝ) := by
  have hXp : 0 < X := by linarith
  have hMp : 0 < M := by linarith
  calc
    _ ≤ X * M⁻¹ * (K * (R * X ^ (17 / 48 : ℝ) * M)) * X ^ (-2 * h) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hCount (by positivity)
    _ = K * R * (X ^ (1 : ℝ) * X ^ (17 / 48 : ℝ) * X ^ (-2 * h)) := by
      rw [Real.rpow_one]
      field_simp
    _ ≤ K * X ^ (17 / 48 : ℝ) * (X ^ (1 : ℝ) * X ^ (17 / 48 : ℝ) * X ^ (-2 * h)) := by
      gcongr
    _ = K * X ^ ((17 / 48) + (1 + 17 / 48 - 2 * h) : ℝ) := by
      rw [← Real.rpow_add hXp, ← Real.rpow_add hXp, mul_assoc K, ← Real.rpow_add hXp]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) hK

end PintzDensityExponent
