import Mathlib

namespace History726

/-- Shorten the final time interval if its rescaled length exceeds the early window. -/
lemma shortTime {b a t x c z : ℝ} (ht : b + 1 ≤ t) (ha : a ≤ t)
    (hc : 0 < c) (hc1 : c ≤ 1) (hz : 1 ≤ z) (hzx : z ≤ x) :
    ∃ a' : ℝ, a ≤ a' ∧ b ≤ a' ∧ a' ≤ t ∧ x * (t - a') ≤ c * z ∧
      (1 + x * (t - a'))⁻¹ ≤ c⁻¹ * ((1 + x * (t-a))⁻¹ + z⁻¹) := by
  have hz0 : 0 < z := by linarith
  have hx : 0 < x := hz0.trans_le hzx
  have hu : 0 ≤ x * (t-a) := mul_nonneg hx.le (sub_nonneg.mpr ha)
  have hw : 0 < c * z := by positivity
  have hw1 : c * z / x ≤ 1 := by
    rw [div_le_iff₀ hx, one_mul]
    exact (mul_le_of_le_one_left hz0.le hc1).trans hzx
  by_cases h : x * (t-a) ≤ c * z
  · have h1 : t - a ≤ c * z / x := (le_div_iff₀ hx).mpr (by linarith)
    refine ⟨a, le_rfl, by linarith, ha, h, ?_⟩
    have hi : 1 ≤ c⁻¹ := one_le_inv₀ hc |>.mpr hc1
    exact (le_add_of_nonneg_right (inv_nonneg.mpr hz0.le)).trans
      (le_mul_of_one_le_left (by positivity) hi)
  · have h1 : c * z / x < t - a := (div_lt_iff₀ hx).mpr (by linarith)
    have he : x * (t - (t - c * z / x)) = c * z := by
      rw [sub_sub_cancel]
      field_simp
    have ht' : t - c * z / x ≤ t := sub_le_self _ (by positivity)
    refine ⟨t - c * z / x, by linarith, by linarith, ht', he.le, ?_⟩
    rw [he]
    calc (1 + c * z)⁻¹ ≤ (c*z)⁻¹ := one_div_le_one_div_of_le hw (show c*z ≤ 1 + c*z by linarith) |>
          (by simpa only [one_div] using ·)
      _ = c⁻¹ * z⁻¹ := by rw [mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

lemma decayCube {Z s : ℝ} (h : 0 < Z) :
    Z ^ (-s) = ((Z ^ (s / 3))⁻¹) ^ (3 : ℕ) := by
  rw [Real.rpow_neg h.le, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul h.le]
  congr 2
  push_cast
  ring

lemma scaledLoss {z v A B K V F R : ℝ} (hz : 1 ≤ z) (hv : 0 ≤ v) (hvz : v ≤ z)
    (hA : 0 < A) (hB : 0 < B)
    (h1 : |V - F| ≤ A * (1 + v) * (z⁻¹)^3)
    (h2 : |R - F| ≤ B * (1 + (v + v)) * (z⁻¹)^3)
    (hK : 0 < K) (h3 : R ≤ K / (1 + (v + v))^2) :
    V ≤ (K + 8 * (A + 2 * B)) / (1 + v)^2 := by
  have hz0 : 0 < z := by linarith
  have h4 : R ≤ K / (1+v)^2 := h3.trans
    (div_le_div_of_nonneg_left hK.le (by positivity)
      (pow_le_pow_left₀ (by linarith) (by linarith) 2))
  have h5 : B * (1 + (v + v)) * (z⁻¹)^3 ≤ B * (2 * (1+v)) * (z⁻¹)^3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hB.le) (by positivity)
  have he : (1 + v) * (z⁻¹)^3 ≤ 8 / (1 + v)^2 := by
    rw [le_div_iff₀ (by positivity), inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    convert pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1+v)
      (by linarith : 1 + v ≤ 2*z) 3 using 1 <;> ring
  have h6 := mul_le_mul_of_nonneg_left he (show 0 ≤ A + 2*B by positivity)
  rw [← mul_div_assoc, mul_comm _ (8:ℝ)] at h6
  rw [add_div]
  linarith only [h4, h5, h6, (abs_le.mp h1).2, (abs_le.mp h2).1]

lemma finishRoot {q w v K B E V δ c : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hw : 0 ≤ w)
    (hv : 0 ≤ v) (hc : 0 < c) (hK : 0 < K) (hB : 0 < B)
    (ht : (1 + v)⁻¹ ≤ c⁻¹ * (w + q))
    (hδ : |δ| ≤ B * q^3) (hV : V ≤ K / (1 + v)^2) (hE : E ≤ V + δ^2) :
    Real.sqrt E ≤ (Real.sqrt K * c⁻¹ + B) * (w + q) := by
  have hq3 : q^3 ≤ w + q := by
    exact (pow_le_of_le_one hq.le hq1 (by decide : 3 ≠ (0:ℕ))).trans (le_add_of_nonneg_left hw)
  have hd : δ^2 ≤ (B * (w+q))^2 := by
    rw [← sq_abs δ]
    exact pow_le_pow_left₀ (abs_nonneg _) (hδ.trans (mul_le_mul_of_nonneg_left hq3 hB.le)) 2
  have hV' : V ≤ (Real.sqrt K * c⁻¹ * (w+q))^2 := by
    calc V ≤ K / (1+v)^2 := hV
      _ = (Real.sqrt K * (1 + v)⁻¹)^2 := by
        rw [mul_pow, Real.sq_sqrt hK.le, inv_pow, div_eq_mul_inv]
      _ ≤ _ := by
        rw [mul_assoc (Real.sqrt K) c⁻¹]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht (by positivity)) 2
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, hE.trans ?_⟩
  rw [add_mul]
  nlinarith only [hV', hd, show 0 ≤ (Real.sqrt K * c⁻¹ * (w+q)) * (B*(w+q)) by positivity]

end History726
