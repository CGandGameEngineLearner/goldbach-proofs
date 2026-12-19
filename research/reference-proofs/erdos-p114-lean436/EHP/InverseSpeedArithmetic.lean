module

public import EHP.RealPowerDifference

@[expose] public section

noncomputable section

namespace EHP

theorem inverse_speed_error_from_product (r d V E : ℝ)
    (hr : 0 < r) (hV : 0 < V) (hE : 0 ≤ E) (hsmall : 2 * E ≤ V)
    (he : |r * d - V| ≤ E) :
    0 < d ∧ |1 / d - r / V| ≤ 2 * r * E / V ^ 2 := by
  have hab := abs_le.mp he
  have hrd : V ≤ 2 * (r * d) := by linarith
  have hd : 0 < d := by nlinarith
  refine ⟨hd, ?_⟩
  have hform : |1 / d - r / V| = |r * d - V| / (d * V) := by
    have H : 1 / d - r / V = -(r * d - V) / (d * V) := by
      field_simp
      ring
    rw [H, abs_div, abs_neg, abs_of_pos (mul_pos hd hV)]
  have hden : V ^ 2 / (2 * r) ≤ d * V := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * r)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hrd hV.le]
  rw [hform]
  calc
    _ ≤ E / (d * V) := div_le_div_of_nonneg_right he (mul_pos hd hV).le
    _ ≤ E / (V ^ 2 / (2 * r)) :=
      div_le_div_of_nonneg_left hE (by positivity) hden
    _ = _ := by field_simp

theorem inverse_speed_error_power (n : ℕ) (hn : 2 ≤ n) (r s d K : ℝ)
    (hr : 0 < r) (hs : 0 ≤ s) (hK : 0 ≤ K) (hlarge : 4 * K ≤ r ^ 2)
    (he : |r ^ n - s ^ n| ≤ K * r ^ (n - 2))
    (hd : |r * d - (n : ℝ) * s ^ n| ≤ (n : ℝ) * K * r ^ (n - 2)) :
    0 < s ∧ 0 < d ∧
      |1 / d - 1 / ((n : ℝ) * s ^ (n - 1))| ≤
        ((2 : ℝ) ^ n + 2) * K / ((n : ℝ) * s ^ (n + 1)) := by
  obtain ⟨hs0, hrs, hsr, hdist⟩ := power_scale_comparison n hn r s K hr hs hK hlarge he
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnR : (n : ℝ) ≠ 0 := hn0.ne'
  have hsR : s ≠ 0 := hs0.ne'
  have hrpow : r ^ n = r ^ 2 * r ^ (n - 2) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  have hlow : 2 * K * r ^ (n - 2) ≤ s ^ n := by
    have H := (abs_le.mp he).2
    rw [hrpow] at H
    have H' := mul_le_mul_of_nonneg_right hlarge (pow_nonneg hr.le (n - 2))
    nlinarith [mul_nonneg hK (pow_nonneg hr.le (n - 2))]
  obtain ⟨hd0, herr⟩ := inverse_speed_error_from_product r d
    ((n : ℝ) * s ^ n) ((n : ℝ) * K * r ^ (n - 2)) hr (by positivity)
    (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hlow hn0.le]) hd
  have hshift : s / ((n : ℝ) * s ^ n) = 1 / ((n : ℝ) * s ^ (n - 1)) := by
    have hsn : s ^ n = s ^ (n - 1) * s := by
      rw [← pow_succ]; congr 1; omega
    rw [hsn]
    field_simp
  have hdist' : |r / ((n : ℝ) * s ^ n) - s / ((n : ℝ) * s ^ n)| ≤
      2 * K / ((n : ℝ) * s ^ (n + 1)) := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n * s ^ n)]
    calc
      _ ≤ (2 * K / s) / ((n : ℝ) * s ^ n) :=
        div_le_div_of_nonneg_right hdist (by positivity)
      _ = _ := by rw [pow_succ]; field_simp
  have hpowbound : r ^ (n - 1) ≤ (2 : ℝ) ^ (n - 1) * s ^ (n - 1) := by
    simpa only [mul_pow] using pow_le_pow_left₀ hr.le hrs (n - 1)
  have htail : 2 * r * ((n : ℝ) * K * r ^ (n - 2)) / ((n : ℝ) * s ^ n) ^ 2 ≤
      (2 : ℝ) ^ n * K / ((n : ℝ) * s ^ (n + 1)) := by
    have hrp : r * r ^ (n - 2) = r ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have H := mul_le_mul_of_nonneg_left hpowbound (show 0 ≤ 2 * (n : ℝ) * K by positivity)
    have hnp : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [hnp]
    have hsn : s ^ n = s ^ (n - 1) * s := by
      rw [← pow_succ]; congr 1; omega
    have hsn1 : s ^ (n + 1) = s ^ (n - 1) * s ^ 2 := by
      rw [← pow_add]; congr 1; omega
    calc
      _ = (2 * (n : ℝ) * K * r ^ (n - 1)) *
          ((n : ℝ) * s ^ (n + 1)) := by rw [← hrp]; ring
      _ ≤ (2 * (n : ℝ) * K * ((2 : ℝ) ^ (n - 1) * s ^ (n - 1))) *
          ((n : ℝ) * s ^ (n + 1)) :=
        mul_le_mul_of_nonneg_right H (by positivity)
      _ = _ := by rw [hsn, hsn1]; ring
  refine ⟨hs0, hd0, ?_⟩
  rw [← hshift]
  calc
    _ ≤ |1 / d - r / ((n : ℝ) * s ^ n)| +
        |r / ((n : ℝ) * s ^ n) - s / ((n : ℝ) * s ^ n)| := abs_sub_le _ _ _
    _ ≤ (2 : ℝ) ^ n * K / ((n : ℝ) * s ^ (n + 1)) +
        2 * K / ((n : ℝ) * s ^ (n + 1)) := add_le_add (herr.trans htail) hdist'
    _ = _ := by ring

end EHP
