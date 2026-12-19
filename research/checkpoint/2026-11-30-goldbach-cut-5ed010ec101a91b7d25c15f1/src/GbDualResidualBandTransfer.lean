import GbShortResidualSixthFrequencyMass

namespace GoldbachDualResidualBandTransfer

open OAI OAI.ActualEisensteinCubic OAI.ConcreteTraceCRT
open scoped BigOperators ComplexConjugate

local notation "N[" z "]" => (Ideal.absNorm (Ideal.span ({z} : Set O)) : ℝ)

private theorem sixth_part_count (U : Finset O) (X R : ℝ) (hR : 1 ≤ R) (hRX : R ≤ X)
    (hU : ∀ u ∈ U, ∃ c : O, R / 2 ≤ N[c] ∧ N[c * u ^ 6] ≤ X) :
    (U.card : ℝ) ≤ 256 * (X / R) ^ (1 / 6 : ℝ) := by
  let B := (2 * (X / R)) ^ (1 / 6 : ℝ)
  have hRp := zero_lt_one.trans_le hR
  have hQ := (one_le_div hRp).mpr hRX
  have hB : 1 ≤ B := by
    unfold B
    exact Real.one_le_rpow (by linarith only [hQ]) (by norm_num)
  have hBound (u : O) (hu : u ∈ U) : ‖eisEmbedding u‖ ^ 2 ≤ B := by
    obtain ⟨c, hc, hcu⟩ := hU u hu
    have hProd : N[c * u ^ 6] = N[c] * (‖eisEmbedding u‖ ^ 2) ^ 6 := by
      rw [← pow_mul, ← eisEmbedding_norm_sq_eq_absNorm_span, map_mul, map_pow, norm_mul,
        norm_pow, mul_pow, ← eisEmbedding_norm_sq_eq_absNorm_span, ← pow_mul]
    rw [hProd] at hcu
    have hP : (‖eisEmbedding u‖ ^ 2) ^ 6 ≤ 2 * (X / R) := by
      calc
        _ ≤ X / (R / 2) := by
          apply (le_div_iff₀ (by positivity : 0 < R / 2)).mpr
          rw [mul_comm]
          exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans hcu
        _ = _ := by ring
    apply (pow_le_pow_iff_left₀ (by positivity) (zero_le_one.trans hB) (by decide : (6 : ℕ) ≠ 0)).mp
    unfold B
    rw [← Real.rpow_mul_natCast (by positivity), show (1 / 6 : ℝ) * ((6 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
    exact hP
  have hCount := DescentFiberCost.finite_element_count_real U B hB hBound
  apply hCount.trans
  unfold B
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (by positivity)]
  have hTwo : (2 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show (1 / 6 : ℝ) ≤ 1 by norm_num)
  calc
    _ ≤ 128 * (2 * (X / R) ^ (1 / 6 : ℝ)) := by gcongr
    _ = _ := by ring

/-- For each fixed sixth part the two actual columns can use separate moving
masks. Only the two column energies, at a common residual cap, are needed. -/
theorem large_residual_column_product (U : Finset O) (C : O → Finset O) (X R W E : ℝ)
    (hR : 1 ≤ R) (hRX : R ≤ X) (hW : 0 ≤ W) (hE : 0 ≤ E)
    (hU : ∀ u ∈ U, ∃ c ∈ C u, R / 2 ≤ N[c] ∧ N[c * u ^ 6] ≤ X)
    (A B w : O → O → ℂ) (hw : ∀ u ∈ U, ∀ c ∈ C u, ‖w u c‖ ≤ W)
    (hA : ∀ u ∈ U, (∑ c ∈ C u, ‖A u c‖ ^ 2) ≤ E)
    (hB : ∀ u ∈ U, (∑ c ∈ C u, ‖B u c‖ ^ 2) ≤ E) :
    ‖∑ u ∈ U, ∑ c ∈ C u, w u c * (A u c * conj (B u c))‖ ≤
      256 * W * (X / R) ^ (1 / 6 : ℝ) * E := by
  have hCount := sixth_part_count U X R hR hRX (fun u hu => by
    obtain ⟨c, _, hc, hcu⟩ := hU u hu
    exact ⟨c, hc, hcu⟩)
  have hEach (u : O) (hu : u ∈ U) :
      ‖∑ c ∈ C u, w u c * (A u c * conj (B u c))‖ ≤ W * E := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ c ∈ C u, W * ((‖A u c‖ ^ 2 + ‖B u c‖ ^ 2) / 2) := by
        apply Finset.sum_le_sum
        intro c hc
        rw [norm_mul, norm_mul, Complex.norm_conj]
        exact mul_le_mul (hw u hu c hc) (by nlinarith only [sq_nonneg (‖A u c‖ - ‖B u c‖)])
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hW
      _ = W * (((∑ c ∈ C u, ‖A u c‖ ^ 2) + (∑ c ∈ C u, ‖B u c‖ ^ 2)) / 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hA u hu, hB u hu]) hW
  calc
    _ ≤ ∑ u ∈ U, W * E := (norm_sum_le _ _).trans (Finset.sum_le_sum hEach)
    _ = (U.card : ℝ) * (W * E) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (256 * (X / R) ^ (1 / 6 : ℝ)) * (W * E) := mul_le_mul_of_nonneg_right hCount (mul_nonneg hW hE)
    _ = _ := by ring

/-- The two pointwise column bounds use the same residual representative,
giving its squared norm before counting all sixth parts. -/
theorem small_residual_column_product (F : Finset O) (U : O → Finset O) (X R W L H : ℝ)
    (hR : 1 ≤ R) (hRX : R ≤ X) (hW : 0 ≤ W) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hF : ∀ c ∈ F, c ≠ 0 ∧ N[c] ≤ R)
    (hU : ∀ c ∈ F, ∀ u ∈ U c, u ≠ 0 ∧ N[c * u ^ 6] ≤ X)
    (A B w : O → O → ℂ) (hw : ∀ c ∈ F, ∀ u ∈ U c, ‖w c u‖ ≤ W)
    (hA : ∀ c ∈ F, ∀ u ∈ U c, ‖A c u‖ ≤ L * N[c])
    (hB : ∀ c ∈ F, ∀ u ∈ U c, ‖B c u‖ ≤ H * N[c]) :
    ‖∑ c ∈ F, ∑ u ∈ U c, w c u * (A c u * conj (B c u))‖ ≤
      16384 * W * L * H * X ^ (1 / 6 : ℝ) * R ^ (17 / 6 : ℝ) := by
  have hMass := GoldbachShortResidualSixthFrequencyMass.short_residual_frequency_mass X R hR hRX F U hF hU
  have hNorm (c : O) (hc : c ∈ F) (u : O) (hu : u ∈ U c) :
      ‖w c u * (A c u * conj (B c u))‖ ≤ (W * L * H) * N[c] ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    calc
      _ ≤ W * ((L * N[c]) * (H * N[c])) := by
        gcongr
        · exact hw c hc u hu
        · exact hA c hc u hu
        · exact hB c hc u hu
      _ = _ := by ring
  calc
    _ ≤ ∑ c ∈ F, ∑ u ∈ U c, (W * L * H) * N[c] ^ 2 := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun c hc =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum (hNorm c hc))))
    _ = (W * L * H) * (∑ c ∈ F, ∑ _u ∈ U c, N[c] ^ 2) := by
      simp only [Finset.mul_sum]
    _ ≤ (W * L * H) * (16384 * X ^ (1 / 6 : ℝ) * R ^ (17 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = _ := by ring

#print axioms large_residual_column_product
#print axioms small_residual_column_product

end GoldbachDualResidualBandTransfer
