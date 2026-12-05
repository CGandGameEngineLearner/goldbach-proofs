import GbSexticAnalyticArithmetic

namespace GoldbachSexticCumulativeBootstrap

noncomputable def thresholdExponent (α : ℝ) : ℝ := 2 - 6 / (6 * α - 1)

noncomputable def nextExponent (α : ℝ) : ℝ := 2 - 5 / (6 * α - 1)

noncomputable def raisedCap (α A B : ℝ) : ℝ := max A (B ^ thresholdExponent α)

private theorem denominator_pos {α : ℝ} (hα : 7 / 6 ≤ α) : 0 < 6 * α - 1 := by
  linarith only [hα]

private theorem threshold_le_next {α : ℝ} (hα : 7 / 6 ≤ α) :
    thresholdExponent α ≤ nextExponent α := by
  unfold thresholdExponent nextExponent
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) (denominator_pos hα).le) _

private theorem next_le_two {α : ℝ} (hα : 7 / 6 ≤ α) : nextExponent α ≤ 2 := by
  unfold nextExponent
  exact sub_le_self _ (div_nonneg (by norm_num) (denominator_pos hα).le)

private theorem threshold_mixed_exponent {α : ℝ} (hα : 7 / 6 ≤ α) :
    thresholdExponent α * (1 - α) + (2 * α - 1) = nextExponent α := by
  unfold thresholdExponent nextExponent
  field_simp [(denominator_pos hα).ne']
  ring

private theorem threshold_first_mixed_exponent {α : ℝ} (hα : 7 / 6 ≤ α) :
    thresholdExponent α * (5 / 6) + 1 / 3 = nextExponent α := by
  unfold thresholdExponent nextExponent
  field_simp [(denominator_pos hα).ne']
  ring

theorem raisedCap_le_mul_sq {α A B : ℝ} (hα : 7 / 6 ≤ α) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    raisedCap α A B ≤ A * B ^ 2 := by
  have hBsq : 1 ≤ B ^ 2 := one_le_pow₀ hB
  apply max_le
  · exact le_mul_of_one_le_right (zero_le_one.trans hA) hBsq
  · calc
      B ^ thresholdExponent α ≤ B ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hB ((threshold_le_next hα).trans (next_le_two hα))
      _ = B ^ 2 := by norm_num
      _ ≤ A * B ^ 2 := le_mul_of_one_le_left (sq_nonneg B) hA

theorem raisedCap_error_bound {α A B : ℝ} (hα : 7 / 6 ≤ α) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    let A₀ := raisedCap α A B
    A₀ + A₀ ^ (1 - α) * B ^ (2 * α - 1) + A₀ ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) ≤
      3 * (A + B ^ nextExponent α + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ)) := by
  dsimp only
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hcap : raisedCap α A B ≤ A + B ^ nextExponent α := by
    have hb := Real.rpow_le_rpow_of_exponent_le hB (threshold_le_next hα)
    refine max_le ?_ ?_
    · exact le_add_of_nonneg_right (Real.rpow_nonneg hBpos.le _)
    · exact hb.trans (le_add_of_nonneg_left (zero_le_one.trans hA))
  have hmix : raisedCap α A B ^ (1 - α) * B ^ (2 * α - 1) ≤ B ^ nextExponent α := by
    calc
      _ ≤ (B ^ thresholdExponent α) ^ (1 - α) * B ^ (2 * α - 1) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hBpos _) (le_max_right _ _)
            (by linarith only [hα])) (Real.rpow_nonneg hBpos.le _)
      _ = B ^ nextExponent α := by
        rw [← Real.rpow_mul hBpos.le, ← Real.rpow_add hBpos, threshold_mixed_exponent hα]
  have hfirstMixed : raisedCap α A B ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) ≤
      A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) + B ^ nextExponent α := by
    unfold raisedCap
    rcases le_total (B ^ thresholdExponent α) A with h | h
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hBpos.le _)
    · rw [max_eq_right h, ← Real.rpow_mul hBpos.le, ← Real.rpow_add hBpos,
        threshold_first_mixed_exponent hα]
      exact le_add_of_nonneg_left (by positivity)
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hcross : 0 ≤ A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) := by positivity
  linarith only [hcap, hmix, hfirstMixed, hA0, hcross]

/-- One cumulative large-sieve bootstrap step with the scale loss absorbed into `ε`. -/
theorem cumulative_step (Λ : ℝ → ℝ → ℝ) (α : ℝ) (hα : 7 / 6 ≤ α)
    (hMono : ∀ B, Monotone fun A => Λ A B)
    (hEstimate : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
        Λ A B ≤ C * (A * B) ^ δ *
          (A + A ^ (1 - α) * B ^ (2 * α - 1) + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      Λ A B ≤ C * (A * B) ^ ε * (A + B ^ nextExponent α + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ)) := by
  intro ε hε
  obtain ⟨C, hC, hEstimate⟩ := hEstimate (ε / 3) (by positivity)
  refine ⟨3 * C, by positivity, ?_⟩
  intro A B hA hB
  let A₀ := raisedCap α A B
  have hAA₀ : A ≤ A₀ := le_max_left _ _
  have hA₀ : 1 ≤ A₀ := hA.trans hAA₀
  have hCubed : A₀ * B ≤ (A * B) ^ 3 := by
    calc
      A₀ * B ≤ (A * B ^ 2) * B :=
        mul_le_mul_of_nonneg_right (raisedCap_le_mul_sq hα hA hB) (zero_le_one.trans hB)
      _ = A * B ^ 3 := by ring
      _ ≤ A ^ 3 * B ^ 3 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa only [pow_one] using pow_le_pow_right₀ hA (by decide : (1 : ℕ) ≤ 3)
      _ = (A * B) ^ 3 := by ring
  have hPower : (A₀ * B) ^ (ε / 3) ≤ (A * B) ^ ε := by
    calc
      _ ≤ ((A * B) ^ 3) ^ (ε / 3) := Real.rpow_le_rpow (by positivity) hCubed (by positivity)
      _ = (A * B) ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        ring
  calc
    Λ A B ≤ Λ A₀ B := hMono B hAA₀
    _ ≤ C * (A₀ * B) ^ (ε / 3) *
        (A₀ + A₀ ^ (1 - α) * B ^ (2 * α - 1) + A₀ ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ)) :=
      hEstimate A₀ B hA₀ hB
    _ ≤ C * (A * B) ^ ε *
        (3 * (A + B ^ nextExponent α + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ))) := by
      gcongr
      exact raisedCap_error_bound hα hA hB
    _ = 3 * C * (A * B) ^ ε * (A + B ^ nextExponent α + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ)) := by
      ring

end GoldbachSexticCumulativeBootstrap
