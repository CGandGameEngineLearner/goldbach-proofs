module

public import EHP.QuarticInvariantBound

@[expose] public section

noncomputable section

open Complex

namespace EHP

theorem distance_from_three_value_mean (v₁ v₂ v₃ : ℂ) (δ : ℝ)
    (h12 : ‖v₁ - v₂‖ ≤ 2 * δ) (h13 : ‖v₁ - v₃‖ ≤ 2 * δ) :
    ‖v₁ - (v₁ + v₂ + v₃) / 3‖ ≤ 4 * δ / 3 := by
  have he : v₁ - (v₁ + v₂ + v₃) / 3 = ((v₁ - v₂) + (v₁ - v₃)) / 3 := by ring
  rw [he, norm_div]
  norm_num only [norm_ofNat]
  have H := norm_add_le (v₁ - v₂) (v₁ - v₃)
  linarith

/-- Diameter estimates for the centered symmetric functions of three
complex numbers. Repetitions are allowed. -/
theorem three_value_invariant_bounds (v₁ v₂ v₃ : ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h12 : ‖v₁ - v₂‖ ≤ 2 * δ) (h13 : ‖v₁ - v₃‖ ≤ 2 * δ)
    (h23 : ‖v₂ - v₃‖ ≤ 2 * δ) :
    let m := (v₁ + v₂ + v₃) / 3
    let u₁ := v₁ - m
    let u₂ := v₂ - m
    let u₃ := v₃ - m
    ‖u₁ * u₂ + u₁ * u₃ + u₂ * u₃‖ ≤ 2 * δ ^ 2 ∧
      ‖u₁ * u₂ * u₃‖ ≤ (64 / 27) * δ ^ 3 := by
  dsimp only
  let m := (v₁ + v₂ + v₃) / 3
  have h21 : ‖v₂ - v₁‖ ≤ 2 * δ := by simpa only [norm_sub_rev] using h12
  have h31 : ‖v₃ - v₁‖ ≤ 2 * δ := by simpa only [norm_sub_rev] using h13
  have h32 : ‖v₃ - v₂‖ ≤ 2 * δ := by simpa only [norm_sub_rev] using h23
  have hu1 : ‖v₁ - m‖ ≤ 4 * δ / 3 := distance_from_three_value_mean v₁ v₂ v₃ δ h12 h13
  have hu2 : ‖v₂ - m‖ ≤ 4 * δ / 3 := by
    have H := distance_from_three_value_mean v₂ v₁ v₃ δ h21 h23
    simpa only [m, add_comm v₂ v₁] using H
  have hu3 : ‖v₃ - m‖ ≤ 4 * δ / 3 := by
    have H := distance_from_three_value_mean v₃ v₁ v₂ δ h31 h32
    have he : (v₃ + v₁ + v₂) / 3 = m := by dsimp only [m]; ring
    simpa only [he] using H
  constructor
  · have he : (v₁ - m) * (v₂ - m) + (v₁ - m) * (v₃ - m) + (v₂ - m) * (v₃ - m) =
        -((v₁ - v₂) ^ 2 + (v₁ - v₃) ^ 2 + (v₂ - v₃) ^ 2) / 6 := by dsimp only [m]; ring
    change ‖(v₁ - m) * (v₂ - m) + (v₁ - m) * (v₃ - m) + (v₂ - m) * (v₃ - m)‖ ≤ _
    rw [he, norm_div, norm_neg]
    norm_num only [norm_ofNat]
    have H := (norm_add_le ((v₁ - v₂) ^ 2 + (v₁ - v₃) ^ 2) ((v₂ - v₃) ^ 2)).trans
      (add_le_add (norm_add_le ((v₁ - v₂) ^ 2) ((v₁ - v₃) ^ 2)) (le_refl _))
    simp only [norm_pow] at H
    have H12 := pow_le_pow_left₀ (norm_nonneg _) h12 2
    have H13 := pow_le_pow_left₀ (norm_nonneg _) h13 2
    have H23 := pow_le_pow_left₀ (norm_nonneg _) h23 2
    nlinarith
  · change ‖(v₁ - m) * (v₂ - m) * (v₃ - m)‖ ≤ _
    rw [norm_mul, norm_mul]
    calc
      ‖v₁ - m‖ * ‖v₂ - m‖ * ‖v₃ - m‖ ≤ (4 * δ / 3) * (4 * δ / 3) * (4 * δ / 3) := by
        gcongr
      _ = (64 / 27) * δ ^ 3 := by ring

end EHP
