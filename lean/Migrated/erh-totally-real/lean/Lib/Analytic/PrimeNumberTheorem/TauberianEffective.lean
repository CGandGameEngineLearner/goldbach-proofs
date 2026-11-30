import Lib.Analytic.PrimeNumberTheorem.Tauberian

/-!
# The exponential-decay Tauberian theorem with an explicit threshold

`New.eventually_abs_le_exp_neg_of_transform` bounds a Lipschitz function `R` whose transform is
`(F s - F 1) / (s - 1)` with `F` holomorphic and bounded on `re s ≥ 1 - η`, for all large
arguments. Its proof gives an inequality at every point `u ≥ 1` past an explicit threshold, with
the Lipschitz constant `L` and the bound `M` of `F` entering linearly. That inequality is stated
here. It is what a family of remainders needs when `L` and `M` vary with the member of the family.
-/

open Complex Filter MeasureTheory Metric Set Topology

open scoped Nat Real

namespace New

variable {R : ℝ → ℝ} {F : ℂ → ℂ} {L : ℝ}

/-- **The Tauberian theorem at a given point.** Let `R` be measurable and Lipschitz with constant
`L` on steps of length at most `1` in `[0, ∞)`, with transform
`∫₀^∞ R(v) e^{(1 - s) v} dv = (F s - F 1) / (s - 1)` in `re s > 2`, where `F` is holomorphic and
at most `M` in norm on `re s ≥ 1 - η`. Then for `0 < γ < η` and every `u ≥ 1` with
`max 1 (max (η / 2) (γ η / (η - γ))) < exp (2 γ u)`,
`|R u| ≤ (L (u + 1) + M e (1 + |log (4 / η)| + 2 γ u)) exp (-γ u)`. -/
theorem abs_le_exp_neg_of_transform (hR : Measurable R)
    (h_lip : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ u + 1 → |R v - R u| ≤ L * (v - u))
    (h_transform : ∀ s : ℂ, 2 < s.re →
      (F s - F 1) / (s - 1) = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v))
    {η M : ℝ} (hη : 0 < η)
    (hF : ∀ s : ℂ, 1 - η ≤ s.re → DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ M)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < η) {u : ℝ} (hu1 : 1 ≤ u)
    (hexp : max 1 (max (η / 2) (γ * η / (η - γ))) < rexp (2 * γ * u)) :
    |R u| ≤ (L * (u + 1) + M * rexp 1 * (1 + |Real.log (4 / η)| + 2 * γ * u)) *
      rexp (-(γ * u)) := by
  have hM : 0 ≤ M := (norm_nonneg (F 1)).trans (hF 1 (by simpa using hη.le)).2
  have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (h_lip 0 1 le_rfl zero_le_one (by simp))
  have Φ_eq (s : ℂ) (hs : 2 < s.re) :
      dslope F 1 s = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v) := by
    have hs_ne : s ≠ 1 := fun h ↦ by norm_num [h] at hs
    rw [← h_transform s hs, dslope_of_ne _ hs_ne, slope_def_field]
  let C_log : ℝ := 1 + |Real.log (4 / η)|
  have hC_log_nn : 0 ≤ C_log := by positivity
  have hu_pos : 0 < u := one_pos.trans_le hu1
  let k : ℕ := ⌊u * rexp (2 * γ * u)⌋₊
  have hk_ge : u * rexp (2 * γ * u) ≤ k + 1 := (Nat.lt_floor_add_one _).le
  have hk_le : (k : ℝ) ≤ u * rexp (2 * γ * u) := Nat.floor_le (by positivity)
  have h_one_le_exp : 1 ≤ rexp (2 * γ * u) := ((le_max_left _ _).trans_lt hexp).le
  have h_u_exp_ge : 1 ≤ u * rexp (2 * γ * u) := one_le_mul_of_one_le_of_one_le hu1 h_one_le_exp
  have hk1_le : (k : ℝ) + 1 ≤ 2 * (u * rexp (2 * γ * u)) := by linarith
  let H : ℝ := (k + 1) / u
  have hH_ge : rexp (2 * γ * u) ≤ H := (le_div_iff₀ hu_pos).2 (by linarith)
  have hH_le : H ≤ 2 * rexp (2 * γ * u) := (div_le_iff₀ hu_pos).2 (by linarith)
  have hH_gt : 1 < H := ((le_max_left _ _).trans_lt hexp).trans_le hH_ge
  have hH_pos : 0 < H := one_pos.trans hH_gt
  have hη_half_le : η / 2 ≤ H :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hexp).le.trans hH_ge
  have hH_ratio : γ / H ≤ η / (H + η) := by
    have h1 : γ * η / (η - γ) ≤ H :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hexp).le.trans hH_ge
    have h2 : γ * η ≤ H * (η - γ) := (div_le_iff₀ (by linarith)).1 h1
    rw [div_le_div_iff₀ hH_pos (by positivity)]
    linarith
  let coeff : ℂ := (-H) ^ k * H / k ! * iteratedDeriv k (dslope F 1) (1 + H)
  let δ : ℝ := u * rexp (-(γ * u))
  have hδ_pos : 0 < δ := by positivity
  have h_close : ‖coeff - R u‖ ≤ L * (u + 1) * rexp (-(γ * u)) := by
    calc ‖coeff - R u‖ ≤ L * (δ + u ^ 2 / (k + 1) / δ) :=
          norm_taylorCoeff_transform_sub_le_of_lipschitz hR
            (fun x hx y hy ↦ abs_sub_le_of_unit_steps h_lip hx hy) Φ_eq hu_pos hδ_pos rfl hH_gt
      _ ≤ L * (u * rexp (-(γ * u)) +
            u ^ 2 / (u * rexp (2 * γ * u)) / (u * rexp (-(γ * u)))) := by
          gcongr
      _ = L * (u + 1) * rexp (-(γ * u)) := by
          have h_term : u ^ 2 / (u * rexp (2 * γ * u)) / (u * rexp (-(γ * u))) =
              rexp (-(γ * u)) := by
            rw [div_div, show u * rexp (2 * γ * u) * (u * rexp (-(γ * u))) =
              u ^ 2 * rexp (γ * u) by
              rw [show u * rexp (2 * γ * u) * (u * rexp (-(γ * u))) =
                u ^ 2 * (rexp (2 * γ * u) * rexp (-(γ * u))) by ring, ← Real.exp_add]
              congr 2; ring]
            rw [div_mul_eq_div_div, div_self (pow_ne_zero 2 hu_pos.ne'), one_div, Real.exp_neg]
          rw [h_term]; ring
  have h_disc (s : ℂ) (hs : s ∈ closedBall (1 + H : ℂ) (H + η)) :
      DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ M := by
    refine hF s ?_
    rw [mem_closedBall_iff_norm] at hs
    have h_re : |s.re - (1 + H)| ≤ H + η := by simpa using (abs_re_le_norm _).trans hs
    linarith [abs_le.1 h_re]
  have h_small : ‖coeff‖ ≤ M * rexp 1 * (C_log + 2 * γ * u) * rexp (-(γ * u)) := by
    have h_gain : γ * u - 1 ≤ (k : ℝ) * (η / (H + η)) := by
      have h1 : γ * u ≤ (k + 1 : ℝ) * (η / (H + η)) := by
        calc γ * u = (k + 1 : ℝ) * (γ / H) := by
              dsimp only [H]
              field_simp [hu_pos.ne', hH_pos.ne']
          _ ≤ (k + 1 : ℝ) * (η / (H + η)) := by gcongr
      have h2 : η / (H + η) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      linarith
    have h_log_max : 1 + Real.log (max 1 (2 * H / η)) ≤ C_log + 2 * γ * u := by
      have h1 : 1 ≤ 2 * H / η := (one_le_div hη).2 (by linarith)
      rw [max_eq_right h1]
      have h2 : 2 * H / η ≤ (4 / η) * rexp (2 * γ * u) := by
        calc 2 * H / η ≤ 2 * (2 * rexp (2 * γ * u)) / η := by gcongr
          _ = (4 / η) * rexp (2 * γ * u) := by ring
      have h3 : Real.log (2 * H / η) ≤ Real.log (4 / η) + 2 * γ * u := by
        calc Real.log (2 * H / η) ≤ Real.log ((4 / η) * rexp (2 * γ * u)) :=
              Real.log_le_log (by positivity) h2
          _ = Real.log (4 / η) + 2 * γ * u := by
              rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      dsimp only [C_log]
      linarith [le_abs_self (Real.log (4 / η))]
    calc ‖coeff‖ ≤ M * (1 + Real.log (max 1 (2 * H / η))) * rexp (-((k : ℝ) * (η / (H + η)))) :=
          norm_taylorCoeff_dslope_le hH_pos hη h_disc k
      _ ≤ M * (C_log + 2 * γ * u) * rexp (-(γ * u - 1)) := by gcongr
      _ = M * rexp 1 * (C_log + 2 * γ * u) * rexp (-(γ * u)) := by
          rw [neg_sub, sub_eq_add_neg, Real.exp_add]
          ring
  calc |R u| = ‖coeff - (coeff - R u)‖ := by simp
    _ ≤ ‖coeff‖ + ‖coeff - R u‖ := norm_sub_le _ _
    _ ≤ M * rexp 1 * (C_log + 2 * γ * u) * rexp (-(γ * u)) + L * (u + 1) * rexp (-(γ * u)) :=
        add_le_add h_small h_close
    _ = (L * (u + 1) + M * rexp 1 * (1 + |Real.log (4 / η)| + 2 * γ * u)) * rexp (-(γ * u)) := by
        dsimp only [C_log]; ring

end New
