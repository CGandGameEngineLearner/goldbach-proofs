import ResearchSupport.DeltaGln.CtrRectangle

/-!
Explicit pole-free Perron estimate with an elementary height and absolute constant.
-/
set_option autoImplicit false
set_option linter.style.longLine false

namespace GoldbachGL
open Complex MeasureTheory
noncomputable section
namespace Perron

lemma norm_cutoff_two {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖cutoff x ((2 : ℝ) + t * I)‖ ≤ 8 * (x + 1)^3 * (1 + t^2)⁻¹ := by
  have h1 := norm_hinge (by positivity : 0 < x + 1) (by norm_num : (1/2:ℝ) ≤ 2) t
  have h2 := norm_hinge hx (by norm_num : (1/2:ℝ) ≤ 2) t
  rw [Real.rpow_two] at h1 h2
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have hxx : x ≤ x + 1 := by linarith
  calc
    _ ≤ 4 * (x + 1) * (x + 1)^2 * (1 + t^2)⁻¹ + 4 * (x + 1) * (x + 1)^2 * (1 + t^2)⁻¹ := by gcongr
    _ = _ := by ring

lemma series_bound_two {b : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ D * Real.log k) :
    LSeriesSummable b ((2 : ℝ) : ℂ) ∧ ∀ t : ℝ, ‖LSeries b ((2 : ℝ) + t * I)‖ ≤ 9 * D := by
  have hh : ∀ k, 1 ≤ k → ‖b k‖ ≤ D * (1 + Real.log k) := by
    intro k hk
    refine (hb k hk).trans (mul_le_mul_of_nonneg_left (by linarith) hD)
  obtain ⟨hs,ht⟩ := tsum_norm_term_le hh (by norm_num : (1:ℝ) < 2) le_rfl
  norm_num at ht
  exact ⟨hs, fun t => (norm_LSeries_line_le hs t).trans ht⟩

lemma right_tail {b : ℕ → ℂ} {D T : ℝ} {y : ℕ} (hD : 0 ≤ D) (hT : 0 < T) (hy : 1 ≤ y)
    (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ D * Real.log k) :
    ‖(2 * Real.pi : ℂ) * (∑ k ∈ Finset.Icc 1 y, b k) -
        ∫ t in (-T)..T, cutoff y ((2 : ℝ) + t * I) * LSeries b ((2 : ℝ) + t * I)‖ ≤
      144 * D * ((y : ℝ) + 1)^3 / T := by
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
  obtain ⟨hs,ht⟩ := series_bound_two hD hb
  rw [← integral_cutoff (by norm_num : (1/2:ℝ) ≤ 2) hs hy]
  have hi := integrable_cutoff (by norm_num : (1/2:ℝ) ≤ 2) hs hy'
  refine (norm_integral_sub_le (C := 72 * D * ((y : ℝ) + 1)^3) hT (by positivity) hi
      (fun t => ?_)).trans (le_of_eq (by ring))
  rw [norm_mul]
  exact (mul_le_mul (norm_cutoff_two hy' t) (ht t) (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))

theorem sum_rectangle {b : ℕ → ℂ} {D B σ T : ℝ} {y : ℕ} {G : ℂ → ℂ}
    (hy : 1 ≤ y) (hσ : 1 / 2 ≤ σ) (hσ' : σ ≤ 2) (hT : 1 ≤ T) (hD : 0 ≤ D)
    (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ D * Real.log k)
    (hG : DifferentiableOn ℂ G (Set.Icc σ 2 ×ℂ Set.Icc (-T) T))
    (hB : ∀ s ∈ Set.Icc σ 2 ×ℂ Set.Icc (-T) T, ‖G s‖ ≤ B)
    (he : ∀ t ∈ Set.Icc (-T) T, G ((2 : ℝ) + t * I) = LSeries b ((2 : ℝ) + t * I)) :
    ‖∑ k ∈ Finset.Icc 1 y, b k‖ ≤
      6 * B * ((y : ℝ) + 1)^σ * Real.log (1 + T)
      + 12 * B * ((y : ℝ) + 1)^2 / T + 144 * D * ((y : ℝ) + 1)^3 / T := by
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
  have ht := right_tail hD (by linarith : 0 < T) hy hb
  have hr := right_interval_le hσ hσ' le_rfl hT hy' hG hB
  rw [intervalIntegral.integral_congr (g := fun t : ℝ =>
      cutoff y ((2 : ℝ) + t * I) * LSeries b ((2 : ℝ) + t * I)) (fun t h => by
        rw [Set.uIcc_of_le (by linarith)] at h
        rw [he t h]), Real.rpow_two] at hr
  refine le_trans ?_ ((norm_le_norm_add_norm_sub' _ _).trans (add_le_add hr ht))
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  apply le_mul_of_one_le_left (norm_nonneg _)
  norm_num
  linarith [Real.two_le_pi]

lemma power_height {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) (hyx : y ≤ x)
    {k : ℕ} (hk : k ≤ 4) : (y + 1)^k ≤ (x + 1)^4 := by
  have : 1 ≤ x + 1 := by linarith
  refine le_trans ?_ (pow_le_pow_right₀ this hk)
  gcongr

lemma log_height {x : ℝ} (hx : 1 ≤ x) :
    Real.log (1 + (x + 1)^4) ≤ 5 * (1 + Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hxx : x + 1 ≤ 2 * x := by linarith
  have ht : 1 ≤ (x + 1)^4 := one_le_pow₀ (by linarith)
  have hp : 1 + (x + 1)^4 ≤ 2 * (2*x)^4 := by
    calc
      _ ≤ 2 * (x+1)^4 := by linarith
      _ ≤ _ := by gcongr
  refine (Real.log_le_log (by positivity) hp).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) hx0.ne']
  push_cast
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num), Real.log_nonneg hx]

lemma shift_power {x y σ : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y)
    (hyx : y ≤ x) (hσ : 0 ≤ σ) (hσ' : σ ≤ 2) :
    (y+1)^σ ≤ 4 * x^σ := by
  have hx0 : 0 < x := by linarith
  calc
    _ ≤ (2*x)^σ := Real.rpow_le_rpow (by positivity) (by linarith) hσ
    _ = (2:ℝ)^σ * x^σ := Real.mul_rpow (by norm_num) hx0.le
    _ ≤ (2:ℝ)^(2:ℝ) * x^σ := by gcongr; norm_num
    _ = _ := by norm_num [Real.rpow_two]

end Perron

def perronC : ℝ := 144

theorem perronC_nonneg : 0 ≤ perronC := by norm_num [perronC]

/-- A pole-free strip bound up to height (n+1)^4 gives a uniform estimate at
every integer cutoff y ≤ n, with no loss of power in σ. -/
theorem norm_sum_of_rect {a : ℕ → ℂ} {D B σ : ℝ} {n y : ℕ} {G : ℂ → ℂ}
    (hn : 1 ≤ n) (hy : y ≤ n) (hσ : 1 / 2 ≤ σ) (hσ' : σ ≤ 2)
    (hD : 0 ≤ D) (ha : ∀ k, 1 ≤ k → ‖a k‖ ≤ D * Real.log k)
    (hG : DifferentiableOn ℂ G (Set.Icc σ 2 ×ℂ Set.Icc (-(((n:ℝ)+1)^4)) (((n:ℝ)+1)^4)))
    (hB : ∀ s ∈ Set.Icc σ 2 ×ℂ Set.Icc (-(((n:ℝ)+1)^4)) (((n:ℝ)+1)^4), ‖G s‖ ≤ B)
    (he : ∀ t : ℝ, t ∈ Set.Icc (-(((n:ℝ)+1)^4)) (((n:ℝ)+1)^4) →
      G ((2 : ℝ) + t * I) = LSeries a ((2 : ℝ) + t * I)) :
    ‖∑ k ∈ Finset.Icc 1 y, a k‖ ≤ perronC * (B+D) * (n:ℝ)^σ * (1+Real.log n) := by
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hT : 1 ≤ ((n:ℝ)+1)^4 := one_le_pow₀ (by linarith)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans
    (hB (σ:ℂ) (by simp [mem_reProdIm, hσ']; linarith))
  have hlog := Real.log_natCast_nonneg n
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty, norm_zero]
    have := perronC_nonneg
    positivity
  have hy' : (y:ℝ) ≤ n := by exact_mod_cast hy
  have hσ0 : 0 ≤ σ := by linarith
  have hpow : 1 ≤ (n:ℝ)^σ := Real.one_le_rpow hx hσ0
  have hsize : 1 ≤ (n:ℝ)^σ * (1 + Real.log n) := one_le_mul_of_one_le_of_one_le hpow (by linarith)
  have hlogT : 0 ≤ Real.log (1 + ((n:ℝ)+1)^4) := Real.log_nonneg (by linarith)
  refine (Perron.sum_rectangle hy0 hσ hσ' hT hD ha hG hB he).trans ?_
  have hp := Perron.shift_power hx (Nat.cast_nonneg y) hy' hσ0 hσ'
  have hl := Perron.log_height hx
  have hb2 := Perron.power_height hx (Nat.cast_nonneg y) hy' (by decide : 2 ≤ 4)
  have hb3 := Perron.power_height hx (Nat.cast_nonneg y) hy' (by decide : 3 ≤ 4)
  have hT0 : 0 < ((n:ℝ)+1)^4 := by positivity
  calc
    _ ≤ 6 * B * (4 * (n:ℝ)^σ) * (5 * (1 + Real.log n)) +
        12 * B * ((n:ℝ)+1)^4 / ((n:ℝ)+1)^4 + 144 * D * ((n:ℝ)+1)^4 / ((n:ℝ)+1)^4 := by gcongr
    _ = 120 * B * ((n:ℝ)^σ * (1+Real.log n)) + 12 * B + 144 * D := by
      rw [mul_div_cancel_right₀ _ hT0.ne', mul_div_cancel_right₀ _ hT0.ne']
      ring
    _ ≤ 120 * B * ((n:ℝ)^σ * (1+Real.log n)) + 12 * B * ((n:ℝ)^σ * (1+Real.log n))
          + 144 * D * ((n:ℝ)^σ * (1+Real.log n)) :=
      add_le_add (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hsize))
        (le_mul_of_one_le_right (by positivity) hsize)
    _ ≤ _ := by
      unfold perronC
      linarith [show 0 ≤ B * ((n:ℝ)^σ * (1+Real.log n)) by positivity]

end
end GoldbachGL
