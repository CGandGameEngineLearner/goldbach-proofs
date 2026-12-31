import Conjectures.EdgePublic.GeoSmoothSlowFieldLocalEnergyDecay.ArcPhaseCore

noncomputable section
namespace GeoSlowDecay

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical

private lemma arc_subcase3b_finish {s ρ Mβ Cβ C₀ θ₀ : ℝ}
    (hs : 1 ≤ s) (hρ : 4 ≤ ρ) {n : ℕ} (hn_ge : 24 ≤ n)
    (hCβ_eq : Cβ = (max Mβ 1) ^ 2)
    (hC₀_eq : C₀ = 6000 + 400 * Real.pi ^ 2 * Cβ)
    {u : ℝ → ℂ} {a : ℝ → ℝ} {D_y : ℝ → ℂ} {J : ℝ}
    (hJ_nn : 0 ≤ J)
    {v : ℝ → ℂ} {a₁ : ℝ → ℝ} {Dv : ℝ → ℂ}
    (hv_eq : ∀ θ, v θ = u (θ + θ₀))
    (ha₁_eq : ∀ θ, a₁ θ = a (θ + θ₀))
    (hv_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) v)
    (ha₁_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) a₁)
    (hv_per : Function.Periodic v (2 * Real.pi))
    (ha₁_per : Function.Periodic a₁ (2 * Real.pi))
    (hv17 : ∀ θ : ℝ, ‖v θ‖ ^ 2 ≤ 17)
    (hDv_def : ∀ θ : ℝ, Dv θ = (ρ : ℂ)⁻¹ * deriv v θ - Complex.I * (a₁ θ : ℂ) * v θ)
    (hDv_eq : ∀ θ : ℝ, Dv θ = D_y (θ + θ₀))
    (hDv_c : Continuous Dv)
    (hDv_per : Function.Periodic Dv (2 * Real.pi))
    (hJ_eq : ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) = J)
    (hℓ_lo : 1 ≤ ρ * (2 * Real.pi / (n : ℝ)))
    (hℓ_hi : ρ * (2 * Real.pi / (n : ℝ)) ≤ 2)
    (hbad_arc_lb' : ∀ (v : ℝ → ℂ) (a_fn : ℝ → ℝ) (a₀ : ℝ),
      ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) v → Continuous a_fn →
      (∃ θ ∈ Icc a₀ (a₀ + 2 * Real.pi / (n : ℝ)), ‖v θ‖ ≤ 1 / 2) →
      (49 / 2048 : ℝ) ≤ ρ * ∫ θ in a₀..(a₀ + 2 * Real.pi / (n : ℝ)),
        (‖(ρ : ℂ)⁻¹ * deriv v θ - Complex.I * (a_fn θ : ℂ) * v θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2))
    (bad : ℕ → Prop)
    (hbad_def : ∀ k : ℕ, bad k = ∃ θ ∈ Icc ((k : ℝ) * (2 * Real.pi / (n : ℝ))) (((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ))), ‖v θ‖ ≤ 1 / 2)
    (S : Finset ℕ) (hS_eq : S = (Finset.range n).filter bad)
    (hS_pos : ∀ k ∈ S, 1 ≤ k ∧ k < n)
    (hgood_lb : ∀ k < n, k ∉ S → ∀ θ ∈ Icc ((k : ℝ) * (2 * Real.pi / (n : ℝ))) (((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ))), 1 / 2 < ‖v θ‖)
    (arcChi : ℕ → ℝ → ℝ)
    (harc_one : ∀ (k : ℕ) (θ : ℝ), (k : ℝ) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 16 ≤ θ →
      θ ≤ ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 16 → arcChi k θ = 1)
    (harc_zero_Icc : ∀ (k : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 2 * Real.pi →
      (k + 1 < n ∨ (2 * Real.pi / (n : ℝ)) / 4 ≤ θ ∧ θ ≤ 2 * Real.pi - (2 * Real.pi / (n : ℝ)) / 4) →
      (θ ≤ (k : ℝ) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 4 ∨
        ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4 ≤ θ) →
      1 ≤ k → k < n → arcChi k θ = 0)
    (χ_prod : ℝ → ℝ) (hχ_eq : ∀ θ, χ_prod θ = 1 - ∏ k ∈ S, (1 - arcChi k θ))
    (g_raw f₀ : ℝ → ℝ)
    (hg_raw_eq : ∀ θ, g_raw θ = if ‖v θ‖ ≤ 1 / 4 then 0 else (starRingEnd ℂ (v θ) * deriv v θ).im / ‖v θ‖ ^ 2)
    (hf₀_eq : ∀ θ, f₀ θ = (1 - χ_prod θ) * g_raw θ + χ_prod θ * (ρ * a₁ θ))
    (hf₀_aerr : ∀ θ : ℝ, (a₁ θ - ρ⁻¹ * f₀ θ) ^ 2 ≤ 4 * ‖Dv θ‖ ^ 2)
    (chainEnds : Finset ℕ) (hce_eq : chainEnds = S.filter (fun k => k + 1 ∉ S))
    (corr : ℕ → ℝ) (hcorr_bd : ∀ k, |corr k| ≤ Real.pi)
    (β₀ : ℝ → ℝ) (hMβ : ∀ t ∈ Icc (0 : ℝ) 1, ‖β₀ t‖ ≤ Mβ)
    (β_per : ℕ → ℝ → ℝ)
    (hβ_eq : ∀ k θ, β_per k θ = (2 * Real.pi / (n : ℝ))⁻¹ * β₀ ((θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ) - (k : ℝ) * (2 * Real.pi / (n : ℝ))) / (2 * Real.pi / (n : ℝ))))
    (hβ_supp_Icc : ∀ k θ, 1 ≤ k → k < n → 0 ≤ θ → θ < 2 * Real.pi →
      (θ ≤ (k : ℝ) * (2 * Real.pi / (n : ℝ)) ∨ ((k : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) ≤ θ) → β_per k θ = 0)
    (hβ_cd : ∀ k, 1 ≤ k → k < n → ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (β_per k))
    (hβ_per : ∀ k, Function.Periodic (β_per k) (2 * Real.pi))
    (ψ' φ : ℝ → ℝ)
    (hψ'_eq : ∀ θ, ψ' θ = f₀ θ + ∑ k ∈ chainEnds, corr k * β_per k θ)
    (hψ'_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) ψ')
    (hψ'_per : Function.Periodic ψ' (2 * Real.pi))
    (hφ_eq : ∀ θ, φ θ = Complex.arg (v ((2 * Real.pi / (n : ℝ)) / 4)) + ∫ t in ((2 * Real.pi / (n : ℝ)) / 4)..θ, ψ' t)
    (hφ_hd : ∀ θ : ℝ, HasDerivAt φ (ψ' θ) θ)
    (hφ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) φ)
    (halign_pt : ∀ (g : ℕ), g ≤ n → g ∉ S →
      ∀ θ ∈ Icc ((g : ℝ) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4) (((g : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 4),
      Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ = (‖v θ‖ : ℂ)) :
    ∃ (φ_orig : ℝ → ℝ) (m : ℤ),
      ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) φ_orig ∧
      (∀ θ : ℝ, φ_orig (θ + 2 * Real.pi) = φ_orig θ + 2 * Real.pi * (m : ℝ)) ∧
      ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (‖Complex.exp (-Complex.I * (φ_orig θ : ℂ)) * u θ - 1‖ ^ 2 +
         ‖D_y θ‖ ^ 2 + (a θ - ρ⁻¹ * deriv φ_orig θ) ^ 2)) ≤ C₀ * J := by
  set h : ℝ := 2 * Real.pi / (n : ℝ) with hh_def
  have hρ_pos : 0 < ρ := by linarith only [hρ]
  have hn_pos : 0 < n := by omega
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hh_pos : 0 < h := by rw [hh_def]; positivity
  have hnh0 : (n : ℝ) * h = 2 * Real.pi := by rw [hh_def]; exact mul_div_cancel₀ _ hnr_pos.ne'
  -- Extract `m : ℤ` from `φ(2π + h/4) - φ(h/4) ≡ 0 (mod 2π)`!
  have hφ_per_m : ∃ m : ℤ, ∀ θ : ℝ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi * (m : ℝ) := by
    have hgood0' : 0 ∉ S := fun h0 => by linarith only [(hS_pos 0 h0).1]
    have hgoodn' : n ∉ S := fun hn => by linarith only [(hS_pos n hn).2]
    have h0_mem : h / 4 ∈ Icc ((0 : ℕ) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4)
        ((((0 : ℕ) : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 4) := by
      change h / 4 ∈ Icc (((0 : ℕ) : ℝ) * h + h / 4) ((((0 : ℕ) : ℝ) + 1) * h - h / 4)
      exact ⟨by simp only [Nat.cast_zero, zero_mul, zero_add]; exact le_rfl,
             by simp only [Nat.cast_zero, zero_add, one_mul]; linarith only [hh_pos]⟩
    have hn_mem : 2 * Real.pi + h / 4 ∈ Icc ((n : ℝ) * (2 * Real.pi / (n : ℝ)) + (2 * Real.pi / (n : ℝ)) / 4)
        (((n : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) - (2 * Real.pi / (n : ℝ)) / 4) := by
      change 2 * Real.pi + h / 4 ∈ Icc ((n : ℝ) * h + h / 4) (((n : ℝ) + 1) * h - h / 4)
      exact ⟨by linarith only [hnh0], by linarith only [hnh0, hh_pos]⟩
    have ha1 := halign_pt 0 (by omega) hgood0' (h / 4) h0_mem
    have ha2 := halign_pt n le_rfl hgoodn' (2 * Real.pi + h / 4) hn_mem
    rw [show v (2 * Real.pi + h / 4) = v (h / 4) by rw [add_comm, hv_per (h / 4)]] at ha2
    have hne : v (h / 4) ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le (by norm_num) (hgood_lb 0 hn_pos hgood0' (h / 4) ⟨by simp only [Nat.cast_zero, zero_mul]; linarith only [hh_pos], by simp only [Nat.cast_zero, zero_add, one_mul]; linarith only [hh_pos]⟩).le).ne'
    have he : Complex.exp (-Complex.I * (φ (2 * Real.pi + h / 4) : ℂ)) = Complex.exp (-Complex.I * (φ (h / 4) : ℂ)) :=
      mul_right_cancel₀ hne (ha2.trans ha1.symm)
    have h1 : Complex.exp (((φ (2 * Real.pi + h / 4) - φ (h / 4) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [show ((φ (2 * Real.pi + h / 4) - φ (h / 4) : ℝ) : ℂ) * Complex.I =
          -Complex.I * (φ (h / 4) : ℂ) - (-Complex.I * (φ (2 * Real.pi + h / 4) : ℂ)) by push_cast; ring,
        Complex.exp_sub, he, div_self (Complex.exp_ne_zero _)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have hmr : φ (2 * Real.pi + h / 4) - φ (h / 4) = 2 * Real.pi * (m : ℝ) := by
      have him := congr_arg Complex.im hm; simp [Complex.mul_im] at him; linarith only [him]
    refine ⟨m, fun θ => ?_⟩
    have hd : ∀ x : ℝ, φ (x + 2 * Real.pi) - φ x = ∫ t in (0 : ℝ)..(2 * Real.pi), ψ' t := fun x => by
      have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := ψ')
        (hψ'_cd.continuous.intervalIntegrable (μ := volume) (h / 4) x)
        (hψ'_cd.continuous.intervalIntegrable (μ := volume) x (x + 2 * Real.pi))
      have hp := hψ'_per.intervalIntegral_add_eq x 0; simp only [zero_add] at hp
      rw [hφ_eq, hφ_eq]; linarith only [ha, hp]
    have hdθ := hd θ
    have hd4 := hd (h / 4)
    rw [show h / 4 + 2 * Real.pi = 2 * Real.pi + h / 4 by ring] at hd4
    linarith only [hdθ, hd4, hmr]
  obtain ⟨m, hm_per⟩ := hφ_per_m
  -- Total `L^2` bound over `[0, 2π]` decomposed into the `n` arcs `[g h, (g+1) h]`!
  let E_fn (θ : ℝ) : ℝ :=
    ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * v θ - 1‖ ^ 2 + ‖Dv θ‖ ^ 2 + (a₁ θ - ρ⁻¹ * deriv φ θ) ^ 2
  have hE_c : Continuous E_fn :=
    ((((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ_cd.continuous))).mul hv_cd.continuous).sub continuous_const).norm.pow 2 |>.add
      (hDv_c.norm.pow 2)).add ((ha₁_cd.continuous.sub (continuous_const.mul (hφ_cd.continuous_deriv one_le_smTop))).pow 2)
  have hnh : (n : ℝ) * h = 2 * Real.pi := hnh0
  have hsum_part : ∀ (f : ℝ → ℝ), Continuous f →
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) = ∑ g ∈ Finset.range n, ∫ θ in ((g : ℝ) * h)..(((g : ℝ) + 1) * h), f θ := fun f hf => by
    have hpart : ∀ q : ℕ, (∫ θ in (0 : ℝ)..((q : ℝ) * h), f θ) =
        ∑ g ∈ Finset.range q, ∫ θ in ((g : ℝ) * h)..(((g : ℝ) + 1) * h), f θ := fun q => by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Finset.sum_range_succ, ← ih]
        simpa [Nat.cast_succ, add_mul, one_mul] using
          (intervalIntegral.integral_add_adjacent_intervals
            (hf.intervalIntegrable (μ := volume) 0 ((q : ℝ) * h))
            (hf.intervalIntegrable (μ := volume) ((q : ℝ) * h) (((q : ℝ) + 1) * h))).symm
    simpa [hnh] using hpart n
  have harc_bd := arc_one_arc_bd hs hρ hn_ge hv_cd hv17 Dv hDv_c S hS_pos hgood_lb arcChi harc_one harc_zero_Icc
    χ_prod hχ_eq g_raw f₀ hg_raw_eq hf₀_eq hf₀_aerr
    chainEnds hce_eq corr hcorr_bd β₀ hMβ β_per hβ_eq hβ_supp_Icc hβ_cd hβ_per
    ψ' φ hψ'_eq hφ_hd halign_pt E_fn (fun _ => rfl) hE_c hℓ_lo hℓ_hi
  -- Sum `harc_bd` over `g ∈ Finset.range n` and charge `S.card` to `J`!
  have hS_lb : (S.card : ℝ) * (49 / 2048) ≤ J := by
    rw [← hJ_eq, hsum_part (fun θ => ‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) ((hDv_c.norm.pow 2).add (continuous_const.mul ((continuous_const.sub (hv_cd.continuous.norm.pow 2)).pow 2))), Finset.mul_sum]
    calc (S.card : ℝ) * (49 / 2048)
        = ∑ _k ∈ S, (49 / 2048 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, ρ * ∫ θ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) :=
          Finset.sum_le_sum fun k hk => by
            have hk_b : bad k := (Finset.mem_filter.mp (hS_eq ▸ hk)).2
            rw [hbad_def] at hk_b
            have hlb := hbad_arc_lb' v a₁ ((k : ℝ) * h) hv_cd ha₁_cd.continuous (by simpa only [add_mul, one_mul] using hk_b)
            have hcongr : ∫ θ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) =
                ∫ θ in ((k : ℝ) * h)..((k : ℝ) * h + h), (‖(ρ : ℂ)⁻¹ * deriv v θ - Complex.I * (a₁ θ : ℂ) * v θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) := by
              rw [show ((k : ℝ) + 1) * h = (k : ℝ) * h + h by ring]
              exact intervalIntegral.integral_congr fun θ _ => by rw [hDv_def θ]
            rw [hcongr]; exact hlb
      _ ≤ ∑ k ∈ Finset.range n, ρ * ∫ θ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (by rw [hS_eq]; exact Finset.filter_subset _ _) fun k _ _ =>
            mul_nonneg hρ_pos.le (intervalIntegral.integral_nonneg (by linarith only [hh_pos]) fun θ _ =>
              by have : 0 ≤ s := by { linarith only [hs] }; positivity)
  have hsum_R : (∑ g ∈ Finset.range n, if g + 1 ∈ S then (18 : ℝ) else 0) ≤ (S.card : ℝ) * 18 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.range n).filter (fun g => g + 1 ∈ S)).card ≤ S.card :=
      Finset.card_le_card_of_injOn (· + 1) (fun g hg => (Finset.mem_filter.mp hg).2)
        (fun a _ b _ h => by dsimp only at h; omega)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
  have hsum_L : (∑ g ∈ Finset.range n, if (1 ≤ g ∧ g - 1 ∈ S) ∨ (g = 0 ∧ n - 1 ∈ S) then (18 : ℝ) else 0) ≤ (S.card : ℝ) * 18 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.range n).filter (fun g => (1 ≤ g ∧ g - 1 ∈ S) ∨ (g = 0 ∧ n - 1 ∈ S))).card ≤ S.card :=
      Finset.card_le_card_of_injOn (fun g => if g = 0 then n - 1 else g - 1)
        (fun g hg => by
          rcases (Finset.mem_filter.mp hg).2 with ⟨h1, hS⟩ | ⟨h0, hS⟩
          · dsimp only; rw [ite_eq_right (by omega : g ≠ 0)]; exact hS
          · dsimp only; rw [ite_eq_left h0]; exact hS)
        (fun a ha b hb h => by
          have ha_lt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
          have hb_lt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
          by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> simp only [ha0, hb0, ite_true, ite_false] at h <;> omega)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
  have hsum_mid : (∑ g ∈ Finset.range n, if g ∈ S then 72 + Real.pi ^ 2 * Cβ else 0) = (S.card : ℝ) * (72 + Real.pi ^ 2 * Cβ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hf : (Finset.range n).filter (· ∈ S) = S := by rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (by rw [hS_eq]; exact Finset.filter_subset _ _)]
    rw [hf]
  have htot_v : ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi), E_fn θ) ≤ C₀ * J := by
    rw [hsum_part E_fn hE_c, Finset.mul_sum]
    calc ∑ g ∈ Finset.range n, ρ * ∫ θ in ((g : ℝ) * h)..(((g : ℝ) + 1) * h), E_fn θ
        ≤ ∑ g ∈ Finset.range n, (5 * (ρ * ∫ θ in ((g : ℝ) * h)..(((g : ℝ) + 1) * h), (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2)) +
            (if g ∈ S then 72 + Real.pi ^ 2 * Cβ else 0) + (if g + 1 ∈ S then 18 else 0) +
            (if (1 ≤ g ∧ g - 1 ∈ S) ∨ (g = 0 ∧ n - 1 ∈ S) then 18 else 0)) :=
          Finset.sum_le_sum fun g hg => by
            have h1 := harc_bd g hg
            change ρ * ∫ θ in ((g : ℝ) * h)..(((g : ℝ) + 1) * h), E_fn θ ≤
              5 * (ρ * ∫ θ in ((g : ℝ) * h)..(((g : ℝ) + 1) * h), (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2)) +
              (if g ∈ S then 72 + Real.pi ^ 2 * (max Mβ 1) ^ 2 else 0) + (if g + 1 ∈ S then 18 else 0) +
              (if (1 ≤ g ∧ g - 1 ∈ S) ∨ (g = 0 ∧ n - 1 ∈ S) then 18 else 0) at h1
            rwa [← hCβ_eq] at h1
      _ = 5 * (ρ * ∑ g ∈ Finset.range n, ∫ θ in ((g : ℝ) * h)..(((g : ℝ) + 1) * h), (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2)) +
            (∑ g ∈ Finset.range n, if g ∈ S then 72 + Real.pi ^ 2 * Cβ else 0) +
            (∑ g ∈ Finset.range n, if g + 1 ∈ S then 18 else 0) +
            (∑ g ∈ Finset.range n, if (1 ≤ g ∧ g - 1 ∈ S) ∨ (g = 0 ∧ n - 1 ∈ S) then 18 else 0) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 5 * J + (S.card : ℝ) * (108 + Real.pi ^ 2 * Cβ) := by
          rw [← hsum_part (fun θ => ‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) ((hDv_c.norm.pow 2).add (continuous_const.mul ((continuous_const.sub (hv_cd.continuous.norm.pow 2)).pow 2))), hJ_eq, hsum_mid]
          linarith only [hsum_R, hsum_L]
      _ ≤ C₀ * J := by
          rw [hC₀_eq]
          have hCβ_nn : 0 ≤ Cβ := by rw [hCβ_eq]; positivity
          have hcoef : 108 + Real.pi ^ 2 * Cβ ≤ (5995 + 400 * Real.pi ^ 2 * Cβ) * (49 / 2048) := by
            nlinarith only [sq_nonneg Real.pi, hCβ_nn]
          have h1 := mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg (α := ℝ) S.card)
          have h2 := mul_le_mul_of_nonneg_left hS_lb (show 0 ≤ 5995 + 400 * Real.pi ^ 2 * Cβ by positivity)
          linarith only [h1, h2]
  -- Shift phase back by `-θ₀` to recover original `u, a, D_y`!
  let φ_orig : ℝ → ℝ := fun θ => φ (θ - θ₀)
  refine ⟨φ_orig, m, hφ_cd.comp (contDiff_id.sub contDiff_const),
    fun θ => by dsimp [φ_orig]; rw [show θ + 2 * Real.pi - θ₀ = (θ - θ₀) + 2 * Real.pi by ring, hm_per], ?_⟩
  have hE_per : Function.Periodic E_fn (2 * Real.pi) := fun θ => by
    have hdp : deriv φ (θ + 2 * Real.pi) = deriv φ θ := by
      rw [(hφ_hd _).deriv, (hφ_hd _).deriv, hψ'_per θ]
    have hvp : Complex.exp (-Complex.I * (φ (θ + 2 * Real.pi) : ℂ)) = Complex.exp (-Complex.I * (φ θ : ℂ)) := by
      rw [hm_per θ, show -Complex.I * ((φ θ + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) =
          -Complex.I * (φ θ : ℂ) + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    dsimp [E_fn]; rw [hvp, hv_per θ, hDv_per θ, ha₁_per θ, hdp]
  have hshift_eq : (fun θ => ‖Complex.exp (-Complex.I * (φ_orig θ : ℂ)) * u θ - 1‖ ^ 2 + ‖D_y θ‖ ^ 2 +
      (a θ - ρ⁻¹ * deriv φ_orig θ) ^ 2) = fun θ => E_fn (θ - θ₀) := funext fun θ => by
    have hd : deriv φ_orig θ = deriv φ (θ - θ₀) := by
      have heq : φ_orig = fun t : ℝ => φ (t + (-θ₀)) := funext fun t => by dsimp only [φ_orig]; ring_nf
      rw [heq, deriv_comp_add_const_eq (hφ_cd.differentiable smTop_ne_zero) (-θ₀) θ]; ring_nf
    dsimp only [E_fn, φ_orig]; rw [hv_eq, ha₁_eq]; rw [sub_add_cancel, hDv_eq, sub_add_cancel, hd]
  rw [hshift_eq, intervalIntegral.integral_comp_sub_right]
  rw [show (∫ θ in (0 - θ₀)..(2 * Real.pi - θ₀), E_fn θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), E_fn θ by
    simpa [sub_eq_add_neg, add_comm] using hE_per.intervalIntegral_add_eq (-θ₀) 0]
  exact htot_v


/-- Exact `DV2` smooth phase theorem on a circle `∂B_ρ(x)`:
  for any `ρ ≥ 4`, smooth `2π`-periodic `u : ℝ → ℂ` (`‖u‖^2 ≤ 17`) and `a : ℝ → ℝ`,
  letting `D_y θ := ρ⁻¹ * deriv u θ - I * a θ * u θ` and `J := ρ * ∫_0^{2π} (‖D_y‖^2 + (s/4)(1 - ‖u‖^2)^2)`,
  there exist `φ : ℝ → ℝ` (`C^∞`) and `m : ℤ` with `φ(θ + 2π) = φ(θ) + 2π m` such that
  `ρ * ∫_0^{2π} (‖exp(-I φ) u - 1‖^2 + ‖D_y‖^2 + (a - ρ⁻¹ deriv φ)^2) ≤ C₀ * J`
  for a universal constant `C₀ > 0`! -/

theorem exists_smooth_circle_phase :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (s ρ : ℝ), 1 ≤ s → 4 ≤ ρ →
    ∀ (u : ℝ → ℂ) (a : ℝ → ℝ),
      ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) u →
      ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) a →
      Function.Periodic u (2 * Real.pi) →
      Function.Periodic a (2 * Real.pi) →
      (∀ θ : ℝ, ‖u θ‖ ^ 2 ≤ 17) →
      let D_y : ℝ → ℂ := fun θ => (ρ : ℂ)⁻¹ * deriv u θ - Complex.I * (a θ : ℂ) * u θ
      let J : ℝ := ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (‖D_y θ‖ ^ 2 + (s / 4) * (1 - ‖u θ‖ ^ 2) ^ 2)
      ∃ (φ : ℝ → ℝ) (m : ℤ),
        ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) φ ∧
        (∀ θ : ℝ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi * (m : ℝ)) ∧
        ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (‖Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ - 1‖ ^ 2 +
           ‖D_y θ‖ ^ 2 + (a θ - ρ⁻¹ * deriv φ θ) ^ 2)) ≤ C₀ * J := by
  obtain ⟨β₀, Mβ, hβ₀_cd, hβ₀_int, hβ₀_supp, hMβ⟩ := arc_exists_bump
  let Cβ : ℝ := (max Mβ 1) ^ 2
  let C₀ : ℝ := 6000 + 400 * Real.pi ^ 2 * Cβ
  refine ⟨C₀, by positivity, fun s ρ hs hρ u a hu ha hup hap hu17 => ?_⟩
  intro D_y J
  have hρ_pos : 0 < ρ := by linarith only [hρ]
  have hD_y_c : Continuous D_y :=
    (continuous_const.mul (hu.continuous_deriv one_le_smTop)).sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp ha.continuous)).mul hu.continuous)
  have hJ_nn : 0 ≤ J := mul_nonneg hρ_pos.le (intervalIntegral.integral_nonneg (μ := volume) (by linarith only [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi) fun θ _ =>
    by have : 0 ≤ s := by { linarith only [hs] }; positivity)
  have hα_bd : ∀ θ : ℝ, 1 / 2 ≤ ‖u θ‖ →
      (a θ - ρ⁻¹ * ((starRingEnd ℂ (u θ) * deriv u θ).im / ‖u θ‖ ^ 2)) ^ 2 ≤ 4 * ‖D_y θ‖ ^ 2 :=
    fun θ hlow => arc_alpha_bd hρ_pos hlow
  -- Case 1: `∀ θ, 1/2 ≤ ‖u θ‖` — immediate global smooth lift!
  by_cases hall_good : ∀ θ : ℝ, 1 / 2 ≤ ‖u θ‖
  · obtain ⟨φ, m, hφ_cd, hφ_per, hφ_u, hφ_d⟩ := unit_circle_phase_lift hu hup hall_good
    refine ⟨φ, m, hφ_cd, hφ_per, ?_⟩
    have hpt : ∀ θ : ℝ,
        ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ - 1‖ ^ 2 + ‖D_y θ‖ ^ 2 + (a θ - ρ⁻¹ * deriv φ θ) ^ 2 ≤
        6 * (‖D_y θ‖ ^ 2 + (s / 4) * (1 - ‖u θ‖ ^ 2) ^ 2) := fun θ => by
      rw [hφ_u θ, hφ_d θ]
      have h1 : ‖(‖u θ‖ : ℂ) - 1‖ ^ 2 ≤ (1 - ‖u θ‖ ^ 2) ^ 2 := by
        rw [show (‖u θ‖ : ℂ) - 1 = ((‖u θ‖ - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        nlinarith only [norm_nonneg (u θ)]
      have h2 := hα_bd θ (hall_good θ)
      nlinarith only [h1, h2, hs, sq_nonneg ‖D_y θ‖, sq_nonneg (1 - ‖u θ‖ ^ 2)]
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi)
      (f := fun θ => ‖Complex.exp (-Complex.I * (φ θ : ℂ)) * u θ - 1‖ ^ 2 + ‖D_y θ‖ ^ 2 + (a θ - ρ⁻¹ * deriv φ θ) ^ 2)
      (g := fun θ => 6 * (‖D_y θ‖ ^ 2 + (s / 4) * (1 - ‖u θ‖ ^ 2) ^ 2))
      (((((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ_cd.continuous))).mul hu.continuous).sub continuous_const).norm.pow 2 |>.add
        (hD_y_c.norm.pow 2) |>.add ((ha.continuous.sub (continuous_const.mul (hφ_cd.continuous_deriv one_le_smTop))).pow 2)).intervalIntegrable _ _)
      ((continuous_const.mul ((hD_y_c.norm.pow 2).add (continuous_const.mul ((continuous_const.sub (hu.continuous.norm.pow 2)).pow 2)))).intervalIntegrable _ _)
      fun θ _ => hpt θ
    rw [intervalIntegral.integral_const_mul] at h1
    have hC6 : 6 ≤ C₀ := by dsimp [C₀]; nlinarith only [Real.pi_pos, sq_nonneg (max Mβ 1)]
    have hm := mul_le_mul_of_nonneg_left h1 hρ_pos.le
    dsimp only [J] at *; nlinarith only [hm, hC6, hJ_nn]
  -- Case 2: `∀ θ, ‖u θ‖ ≤ 3/4` — constant-shift `φ' = ρ a + c`!
  by_cases hall_bad : ∀ θ : ℝ, ‖u θ‖ ≤ 3 / 4
  · obtain ⟨φ, m, hφ_cd, hφ_per, hbd⟩ := arc_const_shift_phase (s := s) (K_u := 3 / 4) (K_c := 4) (by linarith only [hs]) hρ (by norm_num) (by norm_num) hu ha hap hall_bad (by norm_num)
    have hJ_lb : (49 / 1024 : ℝ) * (2 * Real.pi * ρ) ≤ J := by
      have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi)
        (f := fun _ => (49 / 1024 : ℝ)) (g := fun θ => ‖D_y θ‖ ^ 2 + (s / 4) * (1 - ‖u θ‖ ^ 2) ^ 2)
        intervalIntegrable_const
        (((hD_y_c.norm.pow 2).add (continuous_const.mul ((continuous_const.sub (hu.continuous.norm.pow 2)).pow 2))).intervalIntegrable _ _)
        fun θ _ => by
          have h := hall_bad θ; have hsq : ‖u θ‖ ^ 2 ≤ 9 / 16 := by nlinarith only [h, norm_nonneg (u θ)]
          have h1m : 49 / 256 ≤ (1 - ‖u θ‖ ^ 2) ^ 2 := by nlinarith only [hsq]
          nlinarith only [hs, h1m, sq_nonneg ‖D_y θ‖]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      dsimp only [J]; nlinarith only [h1, hρ_pos]
    have hC_big : 1 + 4 * (1024 / 49) ≤ C₀ := by dsimp [C₀]; nlinarith only [Real.pi_pos, sq_nonneg (max Mβ 1)]
    refine ⟨φ, m, hφ_cd, hφ_per, ?_⟩
    dsimp only [J] at *; nlinarith only [hbd, hJ_lb, hC_big, hJ_nn]
  -- Case 3: Uniform partition into `n = ⌊2π ρ⌋₊` arcs of length `ℓ = 2π ρ / n ∈ [1, 2]`!
  let n : ℕ := ⌊2 * Real.pi * ρ⌋₊
  have hn_ge : 24 ≤ n := Nat.le_floor (by norm_num; nlinarith only [Real.pi_gt_three, hρ])
  have hn_pos : 0 < n := by omega
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_le : (n : ℝ) ≤ 2 * Real.pi * ρ := Nat.floor_le (by positivity)
  have h2pi_lt : 2 * Real.pi * ρ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  let h : ℝ := 2 * Real.pi / (n : ℝ)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hℓ_lo : 1 ≤ ρ * h := by dsimp [h]; rw [mul_div_assoc', one_le_div hnr_pos]; linarith only [hn_le]
  have hℓ_hi : ρ * h ≤ 2 := by
    dsimp [h]; rw [mul_div_assoc', div_le_iff₀ hnr_pos]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    linarith only [h2pi_lt, this]
  have hbad_arc_lb' : ∀ (v : ℝ → ℂ) (a_fn : ℝ → ℝ) (a₀ : ℝ),
      ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) v → Continuous a_fn →
      (∃ θ ∈ Icc a₀ (a₀ + h), ‖v θ‖ ≤ 1 / 2) →
      (49 / 2048 : ℝ) ≤ ρ * ∫ θ in a₀..(a₀ + h),
        (‖(ρ : ℂ)⁻¹ * deriv v θ - Complex.I * (a_fn θ : ℂ) * v θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) :=
    fun _ _ _ hv ha_c hbad => arc_bad_lb hs hρ hh_pos hℓ_lo hℓ_hi hv ha_c hbad
  let isBad : ℕ → Prop := fun k => ∃ θ ∈ Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h), ‖u θ‖ ≤ 1 / 2
  by_cases hall_arc_bad : ∀ k : Fin n, isBad k.1
  · have hJ_lb : (49 / 4096 : ℝ) * (2 * Real.pi * ρ) ≤ J := by
      have hint_c : Continuous (fun θ => ‖D_y θ‖ ^ 2 + (s / 4) * (1 - ‖u θ‖ ^ 2) ^ 2) :=
        (hD_y_c.norm.pow 2).add (continuous_const.mul ((continuous_const.sub (hu.continuous.norm.pow 2)).pow 2))
      have hsum_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), (‖D_y θ‖ ^ 2 + (s / 4) * (1 - ‖u θ‖ ^ 2) ^ 2)) =
          ∑ k ∈ Finset.range n, ∫ θ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
            (‖D_y θ‖ ^ 2 + (s / 4) * (1 - ‖u θ‖ ^ 2) ^ 2) := by
        have hpart : ∀ m : ℕ, (∫ θ in (0 : ℝ)..((m : ℝ) * h), (‖D_y θ‖ ^ 2 + (s / 4) * (1 - ‖u θ‖ ^ 2) ^ 2)) =
            ∑ k ∈ Finset.range m, ∫ θ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
              (‖D_y θ‖ ^ 2 + (s / 4) * (1 - ‖u θ‖ ^ 2) ^ 2) := fun m => by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ← ih]
            simpa [Nat.cast_succ, add_mul, one_mul] using
              (intervalIntegral.integral_add_adjacent_intervals
                (hint_c.intervalIntegrable 0 ((m : ℝ) * h))
                (hint_c.intervalIntegrable ((m : ℝ) * h) (((m : ℝ) + 1) * h))).symm
        simpa [h, mul_div_cancel₀ _ hnr_pos.ne'] using hpart n
      dsimp only [J]; rw [hsum_eq, Finset.mul_sum]
      calc (49 / 4096 : ℝ) * (2 * Real.pi * ρ)
          ≤ (n : ℝ) * (49 / 2048) := by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
              linarith only [h2pi_lt, this]
        _ = ∑ _k ∈ Finset.range n, (49 / 2048 : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range n, ρ * ∫ θ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
              (‖D_y θ‖ ^ 2 + (s / 4) * (1 - ‖u θ‖ ^ 2) ^ 2) :=
            Finset.sum_le_sum fun k hk => by
              obtain ⟨θ, hθ, hlt⟩ := hall_arc_bad ⟨k, Finset.mem_range.mp hk⟩
              simpa [add_mul, one_mul] using hbad_arc_lb' u a ((k : ℝ) * h) hu ha.continuous ⟨θ, by simpa [add_mul, one_mul] using hθ, hlt⟩
    obtain ⟨φ, m, hφ_cd, hφ_per, hbd⟩ := arc_const_shift_phase (s := s) (K_u := 5) (K_c := 37) (by linarith only [hs]) hρ (by norm_num) (by norm_num) hu ha hap
      (fun θ => by nlinarith only [hu17 θ, norm_nonneg (u θ)]) (by norm_num)
    have hC_big : 1 + 37 * (4096 / 49) ≤ C₀ := by dsimp [C₀]; nlinarith only [Real.pi_pos, sq_nonneg (max Mβ 1)]
    refine ⟨φ, m, hφ_cd, hφ_per, ?_⟩
    dsimp only [J] at *; nlinarith only [hbd, hJ_lb, hC_big, hJ_nn]
  -- Subcase 3b: At least one good arc `k₀ : Fin n` exists!
  push Not at hall_arc_bad
  obtain ⟨k₀, hk₀_good⟩ := hall_arc_bad
  let θ₀ : ℝ := (k₀.1 : ℝ) * h
  let v : ℝ → ℂ := fun θ => u (θ + θ₀)
  let a₁ : ℝ → ℝ := fun θ => a (θ + θ₀)
  have hv_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) v := hu.comp (contDiff_id.add contDiff_const)
  have ha₁_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) a₁ := ha.comp (contDiff_id.add contDiff_const)
  have hv_per : Function.Periodic v (2 * Real.pi) := fun θ => by
    dsimp [v]; rw [show θ + 2 * Real.pi + θ₀ = (θ + θ₀) + 2 * Real.pi by ring, hup]
  have ha₁_per : Function.Periodic a₁ (2 * Real.pi) := fun θ => by
    dsimp [a₁]; rw [show θ + 2 * Real.pi + θ₀ = (θ + θ₀) + 2 * Real.pi by ring, hap]
  have hv17 : ∀ θ : ℝ, ‖v θ‖ ^ 2 ≤ 17 := fun θ => hu17 (θ + θ₀)
  let Dv : ℝ → ℂ := fun θ => (ρ : ℂ)⁻¹ * deriv v θ - Complex.I * (a₁ θ : ℂ) * v θ
  have hDv_eq : ∀ θ : ℝ, Dv θ = D_y (θ + θ₀) := fun θ => by
    dsimp [Dv, D_y, v, a₁]; rw [deriv_comp_add_const_eq (hu.differentiable smTop_ne_zero) θ₀ θ]
  have hDv_c : Continuous Dv := by rw [funext hDv_eq]; exact hD_y_c.comp (continuous_id.add continuous_const)
  have hD_per : Function.Periodic D_y (2 * Real.pi) := fun t => by
    dsimp [D_y]; rw [hup t, hap t, deriv_periodic_of_periodic (hu.differentiable smTop_ne_zero) hup t]
  have hDv_per : Function.Periodic Dv (2 * Real.pi) := fun θ => by
    rw [hDv_eq, hDv_eq, show θ + 2 * Real.pi + θ₀ = (θ + θ₀) + 2 * Real.pi by ring, hD_per]
  have hJ_eq : ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2) = J := by
    have hper_e : Function.Periodic (fun θ => ‖D_y θ‖ ^ 2 + (s / 4) * (1 - ‖u θ‖ ^ 2) ^ 2) (2 * Real.pi) := fun θ => by
      dsimp only; rw [hD_per θ, hup θ]
    congr 1
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := fun t => ‖D_y t‖ ^ 2 + (s / 4) * (1 - ‖u t‖ ^ 2) ^ 2) (a := (0 : ℝ)) (b := 2 * Real.pi) θ₀
    have hrew : (∫ θ in (0 : ℝ)..(2 * Real.pi), (‖Dv θ‖ ^ 2 + (s / 4) * (1 - ‖v θ‖ ^ 2) ^ 2)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (‖D_y (θ + θ₀)‖ ^ 2 + (s / 4) * (1 - ‖u (θ + θ₀)‖ ^ 2) ^ 2) :=
      intervalIntegral.integral_congr fun θ _ => by rw [hDv_eq θ]
    rw [hrew, hcomp, add_comm (2 * Real.pi) θ₀]
    simpa only [zero_add] using hper_e.intervalIntegral_add_eq θ₀ 0
  let bad : ℕ → Prop := fun k => ∃ θ ∈ Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h), ‖v θ‖ ≤ 1 / 2
  have hgood0 : ¬ bad 0 := fun ⟨θ, hθ, hvθ⟩ => by
    apply hk₀_good
    simp only [Nat.cast_zero, zero_mul, zero_add, one_mul] at hθ
    exact ⟨θ + θ₀, ⟨by dsimp [θ₀]; linarith only [hθ.1], by dsimp [θ₀]; linarith only [hθ.2]⟩, hvθ⟩
  have hgoodn : ¬ bad n := fun ⟨θ, hθ, hvθ⟩ => by
    apply hgood0
    have hnh : (n : ℝ) * h = 2 * Real.pi := by dsimp [h]; exact mul_div_cancel₀ _ hnr_pos.ne'
    refine ⟨θ - 2 * Real.pi, ⟨by simp only [Nat.cast_zero, zero_mul]; linarith only [hθ.1, hnh],
      by simp only [Nat.cast_zero, zero_add, one_mul]; linarith only [hθ.2, hnh]⟩, ?_⟩
    have : v (θ - 2 * Real.pi) = v θ := by
      have := hv_per (θ - 2 * Real.pi); simpa using this.symm
    rwa [this]
  let S : Finset ℕ := (Finset.range n).filter bad
  have hS_pos : ∀ k ∈ S, 1 ≤ k ∧ k < n := fun k hk => by
    have hk_lt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hk_b : bad k := (Finset.mem_filter.mp hk).2
    exact ⟨by by_contra h0; push Not at h0; interval_cases k; exact hgood0 hk_b, hk_lt⟩
  have hgood_lb : ∀ k : ℕ, k < n → k ∉ S → ∀ θ ∈ Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h), 1 / 2 < ‖v θ‖ :=
    fun k hk hns θ hθ => by
      by_contra hle; push Not at hle
      exact hns (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ⟨θ, hθ, hle⟩⟩)
  -- `2π`-periodic `C^∞` arc bump `arcChi k` from `arc_exists_chi`!
  obtain ⟨arcChi, harc_cd, harc_per, harc_bounds, harc_one, harc_zero_Icc⟩ := arc_exists_chi hn_ge
  let χ_prod : ℝ → ℝ := fun θ => 1 - ∏ k ∈ S, (1 - arcChi k θ)
  have hχ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) χ_prod := by
    refine contDiff_const.sub ?_
    induction S using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert k T hk ih =>
      have heq : (fun θ => ∏ j ∈ insert k T, (1 - arcChi j θ)) = fun θ => (1 - arcChi k θ) * ∏ j ∈ T, (1 - arcChi j θ) :=
        funext fun θ => Finset.prod_insert hk
      rw [heq]; exact (contDiff_const.sub (harc_cd k)).mul ih
  have hχ_per : Function.Periodic χ_prod (2 * Real.pi) := fun θ => by
    dsimp [χ_prod]; congr 1; exact Finset.prod_congr rfl fun k _ => by rw [harc_per k θ]
  have hχ_bounds : ∀ θ, 0 ≤ χ_prod θ ∧ χ_prod θ ≤ 1 := fun θ => by
    have hp_bd : ∀ T : Finset ℕ, 0 ≤ ∏ k ∈ T, (1 - arcChi k θ) ∧ ∏ k ∈ T, (1 - arcChi k θ) ≤ 1 := by
      intro T; induction T using Finset.induction_on with
      | empty => simp
      | @insert k U hk ih =>
        rw [Finset.prod_insert hk]
        have hb := harc_bounds k θ
        exact ⟨mul_nonneg (by linarith only [hb.2]) ih.1, by nlinarith only [hb.1, hb.2, ih.1, ih.2]⟩
    have hp := hp_bd S
    dsimp only [χ_prod]; exact ⟨by linarith only [hp.2], by linarith only [hp.1]⟩
  have hχ_one_open : ∀ θ : ℝ, ‖v θ‖ < 1 / 2 → ∀ᶠ t : ℝ in nhds θ, χ_prod t = 1 := fun θ hlt => by
    let m_per : ℤ := ⌊θ / (2 * Real.pi)⌋
    let θ' : ℝ := θ - 2 * Real.pi * (m_per : ℝ)
    have hθ'_0 : 0 ≤ θ' := by
      have := Int.floor_le (θ / (2 * Real.pi))
      have : (m_per : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ (by positivity)).mp this
      linarith
    have hθ'_hi : θ' < 2 * Real.pi := by
      have := Int.lt_floor_add_one (θ / (2 * Real.pi))
      have : θ < ((m_per : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ (by positivity)).mp this
      linarith
    let k : ℕ := ⌊θ' / h⌋₊
    have hnh : (n : ℝ) * h = 2 * Real.pi := by dsimp [h]; exact mul_div_cancel₀ _ hnr_pos.ne'
    have hk_lt : k < n := by
      have h1 : θ' / h < (n : ℝ) := (div_lt_iff₀ hh_pos).mpr (by linarith)
      exact_mod_cast (Nat.floor_le (div_nonneg hθ'_0 hh_pos.le)).trans_lt h1
    have hk_mem : θ' ∈ Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h) :=
      ⟨(le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg hθ'_0 hh_pos.le)),
       ((div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one _)).le⟩
    have hv_eq : v θ' = v θ := by
      have hp : Function.Periodic v (2 * Real.pi) := hv_per
      have h := hp.int_mul m_per θ'
      rw [show θ' + (m_per : ℝ) * (2 * Real.pi) = θ by dsimp only [θ']; ring] at h
      exact h.symm
    have hk_S : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, ⟨θ', hk_mem, by rw [hv_eq]; linarith⟩⟩
    have hop : IsOpen {t : ℝ | (k : ℝ) * h - h / 16 < t - 2 * Real.pi * (m_per : ℝ) ∧
        t - 2 * Real.pi * (m_per : ℝ) < ((k : ℝ) + 1) * h + h / 16} :=
      (isOpen_lt continuous_const (continuous_id.sub continuous_const)).inter
        (isOpen_lt (continuous_id.sub continuous_const) continuous_const)
    filter_upwards [hop.mem_nhds ⟨by linarith [hk_mem.1], by linarith [hk_mem.2]⟩] with t ⟨ht1, ht2⟩
    have h1 : arcChi k (t - 2 * Real.pi * (m_per : ℝ)) = 1 := harc_one k _ ht1.le ht2.le
    have h2 : arcChi k t = 1 := by
      have h := (harc_per k).int_mul m_per (t - 2 * Real.pi * (m_per : ℝ))
      rw [show t - 2 * Real.pi * (m_per : ℝ) + (m_per : ℝ) * (2 * Real.pi) = t by ring] at h
      exact h.trans h1
    dsimp only [χ_prod]; rw [Finset.prod_eq_zero hk_S (by rw [h2, sub_self]), sub_zero]
  have hχ_zero_good : ∀ (k : ℕ) (θ : ℝ), k < n → k ∉ S →
      (k : ℝ) * h + h / 4 ≤ θ → θ ≤ ((k : ℝ) + 1) * h - h / 4 → χ_prod θ = 0 := fun k θ hkn hns h1 h2 => by
    have hnh : (n : ℝ) * h = 2 * Real.pi := by dsimp only [h]; exact mul_div_cancel₀ _ hnr_pos.ne'
    have hkh_nn : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
    have hk1_le : ((k : ℝ) + 1) * h ≤ (n : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show k + 1 ≤ n by omega)) hh_pos.le
    have h0 : 0 ≤ θ := by linarith only [hkh_nn, h1, hh_pos]
    have h2pi : θ ≤ 2 * Real.pi := by linarith only [hk1_le, hnh, h2, hh_pos]
    have hwrap : h / 4 ≤ θ ∧ θ ≤ 2 * Real.pi - h / 4 :=
      ⟨by linarith only [hkh_nn, h1], by linarith only [hk1_le, hnh, h2]⟩
    have hprod1 : ∏ j ∈ S, (1 - arcChi j θ) = 1 := Finset.prod_eq_one fun j hj => by
      obtain ⟨hj1, hjn⟩ := hS_pos j hj
      have hne : j ≠ k := fun heq => hns (heq ▸ hj)
      have hout : θ ≤ (j : ℝ) * h - h / 4 ∨ ((j : ℝ) + 1) * h + h / 4 ≤ θ := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · right
          have hjk : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show j + 1 ≤ k by omega)
          nlinarith only [hjk, hh_pos, h1]
        · left
          have hkj : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show k + 1 ≤ j by omega)
          nlinarith only [hkj, hh_pos, h2]
      rw [harc_zero_Icc j θ h0 h2pi (Or.inr hwrap) hout hj1 hjn, sub_zero]
    dsimp only [χ_prod]; rw [hprod1, sub_self]
  -- Smooth `2π`-periodic base derivative `f₀`!
  let g_raw : ℝ → ℝ := fun θ => if ‖v θ‖ ≤ 1 / 4 then 0 else (starRingEnd ℂ (v θ) * deriv v θ).im / ‖v θ‖ ^ 2
  let f₀ : ℝ → ℝ := fun θ => (1 - χ_prod θ) * g_raw θ + χ_prod θ * (ρ * a₁ θ)
  have hf₀_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) f₀ := by
    rw [contDiff_iff_contDiffAt]; intro θ
    by_cases hlow : ‖v θ‖ < 1 / 2
    · have hev : f₀ =ᶠ[nhds θ] fun t => ρ * a₁ t :=
        (hχ_one_open θ hlow).mono fun t ht => by dsimp [f₀]; rw [ht]; ring
      exact ((contDiff_const.mul ha₁_cd).contDiffAt).congr_of_eventuallyEq hev
    · push Not at hlow
      have hgt : 1 / 4 < ‖v θ‖ := by linarith
      have hop : IsOpen {t : ℝ | 1 / 4 < ‖v t‖} := isOpen_lt continuous_const hv_cd.continuous.norm
      have hev : f₀ =ᶠ[nhds θ] fun t =>
          (1 - χ_prod t) * ((starRingEnd ℂ (v t) * deriv v t).im / ((v t).re ^ 2 + (v t).im ^ 2)) +
          χ_prod t * (ρ * a₁ t) :=
        Filter.Eventually.mono (hop.mem_nhds hgt) fun t ht => by
          dsimp only [f₀, g_raw]; rw [ite_eq_right (not_le_of_gt ht), Complex.sq_norm, Complex.normSq_apply]; ring_nf
      have hns_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun t => (v t).re ^ 2 + (v t).im ^ 2) :=
        (((Complex.reCLM.contDiff.of_le le_top).comp hv_cd).pow 2).add (((Complex.imCLM.contDiff.of_le le_top).comp hv_cd).pow 2)
      have hns_ne : (v θ).re ^ 2 + (v θ).im ^ 2 ≠ 0 := by
        have hns_eq : (v θ).re ^ 2 + (v θ).im ^ 2 = ‖v θ‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [hns_eq]; positivity
      have hg_at : ContDiffAt ℝ (WithTop.some (⊤ : WithTop ℕ))
          (fun t => (starRingEnd ℂ (v t) * deriv v t).im / ((v t).re ^ 2 + (v t).im ^ 2)) θ :=
        (((Complex.imCLM.contDiff.of_le le_top).comp
          (((Complex.conjCLE.toContinuousLinearMap.contDiff.of_le le_top).comp hv_cd).mul (contDiff_smTop_deriv hv_cd))).contDiffAt).div
          hns_cd.contDiffAt hns_ne
      exact ((((contDiff_const.sub hχ_cd).contDiffAt).mul hg_at).add
        ((hχ_cd.mul (contDiff_const.mul ha₁_cd)).contDiffAt)).congr_of_eventuallyEq hev
  have hf₀_per : Function.Periodic f₀ (2 * Real.pi) := fun θ => by
    have hdv : deriv v (θ + 2 * Real.pi) = deriv v θ :=
      deriv_periodic_of_periodic (hv_cd.differentiable smTop_ne_zero) hv_per θ
    dsimp only [f₀, g_raw]; rw [hχ_per θ, hv_per θ, ha₁_per θ, hdv]
  -- Pointwise gauge-error bound: `(a₁ θ - ρ⁻¹ * f₀ θ)^2 ≤ 4 * ‖Dv θ‖^2` EVERYWHERE on `ℝ`!
  have hf₀_aerr : ∀ θ : ℝ, (a₁ θ - ρ⁻¹ * f₀ θ) ^ 2 ≤ 4 * ‖Dv θ‖ ^ 2 := fun θ => by
    by_cases hlow : ‖v θ‖ < 1 / 2
    · have h1 := (hχ_one_open θ hlow).self_of_nhds
      dsimp only [f₀]
      rw [h1, show a₁ θ - ρ⁻¹ * ((1 - 1) * g_raw θ + 1 * (ρ * a₁ θ)) = 0 by field_simp [hρ_pos.ne']; ring,
        zero_pow (by norm_num : 2 ≠ 0)]
      positivity
    · push Not at hlow
      have hα_v : (a₁ θ - ρ⁻¹ * g_raw θ) ^ 2 ≤ 4 * ‖Dv θ‖ ^ 2 := by
        dsimp only [g_raw]; rw [ite_eq_right (by linarith only [hlow])]
        exact arc_alpha_bd hρ_pos hlow
      have hfactor : a₁ θ - ρ⁻¹ * f₀ θ = (1 - χ_prod θ) * (a₁ θ - ρ⁻¹ * g_raw θ) := by
        dsimp only [f₀]; field_simp [hρ_pos.ne']; ring
      rw [hfactor, mul_pow]
      have hb := hχ_bounds θ
      have h1 : (1 - χ_prod θ) ^ 2 ≤ 1 := by nlinarith only [hb.1, hb.2]
      nlinarith only [h1, hα_v, sq_nonneg (a₁ θ - ρ⁻¹ * g_raw θ)]
  -- Chain-end bump functions `β_per k` (`1 ≤ k ≤ n - 1`, `k ∈ S`, `k + 1 ∉ S`)!
  let chainEnds : Finset ℕ := S.filter fun k => k + 1 ∉ S
  -- For each `k ∈ chainEnds`, `chainStart k` is the largest `j ≤ k` with `j ∉ S` (so `j + 1` starts the chain)!
  let chainStart (k : ℕ) : ℕ :=
    ((Finset.range (k + 1)).filter (· ∉ S)).max' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun h0 => by linarith [(hS_pos 0 h0).1]⟩⟩
  have hcs_prop : ∀ k ∈ chainEnds,
      chainStart k < k ∧ chainStart k ∉ S ∧ ∀ i, chainStart k < i → i ≤ k → i ∈ S := fun k hk => by
    have hkS : k ∈ S := (Finset.mem_filter.mp hk).1
    have hmem := Finset.max'_mem ((Finset.range (k + 1)).filter (· ∉ S))
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun h0 => by linarith [(hS_pos 0 h0).1]⟩⟩
    have hle : chainStart k ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
    have hns : chainStart k ∉ S := (Finset.mem_filter.mp hmem).2
    have hlt : chainStart k < k := lt_of_le_of_ne hle fun heq => by rw [heq] at hns; exact hns hkS
    refine ⟨hlt, hns, fun i hi1 hi2 => ?_⟩
    by_contra hins
    have hle' := Finset.le_max' ((Finset.range (k + 1)).filter (· ∉ S)) i
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hins⟩)
    change i ≤ chainStart k at hle'
    omega
  -- Winding-matching correction `c k ∈ [-π, π]` for each `k ∈ chainEnds`!
  let α_end (k : ℕ) : ℝ := ((chainStart k : ℝ) + 1) * h - h / 4
  let β_end (k : ℕ) : ℝ := ((k : ℝ) + 1) * h + h / 4
  let Δ_raw (k : ℕ) : ℝ := Complex.arg (v (β_end k)) - Complex.arg (v (α_end k)) - ∫ t in α_end k..β_end k, f₀ t
  let corr (k : ℕ) : ℝ := Δ_raw k - 2 * Real.pi * (round (Δ_raw k / (2 * Real.pi)) : ℝ)
  have hcorr_bd : ∀ k, |corr k| ≤ Real.pi := fun k => by
    dsimp [corr]
    have hr := abs_sub_round (Δ_raw k / (2 * Real.pi))
    have heq : Δ_raw k - 2 * Real.pi * (round (Δ_raw k / (2 * Real.pi)) : ℝ) =
        (2 * Real.pi) * (Δ_raw k / (2 * Real.pi) - (round (Δ_raw k / (2 * Real.pi)) : ℝ)) := by
      field_simp [Real.pi_pos.ne']
    rw [heq, abs_mul, abs_of_pos (by positivity)]; nlinarith
  let β_per (k : ℕ) (θ : ℝ) : ℝ := arcBeta β₀ n k θ
  have hβ_supp_Icc : ∀ k θ, 1 ≤ k → k < n → 0 ≤ θ → θ < 2 * Real.pi →
      (θ ≤ (k : ℝ) * h ∨ ((k : ℝ) + 1) * h ≤ θ) → β_per k θ = 0 := fun k θ _ _ h0 h2pi hout =>
    arcBeta_supp_Icc hβ₀_supp hn_pos θ h0 h2pi hout
  have hβ_cd : ∀ k, 1 ≤ k → k < n → ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (β_per k) := fun k hk1 hkn =>
    arcBeta_contDiff hβ₀_cd hβ₀_supp hn_pos hk1 hkn
  have hβ_per : ∀ k, Function.Periodic (β_per k) (2 * Real.pi) := fun k =>
    arcBeta_periodic β₀ n k
  have hβ_int : ∀ k, 1 ≤ k → k < n → ∫ t in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), β_per k t = 1 := fun k _ hkn =>
    arcBeta_integral hβ₀_int hn_pos hkn
  -- Full derivative `ψ' = f₀ + ∑_{k ∈ chainEnds} corr k * β_per k` and phase `φ(θ) = arg(v 0) + ∫_0^θ ψ'`!
  let ψ' : ℝ → ℝ := fun θ => f₀ θ + ∑ k ∈ chainEnds, corr k * β_per k θ
  have hψ'_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) ψ' := by
    refine hf₀_cd.add ?_
    have hsum_cd : ∀ T : Finset ℕ, T ⊆ chainEnds →
        ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun θ => ∑ j ∈ T, corr j * β_per j θ) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simpa using contDiff_const
      | @insert k U hk ih =>
        have heq : (fun θ => ∑ j ∈ insert k U, corr j * β_per j θ) = fun θ => corr k * β_per k θ + ∑ j ∈ U, corr j * β_per j θ :=
          funext fun θ => Finset.sum_insert hk
        rw [heq]
        obtain ⟨hk1, hkn⟩ := hS_pos k (Finset.mem_filter.mp (hT (Finset.mem_insert_self k U))).1
        exact (contDiff_const.mul (hβ_cd k hk1 hkn)).add (ih ((Finset.subset_insert k U).trans hT))
    exact hsum_cd chainEnds Subset.rfl
  have hψ'_per : Function.Periodic ψ' (2 * Real.pi) := fun θ => by
    dsimp [ψ']; rw [hf₀_per θ]; congr 1; exact Finset.sum_congr rfl fun k _ => by rw [hβ_per k θ]
  let φ : ℝ → ℝ := fun θ => Complex.arg (v (h / 4)) + ∫ t in (h / 4)..θ, ψ' t
  have hφ_hd : ∀ θ : ℝ, HasDerivAt φ (ψ' θ) θ := fun θ =>
    (intervalIntegral.integral_hasDerivAt_right
      (hψ'_cd.continuous.intervalIntegrable (h / 4) θ)
      (hψ'_cd.continuous.stronglyMeasurableAtFilter volume (nhds θ))
      hψ'_cd.continuous.continuousAt).const_add _
  have hφ_cd : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) φ :=
    contDiff_smTop_of_hasDerivAt hφ_hd hψ'_cd
  -- Helper: on any interval `[a, b]` where `χ_prod = 0` and all `β_per k = 0`, `exp(-I φ) v / ‖v‖` is constant!
  have hgood_const : ∀ (a₀ b₀ : ℝ), a₀ ≤ b₀ →
      (∀ t ∈ Icc a₀ b₀, 1 / 2 < ‖v t‖ ∧ ψ' t = (starRingEnd ℂ (v t) * deriv v t).im / ‖v t‖ ^ 2) →
      Complex.exp (-Complex.I * (φ b₀ : ℂ)) * (v b₀ / (‖v b₀‖ : ℂ)) =
      Complex.exp (-Complex.I * (φ a₀ : ℂ)) * (v a₀ / (‖v a₀‖ : ℂ)) :=
    fun _ _ hab hgood => arc_good_const hv_cd hφ_hd hab hgood
  -- Phase alignment on every good-arc core `[g h + h/4, (g+1) h - h/4]` (`g ∉ S`, `g ≤ n`)!
  have hunit_at := arc_align_pt hn_ge hv_cd hv_per S hS_pos hgood_lb arcChi harc_per harc_zero_Icc
    χ_prod (fun _ => rfl) hχ_zero_good g_raw f₀ (fun _ => rfl) (fun _ => rfl) hf₀_cd
    chainEnds rfl chainStart hcs_prop α_end β_end Δ_raw corr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    β_per hβ_supp_Icc hβ_cd hβ_per hβ_int ψ' φ (fun _ => rfl) hψ'_cd (fun _ => rfl) hφ_hd
  have halign_pt := arc_align_core hn_ge hv_cd hv_per S hS_pos hgood_lb
    χ_prod hχ_per hχ_zero_good g_raw f₀ (fun _ => rfl) (fun _ => rfl)
    chainEnds rfl corr β_per hβ_supp_Icc hβ_per ψ' φ (fun _ => rfl) hφ_hd hunit_at
  exact arc_subcase3b_finish hs hρ hn_ge rfl rfl hJ_nn (fun _ => rfl) (fun _ => rfl)
    hv_cd ha₁_cd hv_per ha₁_per hv17 (fun _ => rfl) hDv_eq hDv_c hDv_per hJ_eq hℓ_lo hℓ_hi hbad_arc_lb'
    bad (fun _ => rfl) S rfl hS_pos hgood_lb arcChi harc_one harc_zero_Icc χ_prod (fun _ => rfl)
    g_raw f₀ (fun _ => rfl) (fun _ => rfl) hf₀_aerr chainEnds rfl corr hcorr_bd
    β₀ hMβ β_per (fun _ _ => rfl) hβ_supp_Icc hβ_cd hβ_per ψ' φ (fun _ => rfl)
    hψ'_cd hψ'_per (fun _ => rfl) hφ_hd hφ_cd halign_pt

end GeoSlowDecay
