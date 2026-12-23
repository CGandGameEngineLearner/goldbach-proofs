import Mathlib
import Conjectures.TriangleLogSaving.Fb10.GrhPrimes

namespace Fb10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt
open Finset Filter

private lemma log_endpoint_approx {Y γ α β ε : ℝ} {N : ℕ}
    (hY1 : 1 < Y) (hlogY_ge1 : 1 ≤ Real.log Y)
    (hα : 1 / 3 ≤ α) (hγα : α ≤ γ) (hγβ : γ ≤ β) (hβ : β ≤ 1 / 2)
    (hε : 0 < ε) (h16a : 16 ≤ Y ^ α)
    (hgap_bd : 16 / Y ^ α ≤ (ε / 10) * min α (1 - β))
    (hhalf_bd : 16 / Y ^ α ≤ min α (1 - β) / 2)
    (hN : N = ⌊Y ^ γ⌋₊) :
    |Real.log (Real.log (N : ℝ) / Real.log (Y / (N : ℝ))) -
      Real.log (γ / (1 - γ))| ≤ ε / 8 := by
  have hY_pos : 0 < Y := zero_lt_one.trans hY1
  have hlogY_pos : 0 < Real.log Y := Real.log_pos hY1
  have hγ_pos : 0 < γ := by linarith
  have h1γ_pos : 0 < 1 - γ := by linarith
  have hm_pos : 0 < min α (1 - β) := lt_min (by linarith) (by linarith)
  have hYg_ge : Y ^ α ≤ Y ^ γ := Real.rpow_le_rpow_of_exponent_le hY1.le hγα
  have hN_le : (N : ℝ) ≤ Y ^ γ := hN ▸ Nat.floor_le (by positivity)
  have hN_gt : Y ^ γ - 1 < (N : ℝ) := by rw [hN]; linarith [Nat.lt_floor_add_one (Y ^ γ)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_ge_half : Y ^ γ / 2 ≤ (N : ℝ) := by linarith
  have hlogN_le : Real.log (N : ℝ) ≤ γ * Real.log Y := by
    have := Real.log_le_log hN_pos hN_le
    rwa [Real.log_rpow hY_pos] at this
  have hlogN_ge : γ * Real.log Y - 2 / Y ^ α ≤ Real.log (N : ℝ) := by
    have hratio : Y ^ γ / (N : ℝ) ≤ 1 + 2 / Y ^ α := by
      rw [div_le_iff₀ hN_pos]
      have h1 : Y ^ γ ≤ (N : ℝ) + 1 := by linarith
      have h2 : 1 ≤ (N : ℝ) * (2 / Y ^ α) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        linarith
      linarith
    have hl1 := Real.log_le_log (div_pos (by positivity) hN_pos) hratio
    rw [Real.log_div (by positivity) hN_pos.ne', Real.log_rpow hY_pos] at hl1
    have hl2 := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 / Y ^ α by positivity)
    linarith
  set u : ℝ := Real.log (N : ℝ) / Real.log Y
  have hu_le : u ≤ γ := (div_le_iff₀ hlogY_pos).mpr hlogN_le
  have hu_ge : γ - 2 / Y ^ α ≤ u := by
    rw [le_div_iff₀ hlogY_pos]
    have h1 : 2 / Y ^ α ≤ (2 / Y ^ α) * Real.log Y := le_mul_of_one_le_right (by positivity) hlogY_ge1
    linarith
  have hmin_le_g : min α (1 - β) ≤ γ := (min_le_left _ _).trans hγα
  have hmin_le_1g : min α (1 - β) ≤ 1 - γ := (min_le_right _ _).trans (by linarith)
  have h2Ya_le : 2 / Y ^ α ≤ min α (1 - β) / 2 := by
    have h216 : 2 / Y ^ α ≤ 16 / Y ^ α := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hu_pos : 0 < u := by linarith
  have h1u_pos : 0 < 1 - u := by linarith
  have hratio_eq : Real.log (N : ℝ) / Real.log (Y / (N : ℝ)) = u / (1 - u) := by
    rw [Real.log_div hY_pos.ne' hN_pos.ne']
    have hden_ne : Real.log Y - Real.log (N : ℝ) ≠ 0 := by
      have : Real.log (N : ℝ) < Real.log Y := (div_lt_one hlogY_pos).mp (by linarith)
      linarith
    dsimp [u]
    field_simp [hlogY_pos.ne', h1u_pos.ne', hden_ne]
  rw [hratio_eq, ← Real.log_div (div_pos hu_pos h1u_pos).ne' (div_pos hγ_pos h1γ_pos).ne']
  have hdiv_le : (u / (1 - u)) / (γ / (1 - γ)) ≤ 1 := by
    rw [div_le_one (div_pos hγ_pos h1γ_pos), div_le_div_iff₀ h1u_pos h1γ_pos]
    nlinarith
  have hinv_le : (γ / (1 - γ)) / (u / (1 - u)) ≤ 1 + ε / 8 := by
    have h1 : (γ / (1 - γ)) / (u / (1 - u)) - 1 = (γ - u) / (u * (1 - γ)) := by
      field_simp [h1γ_pos.ne', hu_pos.ne', h1u_pos.ne']; ring
    have hu_ge16 : (1 / 6 : ℝ) ≤ u := by
      have : 2 / Y ^ α ≤ 1 / 6 := by
        have : (16 : ℝ) ≤ Y ^ α := h16a
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hden_ge : (1 / 6 : ℝ) * min α (1 - β) ≤ u * (1 - γ) :=
      mul_le_mul hu_ge16 hmin_le_1g hm_pos.le hu_pos.le
    have hdiff_le : γ - u ≤ 2 / Y ^ α := by linarith
    have hfrac : (γ - u) / (u * (1 - γ)) ≤ (2 / Y ^ α) / ((1 / 6 : ℝ) * min α (1 - β)) :=
      div_le_div₀ (by positivity) hdiff_le (by positivity) hden_ge
    have h12 : (2 / Y ^ α) / ((1 / 6 : ℝ) * min α (1 - β)) ≤ ε / 8 := by
      have hscale : 2 / Y ^ α = (1 / 8 : ℝ) * (16 / Y ^ α) := by ring
      rw [div_le_iff₀ (by positivity), hscale]
      nlinarith [hgap_bd, hm_pos]
    linarith
  have hlog_neg : Real.log ((u / (1 - u)) / (γ / (1 - γ))) ≤ 0 :=
    Real.log_nonpos (div_nonneg (div_nonneg hu_pos.le h1u_pos.le) (div_nonneg hγ_pos.le h1γ_pos.le)) hdiv_le
  rw [abs_of_nonpos hlog_neg, ← Real.log_inv, inv_div]
  exact (Real.log_le_log (by positivity) hinv_le).trans
    (by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + ε / 8 by positivity)])

set_option maxHeartbeats 800000 in
/-- Asymptotic evaluation of `∑_{p ∈ (Y^α, Y^β] prime} 1 / (p * log(Y / p))` under GRH. -/
theorem prime_sum_inv_log_asymp {α β : ℝ} (hα : 1 / 3 ≤ α) (hαβ : α < β) (hβ : β ≤ 1 / 2) :
    ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℕ, 1025 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
      |(∑ p ∈ (Finset.Ioc ⌊(Y : ℝ) ^ α⌋₊ ⌊(Y : ℝ) ^ β⌋₊).filter Nat.Prime,
          (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ)))) -
        Real.log ((β * (1 - α)) / (α * (1 - β))) / Real.log (Y : ℝ)| ≤
        ε / Real.log (Y : ℝ) := by
  intro ε hε
  obtain ⟨C, hC, hAP⟩ := grh_ap_error
  have h1 : ∀ᶠ y : ℝ in atTop, (Real.log (2 * y)) ^ 2 ≤ y ^ (1 / 24 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 48 by norm_num)).bound
      (show (0 : ℝ) < 1 / 2 by norm_num)
    have hmul := (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).eventually h
    filter_upwards [hmul, eventually_ge_atTop (2 : ℝ)] with y hy hy2
    simp only [id_eq, Real.norm_eq_abs] at hy
    have hlog_nn : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg hlog_nn, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hy
    have h2r : (2 : ℝ) ^ (1 / 48 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 48 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hle : Real.log (2 * y) ≤ y ^ (1 / 48 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by linarith)] at hy
      nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ y) (1 / 48 : ℝ)]
    have hsq := pow_le_pow_left₀ hlog_nn hle 2
    rwa [← Real.rpow_natCast (y ^ (1 / 48 : ℝ)) 2, ← Real.rpow_mul (by linarith),
      show (1 / 48 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 24 by norm_num] at hsq
  have h2 : ∀ᶠ y : ℝ in atTop, (1000 * (C + 10) / ε) * Real.log y ≤ y ^ (1 / 24 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 24 by norm_num)).bound
      (show (0 : ℝ) < ε / (1000 * (C + 10)) by positivity)
    filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with y hy hy2
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hy
    have hK : 0 < 1000 * (C + 10) / ε := by positivity
    calc (1000 * (C + 10) / ε) * Real.log y
        ≤ (1000 * (C + 10) / ε) * (ε / (1000 * (C + 10)) * y ^ (1 / 24 : ℝ)) :=
          mul_le_mul_of_nonneg_left hy hK.le
      _ = y ^ (1 / 24 : ℝ) := by field_simp [hε.ne', (show (1000 * (C + 10) : ℝ) ≠ 0 by positivity)]
  have hm_pos : 0 < min α (1 - β) := lt_min (by linarith) (by linarith)
  have h3 : ∀ᶠ y : ℝ in atTop, 16 / (y ^ α) ≤ (ε / 10) * min α (1 - β) := by
    filter_upwards [(tendsto_rpow_atTop (show 0 < α by linarith)).eventually_ge_atTop
      (16 / ((ε / 10) * min α (1 - β)))] with y hy
    have hy_pos : 0 < y ^ α := lt_of_lt_of_le (by positivity) hy
    rw [div_le_iff₀ hy_pos]
    have := (div_le_iff₀ (show 0 < (ε / 10) * min α (1 - β) by positivity)).mp hy
    linarith
  have h4 : ∀ᶠ y : ℝ in atTop, 2 * y ^ α ≤ y ^ β := by
    filter_upwards [(tendsto_rpow_atTop (show 0 < β - α by linarith)).eventually_ge_atTop 2,
      eventually_ge_atTop (1 : ℝ)] with y hy hy1
    calc 2 * y ^ α ≤ y ^ (β - α) * y ^ α := by gcongr
      _ = y ^ ((β - α) + α) := (Real.rpow_add (by linarith) _ _).symm
      _ = y ^ β := by ring_nf
  have h5 : ∀ᶠ y : ℝ in atTop, 16 ≤ y ^ α :=
    (tendsto_rpow_atTop (show 0 < α by linarith)).eventually_ge_atTop 16
  have h6 : ∀ᶠ y : ℝ in atTop, 16 / (y ^ α) ≤ min α (1 - β) / 2 := by
    filter_upwards [(tendsto_rpow_atTop (show 0 < α by linarith)).eventually_ge_atTop
      (16 / (min α (1 - β) / 2))] with y hy
    have hy_pos : 0 < y ^ α := lt_of_lt_of_le (by positivity) hy
    rw [div_le_iff₀ hy_pos]
    have := (div_le_iff₀ (show 0 < min α (1 - β) / 2 by positivity)).mp hy
    linarith
  obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.mp (h1.and (h2.and (h3.and (h4.and (h5.and h6)))))
  refine ⟨max 1025 ⌈Y₁⌉₊, le_max_left _ _, ?_⟩
  intro Y hY
  have hY1025 : 1025 ≤ Y := (le_max_left _ _).trans hY
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hY1 : 1 < (Y : ℝ) := by exact_mod_cast (show 1 < Y by omega)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos hY1
  have hlogY_ge1 : 1 ≤ Real.log (Y : ℝ) := by
    rw [Real.le_log_iff_exp_le hY_pos]
    have : (1025 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1025
    linarith [Real.exp_one_lt_d9]
  obtain ⟨hlog2_bd, hK_bd, hgap_bd, h2ab, h16a, hhalf_bd⟩ :=
    hY₁ (Y : ℝ) ((Nat.le_ceil Y₁).trans (by exact_mod_cast (le_max_right _ _).trans hY))
  have hK_mul : (1000 * (C + 10)) * Real.log (Y : ℝ) ≤ ε * (Y : ℝ) ^ (1 / 24 : ℝ) := by
    have htmp : (1000 * (C + 10) * Real.log (Y : ℝ)) / ε ≤ (Y : ℝ) ^ (1 / 24 : ℝ) := by
      simpa [mul_div_right_comm] using hK_bd
    linarith [(div_le_iff₀ hε).mp htmp]
  set L : ℕ := ⌊(Y : ℝ) ^ α⌋₊
  set R : ℕ := ⌊(Y : ℝ) ^ β⌋₊
  have hL_ge16 : 16 ≤ L := Nat.le_floor h16a
  have hL_lt_R : L < R := by
    have h1 : (L : ℝ) ≤ (Y : ℝ) ^ α := Nat.floor_le (by positivity)
    have h2 : (Y : ℝ) ^ β - 1 < (R : ℝ) := by linarith [Nat.lt_floor_add_one ((Y : ℝ) ^ β)]
    exact_mod_cast (show (L : ℝ) < (R : ℝ) by linarith)
  have hR_le_sqrt : (R : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    calc (R : ℝ) ≤ (Y : ℝ) ^ β := Nat.floor_le (by positivity)
      _ ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1.le hβ
      _ = Real.sqrt (Y : ℝ) := (Real.sqrt_eq_rpow _).symm
  have hR_lt_Y : (R : ℝ) < (Y : ℝ) := by
    calc (R : ℝ) ≤ Real.sqrt (Y : ℝ) := hR_le_sqrt
      _ < (Y : ℝ) := by
        rw [Real.sqrt_lt' hY_pos]
        have : (1025 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1025
        nlinarith
  let φ : ℝ → ℝ := fun t => 1 / (t * Real.log t * Real.log ((Y : ℝ) / t))
  have hφ_pos : ∀ t ∈ Set.Icc (L : ℝ) (R : ℝ), 0 < φ t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le (by exact_mod_cast (show 1 < L by omega)) ht.1
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have htY : t < (Y : ℝ) := ht.2.trans_lt hR_lt_Y
    have h1 : 0 < Real.log t := Real.log_pos ht1
    have h2 : 0 < Real.log ((Y : ℝ) / t) := Real.log_pos ((one_lt_div ht0).mpr htY)
    dsimp [φ]; positivity
  have hφ_anti : AntitoneOn φ (Set.Icc (L : ℝ) (R : ℝ)) := by
    intro u hu v hv huv
    have hu1 : 1 < u := lt_of_lt_of_le (by exact_mod_cast (show 1 < L by omega)) hu.1
    have hu0 : 0 < u := zero_lt_one.trans hu1
    have hv0 : 0 < v := hu0.trans_le huv
    have hvY : v < (Y : ℝ) := hv.2.trans_lt hR_lt_Y
    have huY : u < (Y : ℝ) := huv.trans_lt hvY
    have hlu : 0 < Real.log u := Real.log_pos hu1
    have hlv : 0 < Real.log v := Real.log_pos (hu1.trans_le huv)
    have hlYu : 0 < Real.log ((Y : ℝ) / u) := Real.log_pos ((one_lt_div hu0).mpr huY)
    have hlYv : 0 < Real.log ((Y : ℝ) / v) := Real.log_pos ((one_lt_div hv0).mpr hvY)
    have hlv_le_half : Real.log v ≤ Real.log (Y : ℝ) / 2 := by
      have h1 := Real.log_le_log hv0 (hv.2.trans hR_le_sqrt)
      rwa [Real.log_sqrt hY_pos.le] at h1
    have hlu_le_lv : Real.log u ≤ Real.log v := Real.log_le_log hu0 huv
    have hprod_log : Real.log u * Real.log ((Y : ℝ) / u) ≤ Real.log v * Real.log ((Y : ℝ) / v) := by
      rw [Real.log_div hY_pos.ne' hu0.ne', Real.log_div hY_pos.ne' hv0.ne']
      have hge0 : 0 ≤ Real.log (Y : ℝ) - Real.log u - Real.log v := by linarith
      have hge1 : 0 ≤ Real.log v - Real.log u := sub_nonneg.mpr hlu_le_lv
      nlinarith
    dsimp [φ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc u * Real.log u * Real.log ((Y : ℝ) / u)
        = u * (Real.log u * Real.log ((Y : ℝ) / u)) := by ring
      _ ≤ v * (Real.log v * Real.log ((Y : ℝ) / v)) :=
          mul_le_mul huv hprod_log (by positivity) hv0.le
      _ = v * Real.log v * Real.log ((Y : ℝ) / v) := by ring
  have hφL_le : φ (L : ℝ) ≤ 100 / ((Y : ℝ) ^ α * (Real.log (Y : ℝ)) ^ 2) := by
    have hL_ge_half : (Y : ℝ) ^ α / 2 ≤ (L : ℝ) := by
      linarith [Nat.lt_floor_add_one ((Y : ℝ) ^ α)]
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hlogL : (1 / 8 : ℝ) * Real.log (Y : ℝ) ≤ Real.log (L : ℝ) := by
      have h1 : (Y : ℝ) ^ (1 / 8 : ℝ) ≤ (L : ℝ) := by
        have hY18 : 2 ≤ (Y : ℝ) ^ (1 / 8 : ℝ) := by
          have : (2 : ℝ) ^ (8 : ℕ) ≤ (Y : ℝ) := by exact_mod_cast (show 256 ≤ Y by omega)
          have hr := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 8)
          rwa [← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num),
            show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
        have hprod : 2 * (Y : ℝ) ^ (1 / 8 : ℝ) ≤ (Y : ℝ) ^ (1 / 4 : ℝ) := by
          calc 2 * (Y : ℝ) ^ (1 / 8 : ℝ) ≤ (Y : ℝ) ^ (1 / 8 : ℝ) * (Y : ℝ) ^ (1 / 8 : ℝ) := by gcongr
            _ = (Y : ℝ) ^ ((1 / 8 : ℝ) + 1 / 8) := (Real.rpow_add hY_pos _ _).symm
            _ = (Y : ℝ) ^ (1 / 4 : ℝ) := by norm_num
        have h14 : (Y : ℝ) ^ (1 / 4 : ℝ) ≤ (Y : ℝ) ^ α :=
          Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith)
        linarith
      have h2 := Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) h1
      rwa [Real.log_rpow hY_pos] at h2
    have hlogYL : Real.log (Y : ℝ) / 2 ≤ Real.log ((Y : ℝ) / (L : ℝ)) := by
      have hL_le_sq : (L : ℝ) ≤ Real.sqrt (Y : ℝ) :=
        (show (L : ℝ) ≤ (R : ℝ) by exact_mod_cast hL_lt_R.le).trans hR_le_sqrt
      have hdiv : Real.sqrt (Y : ℝ) ≤ (Y : ℝ) / (L : ℝ) := by
        rw [le_div_iff₀ hL_pos]
        calc Real.sqrt (Y : ℝ) * (L : ℝ) ≤ Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) := by gcongr
          _ = (Y : ℝ) := Real.mul_self_sqrt hY_pos.le
      have h1 := Real.log_le_log (Real.sqrt_pos.mpr hY_pos) hdiv
      rwa [Real.log_sqrt hY_pos.le] at h1
    have hlogL_pos : 0 < Real.log (L : ℝ) := by linarith
    have hlogYL_pos : 0 < Real.log ((Y : ℝ) / (L : ℝ)) := by linarith
    dsimp [φ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (Y : ℝ) ^ α / 2 * ((1 / 8 : ℝ) * Real.log (Y : ℝ)) * (Real.log (Y : ℝ) / 2) ≤
        (L : ℝ) * Real.log (L : ℝ) * Real.log ((Y : ℝ) / (L : ℝ)) := by gcongr
    have hnn : 0 ≤ (Y : ℝ) ^ α * (Real.log (Y : ℝ)) ^ 2 := by positivity
    linarith [show (Y : ℝ) ^ α / 2 * ((1 / 8 : ℝ) * Real.log (Y : ℝ)) * (Real.log (Y : ℝ) / 2) =
      (1 / 32 : ℝ) * ((Y : ℝ) ^ α * (Real.log (Y : ℝ)) ^ 2) by ring]
  -- Step 1: prime sum vs von Mangoldt sum
  have hstep1 : |(∑ p ∈ (Finset.Ioc L R).filter Nat.Prime,
        (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ)))) -
      (∑ n ∈ Finset.Ioc L R, Λ n * φ (n : ℝ))| ≤ ε / (4 * Real.log (Y : ℝ)) := by
    have hprime_eq : ∑ p ∈ (Finset.Ioc L R).filter Nat.Prime,
          (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ))) =
        ∑ n ∈ Finset.Ioc L R, (if n.Prime then Λ n * φ (n : ℝ) else 0) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpp := (mem_filter.mp hp).2
      have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpp]
      dsimp [φ]; field_simp [hlogp]
    rw [hprime_eq, ← Finset.sum_sub_distrib]
    set B := (Finset.Ioc L R).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0)
    have hB_sub : B ⊆ ((Finset.Icc 2 ⌊Real.sqrt (R : ℝ)⌋₊) ×ˢ (Finset.Icc 2 (Nat.log 2 R))).image
        (fun pr => pr.1 ^ pr.2) := by
      intro n hn
      rcases mem_filter.mp hn with ⟨hnI, hnp, hlam⟩
      have hnR := (mem_Ioc.mp hnI).2
      obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).mp
        (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hlam)
      have hk2 : 2 ≤ k := by
        by_contra hc; have hk1 : k = 1 := by omega
        subst hk1; simp only [pow_one] at hpk; exact hnp (hpk ▸ hp)
      have hpsq : p ^ 2 ≤ R := (Nat.pow_le_pow_right hp.pos hk2).trans (hpk.le.trans hnR)
      have hp_le : p ≤ ⌊Real.sqrt (R : ℝ)⌋₊ := by
        refine Nat.le_floor ?_
        rw [Real.le_sqrt (Nat.cast_nonneg p) (Nat.cast_nonneg R)]
        exact_mod_cast hpsq
      have hk_le : k ≤ Nat.log 2 R := Nat.le_log_of_pow_le (by norm_num)
        ((Nat.pow_le_pow_left hp.two_le k).trans (hpk.le.trans hnR))
      exact mem_image.mpr ⟨(p, k), mem_product.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hp_le⟩,
        mem_Icc.mpr ⟨hk2, hk_le⟩⟩, hpk⟩
    have hB_card : (B.card : ℝ) ≤ 2 * Real.sqrt (R : ℝ) * Real.log (Y : ℝ) := by
      have hc : B.card ≤ ⌊Real.sqrt (R : ℝ)⌋₊ * Nat.log 2 R := by
        calc B.card ≤ (((Icc 2 ⌊Real.sqrt (R : ℝ)⌋₊) ×ˢ (Icc 2 (Nat.log 2 R))).image _).card :=
              card_le_card hB_sub
          _ ≤ ((Icc 2 ⌊Real.sqrt (R : ℝ)⌋₊) ×ˢ (Icc 2 (Nat.log 2 R))).card := card_image_le
          _ = (Icc 2 ⌊Real.sqrt (R : ℝ)⌋₊).card * (Icc 2 (Nat.log 2 R)).card := card_product _ _
          _ ≤ ⌊Real.sqrt (R : ℝ)⌋₊ * Nat.log 2 R := by
              rw [Nat.card_Icc, Nat.card_Icc]; exact Nat.mul_le_mul (by omega) (by omega)
      have hfl : (⌊Real.sqrt (R : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (R : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hnl : (Nat.log 2 R : ℝ) ≤ 2 * Real.log (Y : ℝ) := by
        have hpow : (2 : ℝ) ^ (Nat.log 2 R) ≤ (Y : ℝ) :=
          (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ (Nat.log 2 R) ≤ (R : ℝ)).trans hR_lt_Y.le
        have hl := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at hl; nlinarith
      calc (B.card : ℝ) ≤ (⌊Real.sqrt (R : ℝ)⌋₊ : ℝ) * (Nat.log 2 R : ℝ) := by exact_mod_cast hc
        _ ≤ Real.sqrt (R : ℝ) * (2 * Real.log (Y : ℝ)) := by gcongr
        _ = 2 * Real.sqrt (R : ℝ) * Real.log (Y : ℝ) := by ring
    have hdiff_le : |∑ n ∈ Finset.Ioc L R, ((if n.Prime then Λ n * φ (n : ℝ) else 0) - Λ n * φ (n : ℝ))| ≤
        (B.card : ℝ) * (Real.log (Y : ℝ) * φ (L : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∑ n ∈ Finset.Ioc L R, |(if n.Prime then Λ n * φ (n : ℝ) else 0) - Λ n * φ (n : ℝ)| ≤
          ∑ _n ∈ B, Real.log (Y : ℝ) * φ (L : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hn1, hn2⟩ := mem_Ioc.mp hn
        by_cases hp : n.Prime
        · simp [hp]
        · by_cases hlam : Λ n = 0
          · simp [hp, hlam]
          · simp only [hp, hlam, not_false_eq_true, ne_eq, and_self, ↓reduceIte, zero_sub, abs_neg]
            have hφn_pos := hφ_pos (n : ℝ) ⟨by exact_mod_cast hn1.le, by exact_mod_cast hn2⟩
            have hφn_le : φ (n : ℝ) ≤ φ (L : ℝ) :=
              hφ_anti ⟨le_rfl, by exact_mod_cast hL_lt_R.le⟩
                ⟨by exact_mod_cast hn1.le, by exact_mod_cast hn2⟩ (by exact_mod_cast hn1.le)
            rw [abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hφn_pos.le)]
            have hlam_le : Λ n ≤ Real.log (Y : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log.trans
                (Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
                  ((by exact_mod_cast hn2 : (n : ℝ) ≤ (R : ℝ)).trans hR_lt_Y.le))
            exact mul_le_mul hlam_le hφn_le hφn_pos.le hlogY_pos.le
      exact hle.trans (by simp [nsmul_eq_mul])
    have hsqrtR : Real.sqrt (R : ℝ) ≤ (Y : ℝ) ^ (1 / 4 : ℝ) := by
      calc Real.sqrt (R : ℝ) ≤ Real.sqrt (Real.sqrt (Y : ℝ)) := Real.sqrt_le_sqrt hR_le_sqrt
        _ = (Y : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hY_pos.le]; norm_num
    have hYa : (Y : ℝ) ^ (1 / 3 : ℝ) ≤ (Y : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hY1.le hα
    have hY_112 : (Y : ℝ) ^ (1 / 4 : ℝ) / (Y : ℝ) ^ α ≤ 1 / (Y : ℝ) ^ (1 / 12 : ℝ) := by
      calc (Y : ℝ) ^ (1 / 4 : ℝ) / (Y : ℝ) ^ α
          ≤ (Y : ℝ) ^ (1 / 4 : ℝ) / (Y : ℝ) ^ (1 / 3 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hYa
        _ = (Y : ℝ) ^ ((1 / 4 : ℝ) - 1 / 3) := (Real.rpow_sub hY_pos _ _).symm
        _ = (Y : ℝ) ^ (-(1 / 12 : ℝ)) := by norm_num
        _ = 1 / (Y : ℝ) ^ (1 / 12 : ℝ) := by rw [Real.rpow_neg hY_pos.le, ← one_div]
    have h200_le : 200 / (Y : ℝ) ^ (1 / 12 : ℝ) ≤ ε / (4 * Real.log (Y : ℝ)) := by
      have hY112_ge : (Y : ℝ) ^ (1 / 24 : ℝ) ≤ (Y : ℝ) ^ (1 / 12 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY1.le (by norm_num)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 800 * Real.log (Y : ℝ) ≤ ε * (Y : ℝ) ^ (1 / 24 : ℝ) := by nlinarith
      nlinarith
    have hB_le2 : (B.card : ℝ) ≤ 2 * (Y : ℝ) ^ (1 / 4 : ℝ) * Real.log (Y : ℝ) :=
      hB_card.trans (by gcongr)
    calc _ ≤ (B.card : ℝ) * (Real.log (Y : ℝ) * φ (L : ℝ)) := hdiff_le
      _ ≤ (2 * (Y : ℝ) ^ (1 / 4 : ℝ) * Real.log (Y : ℝ)) *
            (Real.log (Y : ℝ) * (100 / ((Y : ℝ) ^ α * (Real.log (Y : ℝ)) ^ 2))) := by
          have hφL_nn : 0 ≤ φ (L : ℝ) := (hφ_pos (L : ℝ) ⟨le_rfl, by exact_mod_cast hL_lt_R.le⟩).le
          exact mul_le_mul hB_le2 (mul_le_mul_of_nonneg_left hφL_le hlogY_pos.le)
            (mul_nonneg hlogY_pos.le hφL_nn) (by positivity)
      _ = 200 * ((Y : ℝ) ^ (1 / 4 : ℝ) / (Y : ℝ) ^ α) := by
          field_simp [hlogY_pos.ne', (Real.rpow_pos_of_pos hY_pos α).ne']; ring
      _ ≤ 200 * (1 / (Y : ℝ) ^ (1 / 12 : ℝ)) := by gcongr
      _ = 200 / (Y : ℝ) ^ (1 / 12 : ℝ) := by ring
      _ ≤ ε / (4 * Real.log (Y : ℝ)) := h200_le
  -- Step 2: von Mangoldt sum vs smooth sum via Abel summation
  have hstep2 : |(∑ n ∈ Finset.Ioc L R, Λ n * φ (n : ℝ)) -
      (∑ n ∈ Finset.Ioc L R, φ (n : ℝ))| ≤ ε / (4 * Real.log (Y : ℝ)) := by
    have hrew : (∑ n ∈ Finset.Ioc L R, Λ n * φ (n : ℝ)) - (∑ n ∈ Finset.Ioc L R, φ (n : ℝ)) =
        ∑ n ∈ Finset.Ioc L R, (Λ n - 1) * φ (n : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hrew]
    set M : ℝ := C * (Y : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (1 / 24 : ℝ)
    have hM_nn : 0 ≤ M := by positivity
    have hE : ∀ n, L ≤ n → n ≤ R → |(∑ k ∈ Finset.range (n + 1), Λ k) - (n : ℝ)| ≤ M := by
      intro n hn1 hn2
      have hn2' : 2 ≤ n := by omega
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2'
      have h1 := grh_psi_error hAP hn2'
      have hsq : Real.sqrt (n : ℝ) ≤ (Y : ℝ) ^ (1 / 4 : ℝ) := by
        calc Real.sqrt (n : ℝ) ≤ Real.sqrt (R : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hn2)
          _ ≤ Real.sqrt (Real.sqrt (Y : ℝ)) := Real.sqrt_le_sqrt hR_le_sqrt
          _ = (Y : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hY_pos.le]; norm_num
      have hlog : Real.log (2 * (n : ℝ)) ≤ Real.log (2 * (Y : ℝ)) :=
        Real.log_le_log (by positivity) (by
          have : (n : ℝ) ≤ (Y : ℝ) := (by exact_mod_cast hn2 : (n : ℝ) ≤ (R : ℝ)).trans hR_lt_Y.le
          linarith)
      have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
      calc |(∑ k ∈ Finset.range (n + 1), Λ k) - (n : ℝ)|
          ≤ C * Real.sqrt (n : ℝ) * (Real.log (2 * (n : ℝ))) ^ 2 := h1
        _ ≤ C * (Y : ℝ) ^ (1 / 4 : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 2 := by gcongr
        _ ≤ C * (Y : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (1 / 24 : ℝ) := by gcongr
    have habel := abel_sum_decreasing_le hL_lt_R.le (fun n => Λ n) (fun n => φ (n : ℝ))
      (fun n h1 h2 => (hφ_pos (n : ℝ) ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩).le)
      (fun n h1 h2 => hφ_anti ⟨by exact_mod_cast h1, by exact_mod_cast h2.le⟩
        ⟨by exact_mod_cast (show L ≤ n + 1 by omega), by exact_mod_cast h2⟩
        (by exact_mod_cast Nat.le_succ n))
      hM_nn hE
    have hYa : (Y : ℝ) ^ (1 / 3 : ℝ) ≤ (Y : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hY1.le hα
    have hpow_div : (Y : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (1 / 24 : ℝ) / (Y : ℝ) ^ α ≤
        1 / (Y : ℝ) ^ (1 / 24 : ℝ) := by
      have hprod : (Y : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (1 / 24 : ℝ) = (Y : ℝ) ^ (7 / 24 : ℝ) := by
        rw [← Real.rpow_add hY_pos]; norm_num
      rw [hprod]
      calc (Y : ℝ) ^ (7 / 24 : ℝ) / (Y : ℝ) ^ α
          ≤ (Y : ℝ) ^ (7 / 24 : ℝ) / (Y : ℝ) ^ (1 / 3 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hYa
        _ = (Y : ℝ) ^ ((7 / 24 : ℝ) - 1 / 3) := (Real.rpow_sub hY_pos _ _).symm
        _ = (Y : ℝ) ^ (-(1 / 24 : ℝ)) := by norm_num
        _ = 1 / (Y : ℝ) ^ (1 / 24 : ℝ) := by rw [Real.rpow_neg hY_pos.le, ← one_div]
    have h800_le : 200 * C / ((Real.log (Y : ℝ)) ^ 2 * (Y : ℝ) ^ (1 / 24 : ℝ)) ≤
        ε / (4 * Real.log (Y : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 800 * C * Real.log (Y : ℝ) ≤ ε * (Y : ℝ) ^ (1 / 24 : ℝ) := by
        have : 800 * C ≤ 1000 * (C + 10) := by linarith
        exact (mul_le_mul_of_nonneg_right this hlogY_pos.le).trans hK_mul
      have h2 := mul_le_mul_of_nonneg_right h1 hlogY_pos.le
      linarith [show 200 * C * (4 * Real.log (Y : ℝ)) ≤ 800 * C * Real.log (Y : ℝ) * Real.log (Y : ℝ) by
        have h3 : 800 * C * Real.log (Y : ℝ) ≤ 800 * C * Real.log (Y : ℝ) * Real.log (Y : ℝ) :=
          le_mul_of_one_le_right (by positivity) hlogY_ge1
        linarith,
        show ε * ((Real.log (Y : ℝ)) ^ 2 * (Y : ℝ) ^ (1 / 24 : ℝ)) =
          ε * (Y : ℝ) ^ (1 / 24 : ℝ) * Real.log (Y : ℝ) * Real.log (Y : ℝ) by ring,
        show ε * (Y : ℝ) ^ (1 / 24 : ℝ) * Real.log (Y : ℝ) ≤
          ε * (Y : ℝ) ^ (1 / 24 : ℝ) * Real.log (Y : ℝ) * Real.log (Y : ℝ) by
          exact le_mul_of_one_le_right (by positivity) hlogY_ge1]
    calc |∑ n ∈ Finset.Ioc L R, (Λ n - 1) * φ (n : ℝ)|
        ≤ 2 * M * φ (L : ℝ) := habel
      _ ≤ 2 * (C * (Y : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (1 / 24 : ℝ)) *
            (100 / ((Y : ℝ) ^ α * (Real.log (Y : ℝ)) ^ 2)) := by gcongr
      _ = (200 * C / (Real.log (Y : ℝ)) ^ 2) *
            ((Y : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (1 / 24 : ℝ) / (Y : ℝ) ^ α) := by ring
      _ ≤ (200 * C / (Real.log (Y : ℝ)) ^ 2) * (1 / (Y : ℝ) ^ (1 / 24 : ℝ)) := by gcongr
      _ = 200 * C / ((Real.log (Y : ℝ)) ^ 2 * (Y : ℝ) ^ (1 / 24 : ℝ)) := by ring
      _ ≤ ε / (4 * Real.log (Y : ℝ)) := h800_le
  -- Step 3: smooth sum vs integral
  have hstep3 : |(∑ n ∈ Finset.Ioc L R, φ (n : ℝ)) - ∫ t in (L : ℝ)..(R : ℝ), φ t| ≤
      ε / (4 * Real.log (Y : ℝ)) := by
    have hcont : ∀ k : ℕ, L ≤ k → k < R →
        IntervalIntegrable φ MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      intro k hk1 hk2
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
      intro t ht
      have ht1 : 1 < t := lt_of_lt_of_le (by exact_mod_cast (show 1 < k by omega)) ht.1
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have htY : t < (Y : ℝ) := ht.2.trans_lt ((by exact_mod_cast hk2 : ((k + 1 : ℕ) : ℝ) ≤ (R : ℝ)).trans_lt hR_lt_Y)
      have h1 : 0 < Real.log t := Real.log_pos ht1
      have h2 : 0 < Real.log ((Y : ℝ) / t) := Real.log_pos ((one_lt_div ht0).mpr htY)
      have hden_ne : t * Real.log t * Real.log ((Y : ℝ) / t) ≠ 0 := by positivity
      refine ContinuousAt.continuousWithinAt ?_
      refine continuousAt_const.div ?_ hden_ne
      exact (continuousAt_id.mul (Real.continuousAt_log ht0.ne')).mul
        ((Real.continuousAt_log (div_pos hY_pos ht0).ne').comp
          (continuousAt_const.div continuousAt_id ht0.ne'))
    have hriem := sum_Ioc_sub_integral_le_of_antitone hL_lt_R.le φ
      (fun t ht => (hφ_pos t ht).le) hφ_anti hcont
    have hYa : (Y : ℝ) ^ (1 / 24 : ℝ) ≤ (Y : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith)
    calc _ ≤ φ (L : ℝ) := hriem
      _ ≤ 100 / ((Y : ℝ) ^ α * (Real.log (Y : ℝ)) ^ 2) := hφL_le
      _ ≤ 100 / ((Y : ℝ) ^ (1 / 24 : ℝ) * (Real.log (Y : ℝ)) ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
      _ ≤ ε / (4 * Real.log (Y : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : 400 * Real.log (Y : ℝ) ≤ ε * (Y : ℝ) ^ (1 / 24 : ℝ) := by
            have : 400 ≤ 1000 * (C + 10) := by linarith
            exact (mul_le_mul_of_nonneg_right this hlogY_pos.le).trans hK_mul
          have h2 : ε * (Y : ℝ) ^ (1 / 24 : ℝ) ≤ ε * ((Y : ℝ) ^ (1 / 24 : ℝ) * (Real.log (Y : ℝ)) ^ 2) := by
            have hsq1 : 1 ≤ (Real.log (Y : ℝ)) ^ 2 := one_le_pow₀ hlogY_ge1
            calc ε * (Y : ℝ) ^ (1 / 24 : ℝ) = ε * (Y : ℝ) ^ (1 / 24 : ℝ) * 1 := (mul_one _).symm
              _ ≤ ε * (Y : ℝ) ^ (1 / 24 : ℝ) * (Real.log (Y : ℝ)) ^ 2 := by gcongr
              _ = ε * ((Y : ℝ) ^ (1 / 24 : ℝ) * (Real.log (Y : ℝ)) ^ 2) := by ring
          linarith
  -- Step 4: evaluate exact integral and compare floor endpoints L, R to Y^α, Y^β
  have hstep4 : |(∫ t in (L : ℝ)..(R : ℝ), φ t) -
      Real.log ((β * (1 - α)) / (α * (1 - β))) / Real.log (Y : ℝ)| ≤
      ε / (4 * Real.log (Y : ℝ)) := by
    have hL1 : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
    have hint := integral_inv_mul_log_mul_log_div hY1 hL1 (by exact_mod_cast hL_lt_R.le) hR_lt_Y
    rw [hint, ← sub_div, abs_div, abs_of_pos hlogY_pos]
    have hA := log_endpoint_approx hY1 hlogY_ge1 hα le_rfl hαβ.le hβ hε h16a hgap_bd hhalf_bd rfl
    have hB := log_endpoint_approx hY1 hlogY_ge1 hα hαβ.le le_rfl hβ hε h16a hgap_bd hhalf_bd rfl
    have hrew_log : Real.log ((β * (1 - α)) / (α * (1 - β))) =
        Real.log (β / (1 - β)) - Real.log (α / (1 - α)) := by
      rw [← Real.log_div (div_pos (by linarith) (by linarith)).ne' (div_pos (by linarith) (by linarith)).ne']
      congr 1; field_simp
    have htot : |Real.log (Real.log (R : ℝ) / Real.log ((Y : ℝ) / (R : ℝ))) -
        Real.log (Real.log (L : ℝ) / Real.log ((Y : ℝ) / (L : ℝ))) -
        Real.log ((β * (1 - α)) / (α * (1 - β)))| ≤ ε / 4 := by
      rw [hrew_log]
      have hsplit : Real.log (Real.log (R : ℝ) / Real.log ((Y : ℝ) / (R : ℝ))) -
          Real.log (Real.log (L : ℝ) / Real.log ((Y : ℝ) / (L : ℝ))) -
          (Real.log (β / (1 - β)) - Real.log (α / (1 - α))) =
          (Real.log (Real.log (R : ℝ) / Real.log ((Y : ℝ) / (R : ℝ))) - Real.log (β / (1 - β))) -
          (Real.log (Real.log (L : ℝ) / Real.log ((Y : ℝ) / (L : ℝ))) - Real.log (α / (1 - α))) := by ring
      rw [hsplit]
      exact (abs_sub _ _).trans (by linarith)
    calc _ ≤ (ε / 4) / Real.log (Y : ℝ) := div_le_div_of_nonneg_right htot hlogY_pos.le
      _ = ε / (4 * Real.log (Y : ℝ)) := by ring
  have h12 := abs_sub_le
    (∑ p ∈ (Finset.Ioc L R).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ))))
    (∑ n ∈ Finset.Ioc L R, Λ n * φ (n : ℝ))
    (Real.log ((β * (1 - α)) / (α * (1 - β))) / Real.log (Y : ℝ))
  have h23 := abs_sub_le
    (∑ n ∈ Finset.Ioc L R, Λ n * φ (n : ℝ))
    (∑ n ∈ Finset.Ioc L R, φ (n : ℝ))
    (Real.log ((β * (1 - α)) / (α * (1 - β))) / Real.log (Y : ℝ))
  have h34 := abs_sub_le
    (∑ n ∈ Finset.Ioc L R, φ (n : ℝ))
    (∫ t in (L : ℝ)..(R : ℝ), φ t)
    (Real.log ((β * (1 - α)) / (α * (1 - β))) / Real.log (Y : ℝ))
  linarith [show ε / (4 * Real.log (Y : ℝ)) + ε / (4 * Real.log (Y : ℝ)) +
    ε / (4 * Real.log (Y : ℝ)) + ε / (4 * Real.log (Y : ℝ)) = ε / Real.log (Y : ℝ) by ring]

end
end Fb10
