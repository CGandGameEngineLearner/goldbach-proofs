import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.SectorRigidity

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

section EntryParams

open scoped Classical BigOperators

private lemma R_div_beta_sq_tendsto_zero {β : ℕ → ℝ}
    (hβ_sqrt : Filter.Tendsto (fun l => β l / Real.sqrt (R l)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun l => R l / (β l) ^ 2) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun l => (β l / Real.sqrt (R l))⁻¹) Filter.atTop (nhds 0) :=
    Filter.Tendsto.inv_tendsto_atTop hβ_sqrt
  have hsq : Filter.Tendsto (fun l => ((β l / Real.sqrt (R l))⁻¹) ^ 2) Filter.atTop (nhds (0 ^ 2)) :=
    hinv.pow 2
  rw [zero_pow (by norm_num : 2 ≠ 0)] at hsq
  refine hsq.congr fun l => ?_
  have hRpos : 0 < R l := R_pos l
  rw [inv_div, div_pow, Real.sq_sqrt hRpos.le]

private lemma inv_R_tendsto_zero :
    Filter.Tendsto (fun l : ℕ => 1 / R l) Filter.atTop (nhds 0) := by
  have hR : Filter.Tendsto R Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun l : ℕ => (l : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have h2 := Filter.Tendsto.atTop_add h1 (tendsto_const_nhds (x := (3 : ℝ)))
    exact h2.congr fun l => rfl
  exact (Filter.Tendsto.inv_tendsto_atTop hR).congr fun l => by simp [one_div]

private lemma sqrt_add_le_entry {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have hsq : Real.sqrt (x + y) ^ 2 ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    rw [Real.sq_sqrt (by linarith only [hx, hy])]
    have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
    have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
    have hprod : 0 ≤ Real.sqrt x * Real.sqrt y := mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
    nlinarith only [hsx, hsy, hprod]
  nlinarith only [hsq, Real.sqrt_nonneg (x + y), Real.sqrt_nonneg x, Real.sqrt_nonneg y]

private lemma rpow_le_rpow_neg8 {b e : ℝ} (hb : 1 ≤ b) (he : e ≤ -(1 : ℝ) / 8) :
    b ^ e ≤ b ^ (-(1 : ℝ) / 8) :=
  Real.rpow_le_rpow_of_exponent_le hb he

private lemma caseB_D_meas_bound {l s0 : ℕ} {b d C_d cLog ρ γ : ℝ}
    (hb_ge1 : 1 ≤ b) (hCd_pos : 0 < C_d) (hcLog_pos : 0 < cLog)
    (hd_eq : d = C_d * b ^ (-(5 : ℝ) / 2))
    (hs0_lb : (1 / 2 : ℝ) * b ^ ((9 : ℝ) / 8) ≤ (s0 : ℝ))
    (hlogM0 : Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) ≤ cLog * b ^ ((1 : ℝ) / 8))
    (hR_eq : R l = ρ * b ^ 2) (hρ_nn : 0 ≤ ρ) (hρ_le : ρ ≤ γ) (hρ_le1 : ρ ≤ 1) :
    (3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) +
      108 * b * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) / (b * R l) ≤
      (24 * cLog + 108 * 1024 / C_d) * γ := by
  have hb_pos : 0 < b := by linarith only [hb_ge1]
  have hRpos : 0 < R l := R_pos l
  have hVR : (V l : ℝ) = R l ^ 3 := V_eq_R_pow l
  have hs0_pos : (0 : ℝ) < (s0 : ℝ) := lt_of_lt_of_le (by positivity) hs0_lb
  have hd_pos : 0 < d := by rw [hd_eq]; positivity
  have hb_rpow_le1 : ∀ {e : ℝ}, e ≤ 0 → b ^ e ≤ 1 := fun {e} he =>
    Real.rpow_le_one_of_one_le_of_nonpos hb_ge1 he
  have hlogM0_nn : 0 ≤ Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8 * M_of d s0 + 1 by omega))
  have ht1 : 3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) / (b * R l) ≤
      (24 * cLog) * γ := by
    have hs03 : (1 / 8 : ℝ) * b ^ ((27 : ℝ) / 8) ≤ (s0 : ℝ) ^ 3 := by
      have h1 := pow_le_pow_left₀ (by positivity) hs0_lb 3
      rw [mul_pow, ← Real.rpow_natCast (b ^ ((9 : ℝ) / 8)) 3, ← Real.rpow_mul hb_pos.le] at h1
      norm_num at h1; exact h1
    have hrew : 3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) / (b * R l) =
        3 * R l ^ 2 * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) / (b * (s0 : ℝ) ^ 3) := by
      rw [hVR]; field_simp [hRpos.ne', hb_pos.ne', hs0_pos.ne']
    rw [hrew]
    have hnum := mul_le_mul_of_nonneg_left hlogM0 (by positivity : 0 ≤ 3 * R l ^ 2)
    have hden : (1 / 8 : ℝ) * b ^ ((35 : ℝ) / 8) ≤ b * (s0 : ℝ) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hs03 hb_pos.le
      refine le_trans ?_ h1
      have heq : b * ((1 / 8 : ℝ) * b ^ ((27 : ℝ) / 8)) = (1 / 8 : ℝ) * b ^ ((35 : ℝ) / 8) := by
        rw [show b * ((1 / 8 : ℝ) * b ^ ((27 : ℝ) / 8)) = (1 / 8 : ℝ) * (b ^ (1 : ℝ) * b ^ ((27 : ℝ) / 8)) by
          rw [Real.rpow_one]; ring, ← Real.rpow_add hb_pos]
        congr 2; norm_num
      linarith only [heq]
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
    have hsimp : 3 * R l ^ 2 * (cLog * b ^ ((1 : ℝ) / 8)) / ((1 / 8 : ℝ) * b ^ ((35 : ℝ) / 8)) =
        (24 * cLog) * ρ ^ 2 * b ^ (-(1 : ℝ) / 4) := by
      rw [hR_eq]
      have hb4 : (b ^ 2) ^ 2 = b ^ (4 : ℝ) := by
        rw [← Real.rpow_natCast b 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hb_pos.le]; norm_num
      rw [mul_pow, hb4, show 3 * (ρ ^ 2 * b ^ (4 : ℝ)) * (cLog * b ^ ((1 : ℝ) / 8)) =
          (24 * cLog * ρ ^ 2) * ((1 / 8 : ℝ) * (b ^ (4 : ℝ) * b ^ ((1 : ℝ) / 8))) by ring,
        ← Real.rpow_add hb_pos, mul_div_assoc, div_eq_mul_inv, mul_inv,
        show (1 / 8 : ℝ) * b ^ ((4 : ℝ) + 1 / 8) * ((1 / 8 : ℝ)⁻¹ * (b ^ ((35 : ℝ) / 8))⁻¹) =
          ((1 / 8 : ℝ) * (1 / 8 : ℝ)⁻¹) * (b ^ ((4 : ℝ) + 1 / 8) * b ^ (-((35 : ℝ) / 8))) by
          rw [Real.rpow_neg hb_pos.le]; ring,
        mul_inv_cancel₀ (by norm_num), one_mul, ← Real.rpow_add hb_pos]
      congr 2; norm_num
    rw [hsimp] at hdiv
    have hρ2 : ρ ^ 2 ≤ γ := by nlinarith only [hρ_nn, hρ_le, hρ_le1]
    have hb14 : b ^ (-(1 : ℝ) / 4) ≤ 1 := hb_rpow_le1 (by norm_num)
    calc _ ≤ (24 * cLog) * ρ ^ 2 * 1 := hdiv.trans (mul_le_mul_of_nonneg_left hb14 (by positivity))
      _ ≤ (24 * cLog) * γ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hρ2 (by positivity)
  have ht2 : 108 * b * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d) / (b * R l) ≤ (108 * 1024 / C_d) * γ := by
    have hs010 : (1 / 1024 : ℝ) * b ^ ((45 : ℝ) / 4) ≤ (s0 : ℝ) ^ 10 := by
      have h1 := pow_le_pow_left₀ (by positivity) hs0_lb 10
      rw [mul_pow, ← Real.rpow_natCast (b ^ ((9 : ℝ) / 8)) 10, ← Real.rpow_mul hb_pos.le] at h1
      norm_num at h1; exact h1
    have hrew : 108 * b * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d) / (b * R l) =
        108 * R l ^ 2 / ((s0 : ℝ) ^ 10 * d) := by
      rw [hVR]; field_simp [hRpos.ne', hb_pos.ne', hs0_pos.ne', hd_pos.ne']
    rw [hrew]
    have hden : (C_d / 1024) * b ^ ((35 : ℝ) / 4) ≤ (s0 : ℝ) ^ 10 * d := by
      have h1 := mul_le_mul_of_nonneg_right hs010 hd_pos.le
      refine le_trans ?_ h1
      rw [hd_eq]
      have heq : (1 / 1024 : ℝ) * b ^ ((45 : ℝ) / 4) * (C_d * b ^ (-(5 : ℝ) / 2)) =
          (C_d / 1024) * b ^ ((35 : ℝ) / 4) := by
        rw [show (1 / 1024 : ℝ) * b ^ ((45 : ℝ) / 4) * (C_d * b ^ (-(5 : ℝ) / 2)) =
            (C_d / 1024) * (b ^ ((45 : ℝ) / 4) * b ^ (-(5 : ℝ) / 2)) by ring,
          ← Real.rpow_add hb_pos]
        congr 2; norm_num
      linarith only [heq]
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 108 * R l ^ 2) (by positivity) hden
    have hsimp : 108 * R l ^ 2 / ((C_d / 1024) * b ^ ((35 : ℝ) / 4)) =
        (108 * 1024 / C_d) * ρ ^ 2 * b ^ (-(19 : ℝ) / 4) := by
      rw [hR_eq]
      have hb4 : (b ^ 2) ^ 2 = b ^ (4 : ℝ) := by
        rw [← Real.rpow_natCast b 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hb_pos.le]; norm_num
      rw [mul_pow, hb4, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hb_pos.le,
        show 108 * (ρ ^ 2 * b ^ (4 : ℝ)) * ((C_d / 1024)⁻¹ * b ^ (-((35 : ℝ) / 4))) =
          (108 * 1024 / C_d * ρ ^ 2) * (b ^ (4 : ℝ) * b ^ (-((35 : ℝ) / 4))) by
          field_simp [hCd_pos.ne']; try ring,
        ← Real.rpow_add hb_pos]
      congr 2; norm_num
    rw [hsimp] at hdiv
    have hρ2 : ρ ^ 2 ≤ γ := by nlinarith only [hρ_nn, hρ_le, hρ_le1]
    have hb19 : b ^ (-(19 : ℝ) / 4) ≤ 1 := hb_rpow_le1 (by norm_num)
    calc _ ≤ (108 * 1024 / C_d) * ρ ^ 2 * 1 := hdiv.trans (mul_le_mul_of_nonneg_left hb19 (by positivity))
      _ ≤ (108 * 1024 / C_d) * γ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hρ2 (by positivity)
  rw [add_div, add_mul]
  linarith only [ht1, ht2]

private lemma caseB_G_err_bound {l sMin s0 : ℕ} {b d C_d cMin cLog ρ γ : ℝ}
    (hb_ge1 : 1 ≤ b) (hCd_pos : 0 < C_d) (hcMin_pos : 0 < cMin) (hcLog_pos : 0 < cLog)
    (hd_eq : d = C_d * b ^ (-(5 : ℝ) / 2))
    (hsqrt_d : Real.sqrt d = Real.sqrt C_d * b ^ (-(5 : ℝ) / 4))
    (hsMin_lb : cMin * b ^ ((1 : ℝ) / 2) ≤ (sMin : ℝ))
    (hsMin_ub : (sMin : ℝ) ≤ 2 * cMin * b ^ ((1 : ℝ) / 2))
    (hs0_lb : (1 / 2 : ℝ) * b ^ ((9 : ℝ) / 8) ≤ (s0 : ℝ))
    (hs0_sqrtd : (s0 : ℝ) * Real.sqrt d ≤ Real.sqrt C_d * b ^ (-(1 : ℝ) / 8))
    (hlogM0 : Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) ≤ cLog * b ^ ((1 : ℝ) / 8))
    (hR_eq : R l = ρ * b ^ 2) (hρ_nn : 0 ≤ ρ) (hρ_le : ρ ≤ γ)
    (hb_inv8 : b ^ (-(1 : ℝ) / 8) ≤ γ) :
    R l * (30000000 * (sMin : ℝ) * d +
      4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt ((10 * b * R l +
            3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ)) / (b * (V l : ℝ))) +
        252000000000000 * Real.sqrt (d / b) / Real.sqrt (sMin : ℝ) +
        210000000 / (sMin : ℝ) ^ 4 +
        200000 / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
        50000 / ((sMin : ℝ) ^ 9 * d))) ≤
      (60000000 * cMin * C_d + 28000000 * Real.sqrt 10 * Real.sqrt C_d +
       28000000 * Real.sqrt C_d * Real.sqrt (24 * cLog) +
       1008000000000000 * Real.sqrt C_d / Real.sqrt cMin +
       840000000 / cMin ^ 4 + 800000 / (cMin ^ 8 * Real.sqrt C_d) +
       200000 / (cMin ^ 9 * C_d)) * γ := by
  have hb_pos : 0 < b := by linarith only [hb_ge1]
  have hRpos : 0 < R l := R_pos l
  have hVR : (V l : ℝ) = R l ^ 3 := V_eq_R_pow l
  have hs0_pos : (0 : ℝ) < (s0 : ℝ) := lt_of_lt_of_le (by positivity) hs0_lb
  have hd_pos : 0 < d := by rw [hd_eq]; positivity
  have hb_rpow_le1 : ∀ {e : ℝ}, e ≤ 0 → b ^ e ≤ 1 := fun {e} he =>
    Real.rpow_le_one_of_one_le_of_nonpos hb_ge1 he
  have hlogM0_nn : 0 ≤ Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8 * M_of d s0 + 1 by omega))
  have hg1 : R l * (30000000 * (sMin : ℝ) * d) ≤ (60000000 * cMin * C_d) * γ := by
    have h1 : 30000000 * (sMin : ℝ) * d ≤ 60000000 * cMin * C_d * b ^ (-(2 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsMin_ub (by norm_num : (0 : ℝ) ≤ 30000000)) hd_pos.le
      refine hm.trans_eq ?_
      rw [hd_eq, show 30000000 * (2 * cMin * b ^ ((1 : ℝ) / 2)) * (C_d * b ^ (-(5 : ℝ) / 2)) =
          60000000 * cMin * C_d * (b ^ ((1 : ℝ) / 2) * b ^ (-(5 : ℝ) / 2)) by ring,
        ← Real.rpow_add hb_pos]
      congr 2; norm_num
    have h2 := mul_le_mul_of_nonneg_left h1 hRpos.le
    refine h2.trans ?_
    rw [hR_eq]
    have heq : ρ * b ^ 2 * (60000000 * cMin * C_d * b ^ (-(2 : ℝ))) = (60000000 * cMin * C_d) * ρ := by
      rw [show ρ * b ^ 2 * (60000000 * cMin * C_d * b ^ (-(2 : ℝ))) =
          60000000 * cMin * C_d * ρ * (b ^ (2 : ℝ) * b ^ (-(2 : ℝ))) by
            rw [← Real.rpow_natCast b 2]; norm_num; ring,
        ← Real.rpow_add hb_pos]
      norm_num
    rw [heq]; exact mul_le_mul_of_nonneg_left hρ_le (by positivity)
  have hg2 : R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt ((10 * b * R l +
        3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ)) / (b * (V l : ℝ))))) ≤
      (28000000 * Real.sqrt 10 * Real.sqrt C_d + 28000000 * Real.sqrt C_d * Real.sqrt (24 * cLog)) * γ := by
    have hsplit : (10 * b * R l + 3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ)) / (b * (V l : ℝ)) =
        10 / R l ^ 2 + 3 * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) / (b * (s0 : ℝ) ^ 3) := by
      rw [hVR]; field_simp [hRpos.ne', hb_pos.ne', hs0_pos.ne']
    rw [hsplit]
    have hsq_add := sqrt_add_le_entry (by positivity : 0 ≤ 10 / R l ^ 2)
      (by positivity : 0 ≤ 3 * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) / (b * (s0 : ℝ) ^ 3))
    have hsq_a : Real.sqrt (10 / R l ^ 2) = Real.sqrt 10 / R l := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hRpos.le]
    have hsq_b : Real.sqrt (3 * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) / (b * (s0 : ℝ) ^ 3)) ≤
        Real.sqrt (24 * cLog) * b ^ (-(17 : ℝ) / 8) := by
      have hs03 : (1 / 8 : ℝ) * b ^ ((27 : ℝ) / 8) ≤ (s0 : ℝ) ^ 3 := by
        have h1 := pow_le_pow_left₀ (by positivity) hs0_lb 3
        rw [mul_pow, ← Real.rpow_natCast (b ^ ((9 : ℝ) / 8)) 3, ← Real.rpow_mul hb_pos.le] at h1
        norm_num at h1; exact h1
      have hden : (1 / 8 : ℝ) * b ^ ((35 : ℝ) / 8) ≤ b * (s0 : ℝ) ^ 3 := by
        have h1 := mul_le_mul_of_nonneg_left hs03 hb_pos.le
        refine le_trans ?_ h1
        have heq : b * ((1 / 8 : ℝ) * b ^ ((27 : ℝ) / 8)) = (1 / 8 : ℝ) * b ^ ((35 : ℝ) / 8) := by
          rw [show b * ((1 / 8 : ℝ) * b ^ ((27 : ℝ) / 8)) = (1 / 8 : ℝ) * (b ^ (1 : ℝ) * b ^ ((27 : ℝ) / 8)) by
            rw [Real.rpow_one]; ring, ← Real.rpow_add hb_pos]
          congr 2; norm_num
        linarith only [heq]
      have hnum := mul_le_mul_of_nonneg_left hlogM0 (by norm_num : (0 : ℝ) ≤ 3)
      have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
      have hsimp : 3 * (cLog * b ^ ((1 : ℝ) / 8)) / ((1 / 8 : ℝ) * b ^ ((35 : ℝ) / 8)) =
          (24 * cLog) * b ^ (-(17 : ℝ) / 4) := by
        rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hb_pos.le,
          show 3 * (cLog * b ^ ((1 : ℝ) / 8)) * ((1 / 8 : ℝ)⁻¹ * b ^ (-((35 : ℝ) / 8))) =
            (24 * cLog) * (b ^ ((1 : ℝ) / 8) * b ^ (-((35 : ℝ) / 8))) by ring,
          ← Real.rpow_add hb_pos]
        congr 2; norm_num
      rw [hsimp] at hdiv
      refine (Real.sqrt_le_sqrt hdiv).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (b ^ (-(17 : ℝ) / 4)), ← Real.rpow_mul hb_pos.le]
      congr 2; norm_num
    have h1 : R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d * (Real.sqrt 10 / R l))) ≤
        (28000000 * Real.sqrt 10 * Real.sqrt C_d) * γ := by
      have heq : R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d * (Real.sqrt 10 / R l))) =
          28000000 * Real.sqrt 10 * ((s0 : ℝ) * Real.sqrt d) := by field_simp [hRpos.ne']; try ring
      rw [heq]
      have hm := mul_le_mul_of_nonneg_left (hs0_sqrtd.trans (mul_le_mul_of_nonneg_left hb_inv8 (Real.sqrt_nonneg C_d)))
        (by positivity : 0 ≤ 28000000 * Real.sqrt 10)
      linarith only [hm]
    have h2 : R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d *
        (Real.sqrt (24 * cLog) * b ^ (-(17 : ℝ) / 8)))) ≤ (28000000 * Real.sqrt C_d * Real.sqrt (24 * cLog)) * γ := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs0_sqrtd (by positivity : 0 ≤ R l * 28000000))
        (by positivity : 0 ≤ Real.sqrt (24 * cLog) * b ^ (-(17 : ℝ) / 8))
      have hrew1 : R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d *
          (Real.sqrt (24 * cLog) * b ^ (-(17 : ℝ) / 8)))) =
          R l * 28000000 * ((s0 : ℝ) * Real.sqrt d) * (Real.sqrt (24 * cLog) * b ^ (-(17 : ℝ) / 8)) := by ring
      rw [hrew1]
      refine hm.trans ?_
      rw [hR_eq]
      have hsimp : ρ * b ^ 2 * 28000000 * (Real.sqrt C_d * b ^ (-(1 : ℝ) / 8)) *
          (Real.sqrt (24 * cLog) * b ^ (-(17 : ℝ) / 8)) =
          (28000000 * Real.sqrt C_d * Real.sqrt (24 * cLog)) * ρ * b ^ (-(1 : ℝ) / 4) := by
        rw [show ρ * b ^ 2 * 28000000 * (Real.sqrt C_d * b ^ (-(1 : ℝ) / 8)) *
            (Real.sqrt (24 * cLog) * b ^ (-(17 : ℝ) / 8)) =
            28000000 * Real.sqrt C_d * Real.sqrt (24 * cLog) * ρ *
            ((b ^ (2 : ℝ) * b ^ (-(1 : ℝ) / 8)) * b ^ (-(17 : ℝ) / 8)) by
              rw [← Real.rpow_natCast b 2]; norm_num; ring,
          ← Real.rpow_add hb_pos, ← Real.rpow_add hb_pos]
        congr 2; norm_num
      rw [hsimp]
      have hb14 : b ^ (-(1 : ℝ) / 4) ≤ 1 := hb_rpow_le1 (by norm_num)
      calc _ ≤ (28000000 * Real.sqrt C_d * Real.sqrt (24 * cLog)) * ρ * 1 :=
            mul_le_mul_of_nonneg_left hb14 (by positivity)
        _ ≤ (28000000 * Real.sqrt C_d * Real.sqrt (24 * cLog)) * γ := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hρ_le (by positivity)
    have hsq_sum : Real.sqrt (10 / R l ^ 2 + 3 * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) / (b * (s0 : ℝ) ^ 3)) ≤
        Real.sqrt 10 / R l + Real.sqrt (24 * cLog) * b ^ (-(17 : ℝ) / 8) := by
      have htmp := hsq_add; rw [hsq_a] at htmp; linarith only [htmp, hsq_b]
    have hmono := mul_le_mul_of_nonneg_left hsq_sum
      (by positivity : 0 ≤ R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d)))
    linarith only [hmono, h1, h2,
      show R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d *
          (Real.sqrt 10 / R l + Real.sqrt (24 * cLog) * b ^ (-(17 : ℝ) / 8)))) =
        R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d * (Real.sqrt 10 / R l))) +
        R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d * (Real.sqrt (24 * cLog) * b ^ (-(17 : ℝ) / 8)))) by ring,
      show R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d *
          Real.sqrt (10 / R l ^ 2 + 3 * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) / (b * (s0 : ℝ) ^ 3)))) =
        R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d)) *
          Real.sqrt (10 / R l ^ 2 + 3 * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) / (b * (s0 : ℝ) ^ 3)) by ring,
      show R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d)) *
          (Real.sqrt 10 / R l + Real.sqrt (24 * cLog) * b ^ (-(17 : ℝ) / 8)) =
        R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d *
          (Real.sqrt 10 / R l + Real.sqrt (24 * cLog) * b ^ (-(17 : ℝ) / 8)))) by ring,
      show (28000000 * Real.sqrt 10 * Real.sqrt C_d + 28000000 * Real.sqrt C_d * Real.sqrt (24 * cLog)) * γ =
        (28000000 * Real.sqrt 10 * Real.sqrt C_d) * γ +
        (28000000 * Real.sqrt C_d * Real.sqrt (24 * cLog)) * γ by ring]
  have hg3 : R l * (4 * (252000000000000 * Real.sqrt (d / b) / Real.sqrt (sMin : ℝ))) ≤
      (1008000000000000 * Real.sqrt C_d / Real.sqrt cMin) * γ := by
    have hsq_db : Real.sqrt (d / b) = Real.sqrt C_d * b ^ (-(7 : ℝ) / 4) := by
      rw [hd_eq, mul_div_assoc, Real.sqrt_mul hCd_pos.le,
        show b ^ (-(5 : ℝ) / 2) / b = b ^ (-(7 : ℝ) / 2) by
          rw [div_eq_mul_inv, show b⁻¹ = b ^ (-(1 : ℝ)) by rw [Real.rpow_neg_one], ← Real.rpow_add hb_pos]
          congr 1; norm_num,
        Real.sqrt_eq_rpow (b ^ (-(7 : ℝ) / 2)), ← Real.rpow_mul hb_pos.le]
      congr 2; norm_num
    have hsq_sMin : Real.sqrt cMin * b ^ ((1 : ℝ) / 4) ≤ Real.sqrt (sMin : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hsMin_lb
      rw [Real.sqrt_mul hcMin_pos.le, Real.sqrt_eq_rpow (b ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hb_pos.le] at h1
      have h1' : Real.sqrt cMin * b ^ ((1 : ℝ) / 4) = Real.sqrt cMin * b ^ ((1 : ℝ) / 2 * (1 / 2)) := by
        congr 2; norm_num
      rw [← h1'] at h1; exact h1
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ Real.sqrt (d / b)) (by positivity) hsq_sMin
    rw [hsq_db] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ R l * (4 * 252000000000000))
    have hrew : R l * (4 * (252000000000000 * Real.sqrt (d / b) / Real.sqrt (sMin : ℝ))) =
        R l * (4 * 252000000000000) * (Real.sqrt (d / b) / Real.sqrt (sMin : ℝ)) := by ring
    rw [hrew, hsq_db]
    refine hmul.trans ?_
    rw [hR_eq]
    have hsimp : ρ * b ^ 2 * (4 * 252000000000000) *
        (Real.sqrt C_d * b ^ (-(7 : ℝ) / 4) / (Real.sqrt cMin * b ^ ((1 : ℝ) / 4))) =
        (1008000000000000 * Real.sqrt C_d / Real.sqrt cMin) * ρ := by
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hb_pos.le,
        show ρ * b ^ 2 * (4 * 252000000000000) *
            (Real.sqrt C_d * b ^ (-(7 : ℝ) / 4) * ((Real.sqrt cMin)⁻¹ * b ^ (-((1 : ℝ) / 4)))) =
            (1008000000000000 * Real.sqrt C_d / Real.sqrt cMin) * ρ *
            ((b ^ (2 : ℝ) * b ^ (-(7 : ℝ) / 4)) * b ^ (-((1 : ℝ) / 4))) by
              rw [← Real.rpow_natCast b 2]; norm_num; ring,
        ← Real.rpow_add hb_pos, ← Real.rpow_add hb_pos]
      norm_num
    rw [hsimp]; exact mul_le_mul_of_nonneg_left hρ_le (by positivity)
  have hg4 : R l * (4 * (210000000 / (sMin : ℝ) ^ 4)) ≤ (840000000 / cMin ^ 4) * γ := by
    have hs4 : cMin ^ 4 * b ^ 2 ≤ (sMin : ℝ) ^ 4 := by
      have h1 := pow_le_pow_left₀ (by positivity) hsMin_lb 4
      rw [mul_pow, ← Real.rpow_natCast (b ^ ((1 : ℝ) / 2)) 4, ← Real.rpow_mul hb_pos.le] at h1
      norm_num at h1; exact h1
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ R l * (4 * 210000000)) (by positivity) hs4
    have hrew : R l * (4 * (210000000 / (sMin : ℝ) ^ 4)) = R l * (4 * 210000000) / (sMin : ℝ) ^ 4 := by ring
    rw [hrew]
    refine hdiv.trans ?_
    rw [hR_eq]
    have hsimp : ρ * b ^ 2 * (4 * 210000000) / (cMin ^ 4 * b ^ 2) = (840000000 / cMin ^ 4) * ρ := by
      field_simp [hb_pos.ne', hcMin_pos.ne']; try ring
    rw [hsimp]; exact mul_le_mul_of_nonneg_left hρ_le (by positivity)
  have hg5 : R l * (4 * (200000 / ((sMin : ℝ) ^ 8 * Real.sqrt d))) ≤
      (800000 / (cMin ^ 8 * Real.sqrt C_d)) * γ := by
    have hs8 : cMin ^ 8 * b ^ (4 : ℝ) ≤ (sMin : ℝ) ^ 8 := by
      have h1 := pow_le_pow_left₀ (by positivity) hsMin_lb 8
      rw [mul_pow, ← Real.rpow_natCast (b ^ ((1 : ℝ) / 2)) 8, ← Real.rpow_mul hb_pos.le] at h1
      norm_num at h1; exact_mod_cast h1
    have hden : cMin ^ 8 * Real.sqrt C_d * b ^ ((11 : ℝ) / 4) ≤ (sMin : ℝ) ^ 8 * Real.sqrt d := by
      rw [hsqrt_d]
      have h1 := mul_le_mul_of_nonneg_right hs8 (by positivity : 0 ≤ Real.sqrt C_d * b ^ (-(5 : ℝ) / 4))
      refine le_trans ?_ h1
      have heq : cMin ^ 8 * b ^ (4 : ℝ) * (Real.sqrt C_d * b ^ (-(5 : ℝ) / 4)) =
          cMin ^ 8 * Real.sqrt C_d * b ^ ((11 : ℝ) / 4) := by
        rw [show cMin ^ 8 * b ^ (4 : ℝ) * (Real.sqrt C_d * b ^ (-(5 : ℝ) / 4)) =
            cMin ^ 8 * Real.sqrt C_d * (b ^ (4 : ℝ) * b ^ (-(5 : ℝ) / 4)) by ring, ← Real.rpow_add hb_pos]
        congr 2; norm_num
      linarith only [heq]
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ R l * (4 * 200000)) (by positivity) hden
    have hrew : R l * (4 * (200000 / ((sMin : ℝ) ^ 8 * Real.sqrt d))) =
        R l * (4 * 200000) / ((sMin : ℝ) ^ 8 * Real.sqrt d) := by ring
    rw [hrew]
    refine hdiv.trans ?_
    rw [hR_eq]
    have hsimp : ρ * b ^ 2 * (4 * 200000) / (cMin ^ 8 * Real.sqrt C_d * b ^ ((11 : ℝ) / 4)) =
        (800000 / (cMin ^ 8 * Real.sqrt C_d)) * ρ * b ^ (-(3 : ℝ) / 4) := by
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hb_pos.le,
        show ρ * b ^ 2 * (4 * 200000) * ((cMin ^ 8 * Real.sqrt C_d)⁻¹ * b ^ (-((11 : ℝ) / 4))) =
          (800000 / (cMin ^ 8 * Real.sqrt C_d)) * ρ * (b ^ (2 : ℝ) * b ^ (-((11 : ℝ) / 4))) by
            rw [← Real.rpow_natCast b 2]; norm_num; ring,
        ← Real.rpow_add hb_pos]
      congr 2; norm_num
    rw [hsimp]
    have hb34 : b ^ (-(3 : ℝ) / 4) ≤ 1 := hb_rpow_le1 (by norm_num)
    calc _ ≤ (800000 / (cMin ^ 8 * Real.sqrt C_d)) * ρ * 1 := mul_le_mul_of_nonneg_left hb34 (by positivity)
      _ ≤ (800000 / (cMin ^ 8 * Real.sqrt C_d)) * γ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hρ_le (by positivity)
  have hg6 : R l * (4 * (50000 / ((sMin : ℝ) ^ 9 * d))) ≤ (200000 / (cMin ^ 9 * C_d)) * γ := by
    have hs9 : cMin ^ 9 * b ^ ((9 : ℝ) / 2) ≤ (sMin : ℝ) ^ 9 := by
      have h1 := pow_le_pow_left₀ (by positivity) hsMin_lb 9
      rw [mul_pow, ← Real.rpow_natCast (b ^ ((1 : ℝ) / 2)) 9, ← Real.rpow_mul hb_pos.le] at h1
      norm_num at h1; exact h1
    have hden : cMin ^ 9 * C_d * b ^ 2 ≤ (sMin : ℝ) ^ 9 * d := by
      have h1 := mul_le_mul_of_nonneg_right hs9 hd_pos.le
      refine le_trans ?_ h1
      rw [hd_eq]
      have heq : cMin ^ 9 * b ^ ((9 : ℝ) / 2) * (C_d * b ^ (-(5 : ℝ) / 2)) = cMin ^ 9 * C_d * b ^ 2 := by
        rw [show cMin ^ 9 * b ^ ((9 : ℝ) / 2) * (C_d * b ^ (-(5 : ℝ) / 2)) =
            cMin ^ 9 * C_d * (b ^ ((9 : ℝ) / 2) * b ^ (-(5 : ℝ) / 2)) by ring, ← Real.rpow_add hb_pos]
        norm_num
      linarith only [heq]
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ R l * (4 * 50000)) (by positivity) hden
    have hrew : R l * (4 * (50000 / ((sMin : ℝ) ^ 9 * d))) = R l * (4 * 50000) / ((sMin : ℝ) ^ 9 * d) := by ring
    rw [hrew]
    refine hdiv.trans ?_
    rw [hR_eq]
    have hsimp : ρ * b ^ 2 * (4 * 50000) / (cMin ^ 9 * C_d * b ^ 2) = (200000 / (cMin ^ 9 * C_d)) * ρ := by
      field_simp [hb_pos.ne', hcMin_pos.ne', hCd_pos.ne']; try ring
    rw [hsimp]; exact mul_le_mul_of_nonneg_left hρ_le (by positivity)
  have hdist : R l * (30000000 * (sMin : ℝ) * d +
      4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt ((10 * b * R l +
            3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ)) / (b * (V l : ℝ))) +
        252000000000000 * Real.sqrt (d / b) / Real.sqrt (sMin : ℝ) +
        210000000 / (sMin : ℝ) ^ 4 +
        200000 / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
        50000 / ((sMin : ℝ) ^ 9 * d))) =
      R l * (30000000 * (sMin : ℝ) * d) +
      R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt ((10 * b * R l +
          3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ)) / (b * (V l : ℝ))))) +
      R l * (4 * (252000000000000 * Real.sqrt (d / b) / Real.sqrt (sMin : ℝ))) +
      R l * (4 * (210000000 / (sMin : ℝ) ^ 4)) +
      R l * (4 * (200000 / ((sMin : ℝ) ^ 8 * Real.sqrt d))) +
      R l * (4 * (50000 / ((sMin : ℝ) ^ 9 * d))) := by ring
  linarith only [hdist, hg1, hg2, hg3, hg4, hg5, hg6]

private lemma caseB_Q_dm_ds_bound {sMin s0 : ℕ} {b d C_d cMin γ : ℝ}
    (hb_ge1 : 1 ≤ b) (hCd_pos : 0 < C_d) (hcMin_pos : 0 < cMin)
    (hd_eq : d = C_d * b ^ (-(5 : ℝ) / 2))
    (hsMin_lb : cMin * b ^ ((1 : ℝ) / 2) ≤ (sMin : ℝ))
    (hs0_lb : (1 / 2 : ℝ) * b ^ ((9 : ℝ) / 8) ≤ (s0 : ℝ))
    (hs0_sqrtd : (s0 : ℝ) * Real.sqrt d ≤ Real.sqrt C_d * b ^ (-(1 : ℝ) / 8))
    (hb_inv8 : b ^ (-(1 : ℝ) / 8) ≤ γ) :
    Real.sqrt (90000000000 * (s0 : ℝ) ^ 2 * d) ≤ (300000 * Real.sqrt C_d) * γ ∧
    1088 / ((sMin : ℝ) ^ 8 * d) ≤ (1088 / (cMin ^ 8 * C_d)) * γ ∧
    1 / ((s0 : ℝ) ^ 8 * d) ≤ (256 / C_d) * γ := by
  have hb_pos : 0 < b := by linarith only [hb_ge1]
  have hd_pos : 0 < d := by rw [hd_eq]; positivity
  refine ⟨?_, ?_, ?_⟩
  · have heq : Real.sqrt (90000000000 * (s0 : ℝ) ^ 2 * d) = 300000 * ((s0 : ℝ) * Real.sqrt d) := by
      rw [show 90000000000 * (s0 : ℝ) ^ 2 * d = (300000 * (s0 : ℝ)) ^ 2 * d by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), mul_assoc]
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_left (hs0_sqrtd.trans (mul_le_mul_of_nonneg_left hb_inv8 (Real.sqrt_nonneg C_d)))
      (by norm_num : (0 : ℝ) ≤ 300000)
    linarith only [h1]
  · have hs8 : cMin ^ 8 * b ^ (4 : ℝ) ≤ (sMin : ℝ) ^ 8 := by
      have h1 := pow_le_pow_left₀ (by positivity) hsMin_lb 8
      rw [mul_pow, ← Real.rpow_natCast (b ^ ((1 : ℝ) / 2)) 8, ← Real.rpow_mul hb_pos.le] at h1
      norm_num at h1; exact_mod_cast h1
    have hden : cMin ^ 8 * C_d * b ^ ((3 : ℝ) / 2) ≤ (sMin : ℝ) ^ 8 * d := by
      have h1 := mul_le_mul_of_nonneg_right hs8 hd_pos.le
      refine le_trans ?_ h1
      rw [hd_eq]
      have heq : cMin ^ 8 * b ^ (4 : ℝ) * (C_d * b ^ (-(5 : ℝ) / 2)) = cMin ^ 8 * C_d * b ^ ((3 : ℝ) / 2) := by
        rw [show cMin ^ 8 * b ^ (4 : ℝ) * (C_d * b ^ (-(5 : ℝ) / 2)) =
            cMin ^ 8 * C_d * (b ^ (4 : ℝ) * b ^ (-(5 : ℝ) / 2)) by ring, ← Real.rpow_add hb_pos]
        congr 2; norm_num
      linarith only [heq]
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1088) (by positivity) hden
    have hsimp : 1088 / (cMin ^ 8 * C_d * b ^ ((3 : ℝ) / 2)) = (1088 / (cMin ^ 8 * C_d)) * b ^ (-(3 : ℝ) / 2) := by
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hb_pos.le, div_eq_mul_inv]; ring
    rw [hsimp] at hdiv
    have hle := rpow_le_rpow_neg8 hb_ge1 (by norm_num : (-(3 : ℝ) / 2) ≤ -(1 : ℝ) / 8)
    exact hdiv.trans (mul_le_mul_of_nonneg_left (hle.trans hb_inv8) (by positivity))
  · have hs8 : (1 / 256 : ℝ) * b ^ (9 : ℝ) ≤ (s0 : ℝ) ^ 8 := by
      have h1 := pow_le_pow_left₀ (by positivity) hs0_lb 8
      rw [mul_pow, ← Real.rpow_natCast (b ^ ((9 : ℝ) / 8)) 8, ← Real.rpow_mul hb_pos.le] at h1
      norm_num at h1; exact_mod_cast h1
    have hden : (C_d / 256) * b ^ ((13 : ℝ) / 2) ≤ (s0 : ℝ) ^ 8 * d := by
      have h1 := mul_le_mul_of_nonneg_right hs8 hd_pos.le
      refine le_trans ?_ h1
      rw [hd_eq]
      have heq : (1 / 256 : ℝ) * b ^ (9 : ℝ) * (C_d * b ^ (-(5 : ℝ) / 2)) = (C_d / 256) * b ^ ((13 : ℝ) / 2) := by
        rw [show (1 / 256 : ℝ) * b ^ (9 : ℝ) * (C_d * b ^ (-(5 : ℝ) / 2)) =
            (C_d / 256) * (b ^ (9 : ℝ) * b ^ (-(5 : ℝ) / 2)) by ring, ← Real.rpow_add hb_pos]
        congr 2; norm_num
      linarith only [heq]
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity) hden
    have hsimp : 1 / ((C_d / 256) * b ^ ((13 : ℝ) / 2)) = (256 / C_d) * b ^ (-(13 : ℝ) / 2) := by
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hb_pos.le]; field_simp [hCd_pos.ne']; try ring
    rw [hsimp] at hdiv
    have hle := rpow_le_rpow_neg8 hb_ge1 (by norm_num : (-(13 : ℝ) / 2) ≤ -(1 : ℝ) / 8)
    exact hdiv.trans (mul_le_mul_of_nonneg_left (hle.trans hb_inv8) (by positivity))

lemma caseB_params_eventually
    {β : ℕ → ℝ} (hβpos : ∀ l, 0 < β l)
    (hβ_top : Filter.Tendsto β Filter.atTop Filter.atTop)
    (hβ_sqrt : Filter.Tendsto (fun l => β l / Real.sqrt (R l)) Filter.atTop Filter.atTop)
    {M_hi : ℝ} (hMhi : 0 < M_hi)
    (K_rig K_lb : ℕ) {η_tol : ℝ} (hη_tol : 0 < η_tol) :
    let C_d : ℝ := 2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * FerroThermalTraceUniformBound.ferroC +
      20 * M_hi ^ ((5 : ℝ) / 2) + 1
    let d_fn : ℕ → ℝ := fun l => C_d * (β l) ^ (-(5 : ℝ) / 2)
    let sMin_fn : ℕ → ℕ := fun l => Nat.ceil ((16 / d_fn l) ^ ((1 : ℝ) / 5))
    let s0_fn : ℕ → ℕ := fun l => Nat.floor ((β l) ^ ((9 : ℝ) / 8))
    ∃ N : ℕ, ∀ l ≥ N, β l < M_hi * R l ^ ((4 : ℝ) / 5) →
      9 ≤ l ∧ 2 ≤ β l ∧ 0 < d_fn l ∧ 1 ≤ sMin_fn l ∧ sMin_fn l ≤ s0_fn l ∧
      8 * s0_fn l ≤ l + 3 ∧ (s0_fn l : ℝ) * Real.sqrt (d_fn l) ≤ 1 ∧
      16 ≤ (sMin_fn l : ℝ) ^ 5 * d_fn l ∧ 4 * K_rig ≤ l + 3 ∧ 4 * K_lb ≤ l + 3 ∧
      20 / R l ^ 2 + (2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * FerroThermalTraceUniformBound.ferroC) *
        (β l) ^ (-(5 : ℝ) / 2) ≤ d_fn l ∧
      (let M0 := M_of (d_fn l) (s0_fn l)
       let D0_bd := 10 * β l * R l + 3 * ((V l : ℝ) / (s0_fn l : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)
       let D_meas := (3 * ((V l : ℝ) / (s0_fn l : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ) +
         108 * β l * (V l : ℝ) / ((s0_fn l : ℝ) ^ 10 * d_fn l)) / (β l * R l)
       let G_err := R l * (30000000 * (sMin_fn l : ℝ) * d_fn l +
         4 * (7000000 * (s0_fn l : ℝ) * Real.sqrt (d_fn l) * Real.sqrt (D0_bd / (β l * (V l : ℝ))) +
           252000000000000 * Real.sqrt (d_fn l / β l) / Real.sqrt (sMin_fn l : ℝ) +
           210000000 / (sMin_fn l : ℝ) ^ 4 +
           200000 / ((sMin_fn l : ℝ) ^ 8 * Real.sqrt (d_fn l)) +
           50000 / ((sMin_fn l : ℝ) ^ 9 * d_fn l)))
       let Q_bd := 90000000000 * (s0_fn l : ℝ) ^ 2 * d_fn l
       let δ_m := 1088 / ((sMin_fn l : ℝ) ^ 8 * d_fn l)
       let δ_s := 1 / ((s0_fn l : ℝ) ^ 8 * d_fn l)
       1 / R l ≤ η_tol ∧ D_meas ≤ η_tol ∧ G_err ≤ η_tol ∧ Real.sqrt Q_bd ≤ η_tol ∧
         δ_m ≤ η_tol ∧ δ_s ≤ η_tol ∧
         Real.log ((V l : ℝ) + 1) / (β l * R l) ≤ η_tol ∧ 1 / (β l * R l) ≤ η_tol) := by
  intro C_d d_fn sMin_fn s0_fn
  have hfc : 0 < FerroThermalTraceUniformBound.ferroC := FerroThermalTraceUniformBound.ferroC_pos
  have hCd_ge1 : 1 ≤ C_d := by
    dsimp only [C_d]
    have h1 : 0 ≤ 2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * FerroThermalTraceUniformBound.ferroC := by positivity
    have h2 : 0 ≤ 20 * M_hi ^ ((5 : ℝ) / 2) := by positivity
    linarith only [h1, h2]
  have hCd_pos : 0 < C_d := by linarith only [hCd_ge1]
  set cMin : ℝ := (16 / C_d) ^ ((1 : ℝ) / 5)
  have hcMin_pos : 0 < cMin := Real.rpow_pos_of_pos (by positivity) _
  set cLog : ℝ := 16 / Real.sqrt C_d + 9
  have hcLog_pos : 0 < cLog := by dsimp only [cLog]; positivity
  set C_D : ℝ := 24 * cLog + 108 * 1024 / C_d
  set C_G : ℝ := 60000000 * cMin * C_d + 28000000 * Real.sqrt 10 * Real.sqrt C_d +
    28000000 * Real.sqrt C_d * Real.sqrt (24 * cLog) +
    1008000000000000 * Real.sqrt C_d / Real.sqrt cMin +
    840000000 / cMin ^ 4 + 800000 / (cMin ^ 8 * Real.sqrt C_d) + 200000 / (cMin ^ 9 * C_d)
  set C_Q : ℝ := 300000 * Real.sqrt C_d
  set C_dm : ℝ := 1088 / (cMin ^ 8 * C_d)
  set C_ds : ℝ := 256 / C_d
  set C_big : ℝ := 1 + C_D + C_G + C_Q + C_dm + C_ds + Real.sqrt C_d + 4 * cMin + 1 / cMin + 10
  have hCD_nn : 0 ≤ C_D := by dsimp only [C_D]; positivity
  have hCG_nn : 0 ≤ C_G := by dsimp only [C_G]; positivity
  have hCQ_nn : 0 ≤ C_Q := by dsimp only [C_Q]; positivity
  have hCdm_nn : 0 ≤ C_dm := by dsimp only [C_dm]; positivity
  have hCds_nn : 0 ≤ C_ds := by dsimp only [C_ds]; positivity
  have hCbig_ge1 : 1 ≤ C_big := by
    dsimp only [C_big]
    have h1 : 0 ≤ Real.sqrt C_d + 4 * cMin + 1 / cMin := by positivity
    linarith only [hCD_nn, hCG_nn, hCQ_nn, hCdm_nn, hCds_nn, h1]
  have hCbig_pos : 0 < C_big := by linarith only [hCbig_ge1]
  set γ : ℝ := min (1 / (10 * C_big)) (η_tol / (10 * C_big))
  have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  have hγ_l : γ ≤ 1 / (10 * C_big) := min_le_left _ _
  have hγ_r : γ ≤ η_tol / (10 * C_big) := min_le_right _ _
  have hCbig_γ_1 : C_big * γ ≤ 1 / 10 :=
    (mul_le_mul_of_nonneg_left hγ_l hCbig_pos.le).trans_eq (by field_simp [hCbig_pos.ne'])
  have hCbig_γ_tol : C_big * γ ≤ η_tol / 10 :=
    (mul_le_mul_of_nonneg_left hγ_r hCbig_pos.le).trans_eq (by field_simp [hCbig_pos.ne'])
  have hγ_le1 : γ ≤ 1 := by nlinarith only [hCbig_γ_1, hCbig_ge1, hγ_pos]
  have hγ_le_tol : γ ≤ η_tol := by nlinarith only [hCbig_γ_tol, hCbig_ge1, hγ_pos, hη_tol]
  have hβ_ev := (Filter.tendsto_atTop.mp hβ_top) (max 16 ((1 / γ) ^ 8))
  have hρ_ev := (Metric.tendsto_atTop.mp (R_div_beta_sq_tendsto_zero hβ_sqrt)) γ hγ_pos
  have hR_ev := (Metric.tendsto_atTop.mp inv_R_tendsto_zero) γ hγ_pos
  rcases Filter.eventually_atTop.mp hβ_ev with ⟨N1, hN1⟩
  rcases hρ_ev with ⟨N2, hN2⟩
  rcases hR_ev with ⟨N3, hN3⟩
  let N4 : ℕ := max 9 (max (4 * K_rig) (max (4 * K_lb) (Nat.ceil ((8 * M_hi ^ ((9 : ℝ) / 8)) ^ 10))))
  let N5 : ℕ := Nat.ceil ((8 / η_tol) ^ 2)
  refine ⟨max N1 (max N2 (max N3 (max N4 N5))), fun l hl hcaseB => ?_⟩
  have hl1 : N1 ≤ l := le_trans (le_max_left _ _) hl
  have hl2 : N2 ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hl
  have hl3 : N3 ≤ l := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hl
  have hl4 : N4 ≤ l := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hl
  have hl5 : N5 ≤ l := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hl
  set b : ℝ := β l
  set d : ℝ := d_fn l
  set sMin : ℕ := sMin_fn l
  set s0 : ℕ := s0_fn l
  set ρ : ℝ := R l / b ^ 2
  have hd_eq : d = C_d * b ^ (-(5 : ℝ) / 2) := rfl
  have hRpos : 0 < R l := R_pos l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hb_ge16 : 16 ≤ b := le_trans (le_max_left _ _) (hN1 l hl1)
  have hb_ge2 : 2 ≤ b := by linarith only [hb_ge16]
  have hb_ge1 : 1 ≤ b := by linarith only [hb_ge16]
  have hb_pos : 0 < b := hβpos l
  have hb_inv8 : b ^ (-(1 : ℝ) / 8) ≤ γ := by
    have hb_ge : (1 / γ) ^ 8 ≤ b := le_trans (le_max_right _ _) (hN1 l hl1)
    have hpow : (1 / γ) ≤ b ^ ((1 : ℝ) / 8) := by
      have h1 := Real.rpow_le_rpow (by positivity) hb_ge (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast (1 / γ) 8, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1; rwa [one_div]
    rw [show (-(1 : ℝ) / 8) = -((1 : ℝ) / 8) by ring, Real.rpow_neg hb_pos.le,
      inv_le_comm₀ (Real.rpow_pos_of_pos hb_pos _) hγ_pos, ← one_div]
    exact hpow
  have hρ_le : ρ ≤ γ := by
    have h := hN2 l hl2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hRpos.le (sq_nonneg b))] at h
    exact h.le
  have hρ_nn : 0 ≤ ρ := div_nonneg hRpos.le (sq_nonneg b)
  have hρ_le1 : ρ ≤ 1 := hρ_le.trans hγ_le1
  have hRinv_le : 1 / R l ≤ γ := by
    have h := hN3 l hl3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le
  have hd_pos : 0 < d := by rw [hd_eq]; positivity
  have h9l : 9 ≤ l := le_trans (le_max_left _ _) hl4
  have h4Krig : 4 * K_rig ≤ l + 3 := by
    have : 4 * K_rig ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hl4; omega
  have h4Klb : 4 * K_lb ≤ l + 3 := by
    have : 4 * K_lb ≤ l := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hl4; omega
  have hsqrt_d : Real.sqrt d = Real.sqrt C_d * b ^ (-(5 : ℝ) / 4) := by
    rw [hd_eq, Real.sqrt_mul hCd_pos.le, Real.sqrt_eq_rpow (b ^ (-(5 : ℝ) / 2)), ← Real.rpow_mul hb_pos.le]
    congr 2; norm_num
  have h16d_eq : (16 / d) ^ ((1 : ℝ) / 5) = cMin * b ^ ((1 : ℝ) / 2) := by
    rw [hd_eq]
    dsimp only [cMin]
    have heq : 16 / (C_d * b ^ (-(5 : ℝ) / 2)) = (16 / C_d) * b ^ ((5 : ℝ) / 2) := by
      rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.rpow_neg hb_pos.le]; ring_nf
    rw [heq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hb_pos.le _), ← Real.rpow_mul hb_pos.le]
    congr 2; norm_num
  have hsMin_lb : cMin * b ^ ((1 : ℝ) / 2) ≤ (sMin : ℝ) := by
    dsimp only [sMin, sMin_fn]; rw [← h16d_eq]; exact Nat.le_ceil _
  have hsMin_1 : 1 ≤ sMin := by
    have hpos : (0 : ℝ) < (16 / d) ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos (by positivity) _
    have h1 : 0 < sMin := Nat.ceil_pos.mpr hpos
    omega
  have hterm_le_Cbig : ∀ {x : ℝ}, x ≤ C_big → x * γ ≤ 1 / 10 ∧ x * γ ≤ η_tol / 10 := fun hx =>
    ⟨(mul_le_mul_of_nonneg_right hx hγ_pos.le).trans hCbig_γ_1,
     (mul_le_mul_of_nonneg_right hx hγ_pos.le).trans hCbig_γ_tol⟩
  have h1_cMin_le : 1 / cMin ≤ C_big := by
    dsimp only [C_big]
    have h1 : 0 ≤ Real.sqrt C_d + 4 * cMin := by positivity
    linarith only [hCD_nn, hCG_nn, hCQ_nn, hCdm_nn, hCds_nn, h1]
  have hsMin_ge1_real : 1 ≤ cMin * b ^ ((1 : ℝ) / 2) := by
    have h1 : (1 / cMin) * b ^ (-(1 : ℝ) / 2) ≤ 1 := by
      have hle := rpow_le_rpow_neg8 hb_ge1 (by norm_num : (-(1 : ℝ) / 2) ≤ -(1 : ℝ) / 8)
      have h2 := mul_le_mul_of_nonneg_left (hle.trans hb_inv8) (by positivity : 0 ≤ 1 / cMin)
      have h3 := (hterm_le_Cbig h1_cMin_le).1
      linarith only [h2, h3]
    have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos hcMin_pos (Real.rpow_pos_of_pos hb_pos ((1 : ℝ) / 2))).le
    have hlhs : cMin * b ^ ((1 : ℝ) / 2) * (1 / cMin * b ^ (-(1 : ℝ) / 2)) = 1 := by
      rw [show cMin * b ^ ((1 : ℝ) / 2) * (1 / cMin * b ^ (-(1 : ℝ) / 2)) =
          (cMin * (1 / cMin)) * (b ^ ((1 : ℝ) / 2) * b ^ (-(1 : ℝ) / 2)) by ring,
        mul_one_div_cancel hcMin_pos.ne', ← Real.rpow_add hb_pos]
      norm_num
    rw [hlhs, mul_one] at hmul; exact hmul
  have hsMin_ub : (sMin : ℝ) ≤ 2 * cMin * b ^ ((1 : ℝ) / 2) := by
    have hlt : (sMin : ℝ) < (16 / d) ^ ((1 : ℝ) / 5) + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [h16d_eq] at hlt
    linarith only [hlt, hsMin_ge1_real]
  have hs0_ub : (s0 : ℝ) ≤ b ^ ((9 : ℝ) / 8) := Nat.floor_le (by positivity)
  have hs0_lb : (1 / 2 : ℝ) * b ^ ((9 : ℝ) / 8) ≤ (s0 : ℝ) := by
    have hlt : b ^ ((9 : ℝ) / 8) - 1 < (s0 : ℝ) := Nat.sub_one_lt_floor _
    have h2le : 2 ≤ b ^ ((9 : ℝ) / 8) := by
      have h1 : b ≤ b ^ ((9 : ℝ) / 8) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hb_ge1 (by norm_num : (1 : ℝ) ≤ 9 / 8)
      linarith only [hb_ge2, h1]
    linarith only [hlt, h2le]
  have hs0_pos : (0 : ℝ) < (s0 : ℝ) := lt_of_lt_of_le (by positivity) hs0_lb
  have hsMin_le_s0 : sMin ≤ s0 := by
    have h4c_le : 4 * cMin ≤ C_big := by
      dsimp only [C_big]
      have h1 : 0 ≤ Real.sqrt C_d + 1 / cMin := by positivity
      linarith only [hCD_nn, hCG_nn, hCQ_nn, hCdm_nn, hCds_nn, h1]
    have h1 : 4 * cMin * b ^ (-(5 : ℝ) / 8) ≤ 1 := by
      have hle := rpow_le_rpow_neg8 hb_ge1 (by norm_num : (-(5 : ℝ) / 8) ≤ -(1 : ℝ) / 8)
      have h2 := mul_le_mul_of_nonneg_left (hle.trans hb_inv8) (by positivity : 0 ≤ 4 * cMin)
      have h3 := (hterm_le_Cbig h4c_le).1
      linarith only [h2, h3]
    have hreal : (sMin : ℝ) ≤ (s0 : ℝ) := by
      refine hsMin_ub.trans (le_trans ?_ hs0_lb)
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 2 : ℝ) * b ^ ((9 : ℝ) / 8))
      rw [mul_one] at hmul
      refine le_trans ?_ hmul
      have heq : (1 / 2 : ℝ) * b ^ ((9 : ℝ) / 8) * (4 * cMin * b ^ (-(5 : ℝ) / 8)) =
          2 * cMin * b ^ ((1 : ℝ) / 2) := by
        rw [show (1 / 2 : ℝ) * b ^ ((9 : ℝ) / 8) * (4 * cMin * b ^ (-(5 : ℝ) / 8)) =
            2 * cMin * (b ^ ((9 : ℝ) / 8) * b ^ (-(5 : ℝ) / 8)) by ring,
          ← Real.rpow_add hb_pos]
        congr 2; norm_num
      linarith only [heq]
    exact_mod_cast hreal
  have h8s0 : 8 * s0 ≤ l + 3 := by
    have hceil : (8 * M_hi ^ ((9 : ℝ) / 8)) ^ 10 ≤ R l := by
      have h1 : Nat.ceil ((8 * M_hi ^ ((9 : ℝ) / 8)) ^ 10) ≤ l :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hl4
      have h2 : (Nat.ceil ((8 * M_hi ^ ((9 : ℝ) / 8)) ^ 10) : ℝ) ≤ (l : ℝ) := by exact_mod_cast h1
      have h3 : (8 * M_hi ^ ((9 : ℝ) / 8)) ^ 10 ≤ (Nat.ceil ((8 * M_hi ^ ((9 : ℝ) / 8)) ^ 10) : ℝ) :=
        Nat.le_ceil _
      unfold R; linarith only [h2, h3]
    have hR10 : 8 * M_hi ^ ((9 : ℝ) / 8) ≤ R l ^ ((1 : ℝ) / 10) := by
      have h1 := Real.rpow_le_rpow (by positivity) hceil (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_natCast (8 * M_hi ^ ((9 : ℝ) / 8)) 10, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1; exact h1
    have hreal : (8 * (s0 : ℝ)) ≤ R l := by
      have hb98 : b ^ ((9 : ℝ) / 8) ≤ M_hi ^ ((9 : ℝ) / 8) * R l ^ ((9 : ℝ) / 10) := by
        have h1 := Real.rpow_le_rpow hb_pos.le hcaseB.le (by norm_num : (0 : ℝ) ≤ 9 / 8)
        rw [Real.mul_rpow hMhi.le (Real.rpow_nonneg hRpos.le _), ← Real.rpow_mul hRpos.le] at h1
        exact h1.trans_eq (by congr 2; norm_num)
      calc 8 * (s0 : ℝ) ≤ 8 * b ^ ((9 : ℝ) / 8) := mul_le_mul_of_nonneg_left hs0_ub (by norm_num)
        _ ≤ (8 * M_hi ^ ((9 : ℝ) / 8)) * R l ^ ((9 : ℝ) / 10) := by
            have := mul_le_mul_of_nonneg_left hb98 (by norm_num : (0 : ℝ) ≤ 8)
            linarith only [this]
        _ ≤ R l ^ ((1 : ℝ) / 10) * R l ^ ((9 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_right hR10 (Real.rpow_nonneg hRpos.le _)
        _ = R l := by rw [← Real.rpow_add hRpos]; norm_num
    have hnat : ((8 * s0 : ℕ) : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by
      push_cast; unfold R at hreal; exact hreal
    exact_mod_cast hnat
  have hs0_sqrtd : (s0 : ℝ) * Real.sqrt d ≤ Real.sqrt C_d * b ^ (-(1 : ℝ) / 8) := by
    rw [hsqrt_d]
    have h1 := mul_le_mul_of_nonneg_right hs0_ub (by positivity : 0 ≤ Real.sqrt C_d * b ^ (-(5 : ℝ) / 4))
    refine h1.trans_eq ?_
    rw [show b ^ ((9 : ℝ) / 8) * (Real.sqrt C_d * b ^ (-(5 : ℝ) / 4)) =
        Real.sqrt C_d * (b ^ ((9 : ℝ) / 8) * b ^ (-(5 : ℝ) / 4)) by ring, ← Real.rpow_add hb_pos]
    congr 2; norm_num
  have hs0_sqrtd_le1 : (s0 : ℝ) * Real.sqrt d ≤ 1 := by
    have hsc_le : Real.sqrt C_d ≤ C_big := by
      dsimp only [C_big]
      have h1 : 0 ≤ 4 * cMin + 1 / cMin := by positivity
      linarith only [hCD_nn, hCG_nn, hCQ_nn, hCdm_nn, hCds_nn, h1]
    have h1 := hs0_sqrtd.trans (mul_le_mul_of_nonneg_left hb_inv8 (Real.sqrt_nonneg C_d))
    have h2 := (hterm_le_Cbig hsc_le).1
    linarith only [h1, h2]
  have hsMin5_d : 16 ≤ (sMin : ℝ) ^ 5 * d := by
    have h1 : (cMin * b ^ ((1 : ℝ) / 2)) ^ 5 ≤ (sMin : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hsMin_lb 5
    have h2 := mul_le_mul_of_nonneg_right h1 hd_pos.le
    refine le_trans ?_ h2
    have heq : (cMin * b ^ ((1 : ℝ) / 2)) ^ 5 * d = 16 := by
      rw [hd_eq]
      dsimp only [cMin]
      rw [mul_pow, ← Real.rpow_natCast ((16 / C_d) ^ ((1 : ℝ) / 5)) 5,
        ← Real.rpow_natCast (b ^ ((1 : ℝ) / 2)) 5,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hb_pos.le,
        show (1 : ℝ) / 5 * (5 : ℕ) = 1 by norm_num, Real.rpow_one,
        show (1 : ℝ) / 2 * (5 : ℕ) = (5 : ℝ) / 2 by norm_num,
        show 16 / C_d * b ^ ((5 : ℝ) / 2) * (C_d * b ^ (-(5 : ℝ) / 2)) =
          (16 / C_d * C_d) * (b ^ ((5 : ℝ) / 2) * b ^ (-(5 : ℝ) / 2)) by ring,
        div_mul_cancel₀ _ hCd_pos.ne', ← Real.rpow_add hb_pos]
      norm_num
    linarith only [heq]
  have hd_ge_init : 20 / R l ^ 2 + (2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * FerroThermalTraceUniformBound.ferroC) *
      b ^ (-(5 : ℝ) / 2) ≤ d := by
    have hb52 : b ^ ((5 : ℝ) / 2) ≤ M_hi ^ ((5 : ℝ) / 2) * R l ^ 2 := by
      have h1 := Real.rpow_le_rpow hb_pos.le hcaseB.le (by norm_num : (0 : ℝ) ≤ 5 / 2)
      rw [Real.mul_rpow hMhi.le (Real.rpow_nonneg hRpos.le _), ← Real.rpow_mul hRpos.le] at h1
      norm_num at h1; exact h1
    have h20 : 20 / R l ^ 2 ≤ 20 * M_hi ^ ((5 : ℝ) / 2) * b ^ (-(5 : ℝ) / 2) := by
      rw [div_le_iff₀ (pow_pos hRpos 2)]
      have hmul := mul_le_mul_of_nonneg_left hb52 (mul_pos (by norm_num : (0 : ℝ) < 20)
        (Real.rpow_pos_of_pos hb_pos (-(5 : ℝ) / 2))).le
      have hlhs : 20 * b ^ (-(5 : ℝ) / 2) * b ^ ((5 : ℝ) / 2) = 20 := by
        rw [mul_assoc, ← Real.rpow_add hb_pos]; norm_num
      rw [hlhs] at hmul
      linarith only [hmul]
    rw [hd_eq]; dsimp only [C_d]
    have hnn : 0 ≤ b ^ (-(5 : ℝ) / 2) := Real.rpow_nonneg hb_pos.le _
    linarith only [h20, hnn]
  have hlogM0 : Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) ≤ cLog * b ^ ((1 : ℝ) / 8) := by
    have hpos_arg : (0 : ℝ) < ((8 * M_of d s0 + 1 : ℕ) : ℝ) := by positivity
    have hlog_le : Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) ≤ ((8 * M_of d s0 + 1 : ℕ) : ℝ) := by
      linarith only [Real.log_le_sub_one_of_pos hpos_arg]
    have hM0_ub : (M_of d s0 : ℝ) ≤ ((s0 : ℝ) * Real.sqrt d)⁻¹ + 1 := by
      unfold M_of; exact (Nat.ceil_lt_add_one (by positivity)).le
    have hinv_ub : ((s0 : ℝ) * Real.sqrt d)⁻¹ ≤ (2 / Real.sqrt C_d) * b ^ ((1 : ℝ) / 8) := by
      have hlb : (1 / 2 : ℝ) * Real.sqrt C_d * b ^ (-(1 : ℝ) / 8) ≤ (s0 : ℝ) * Real.sqrt d := by
        rw [hsqrt_d]
        have h1 := mul_le_mul_of_nonneg_right hs0_lb (by positivity : 0 ≤ Real.sqrt C_d * b ^ (-(5 : ℝ) / 4))
        refine le_trans ?_ h1
        have heq : (1 / 2 : ℝ) * b ^ ((9 : ℝ) / 8) * (Real.sqrt C_d * b ^ (-(5 : ℝ) / 4)) =
            (1 / 2 : ℝ) * Real.sqrt C_d * b ^ (-(1 : ℝ) / 8) := by
          rw [show (1 / 2 : ℝ) * b ^ ((9 : ℝ) / 8) * (Real.sqrt C_d * b ^ (-(5 : ℝ) / 4)) =
              (1 / 2 : ℝ) * Real.sqrt C_d * (b ^ ((9 : ℝ) / 8) * b ^ (-(5 : ℝ) / 4)) by ring,
            ← Real.rpow_add hb_pos]
          congr 2; norm_num
        linarith only [heq]
      have hinv := inv_anti₀ (by positivity : 0 < (1 / 2 : ℝ) * Real.sqrt C_d * b ^ (-(1 : ℝ) / 8)) hlb
      refine hinv.trans_eq ?_
      rw [mul_inv, mul_inv, ← Real.rpow_neg hb_pos.le,
        show -(-(1 : ℝ) / 8) = (1 : ℝ) / 8 by norm_num,
        show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, div_eq_mul_inv 2 (Real.sqrt C_d)]
    have hb18_ge1 : 1 ≤ b ^ ((1 : ℝ) / 8) := Real.one_le_rpow hb_ge1 (by norm_num)
    refine hlog_le.trans ?_
    push_cast
    dsimp only [cLog]
    have h16 : 16 / Real.sqrt C_d = 8 * (2 / Real.sqrt C_d) := by ring
    nlinarith only [hM0_ub, hinv_ub, hb18_ge1, h16]
  have hR_eq : R l = ρ * b ^ 2 := by dsimp only [ρ]; field_simp [hb_pos.ne']
  have hD_meas_bd : (3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) +
      108 * b * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) / (b * R l) ≤ η_tol := by
    have h1 := caseB_D_meas_bound hb_ge1 hCd_pos hcLog_pos hd_eq hs0_lb hlogM0 hR_eq hρ_nn hρ_le hρ_le1
    have hle : C_D ≤ C_big := by
      dsimp only [C_big]
      have hnn : 0 ≤ Real.sqrt C_d + 4 * cMin + 1 / cMin := by positivity
      linarith only [hCG_nn, hCQ_nn, hCdm_nn, hCds_nn, hnn]
    have h2 := (hterm_le_Cbig hle).2
    dsimp only [C_D] at h2; linarith only [h1, h2, hη_tol]
  have hG_err_bd : R l * (30000000 * (sMin : ℝ) * d +
      4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt ((10 * b * R l +
            3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ)) / (b * (V l : ℝ))) +
        252000000000000 * Real.sqrt (d / b) / Real.sqrt (sMin : ℝ) +
        210000000 / (sMin : ℝ) ^ 4 +
        200000 / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
        50000 / ((sMin : ℝ) ^ 9 * d))) ≤ η_tol := by
    have h1 := caseB_G_err_bound hb_ge1 hCd_pos hcMin_pos hcLog_pos hd_eq hsqrt_d
      hsMin_lb hsMin_ub hs0_lb hs0_sqrtd hlogM0 hR_eq hρ_nn hρ_le hb_inv8
    have hle : C_G ≤ C_big := by
      dsimp only [C_big]
      have hnn : 0 ≤ Real.sqrt C_d + 4 * cMin + 1 / cMin := by positivity
      linarith only [hCD_nn, hCQ_nn, hCdm_nn, hCds_nn, hnn]
    have h2 := (hterm_le_Cbig hle).2
    dsimp only [C_G] at h2; linarith only [h1, h2, hη_tol]
  have hQdd := caseB_Q_dm_ds_bound hb_ge1 hCd_pos hcMin_pos hd_eq hsMin_lb hs0_lb hs0_sqrtd hb_inv8
  have hsqrtQ_bd : Real.sqrt (90000000000 * (s0 : ℝ) ^ 2 * d) ≤ η_tol := by
    have hle : C_Q ≤ C_big := by
      dsimp only [C_big]
      have hnn : 0 ≤ Real.sqrt C_d + 4 * cMin + 1 / cMin := by positivity
      linarith only [hCD_nn, hCG_nn, hCdm_nn, hCds_nn, hnn]
    have h2 := (hterm_le_Cbig hle).2
    dsimp only [C_Q] at h2; linarith only [hQdd.1, h2, hη_tol]
  have hδm_bd : 1088 / ((sMin : ℝ) ^ 8 * d) ≤ η_tol := by
    have hle : C_dm ≤ C_big := by
      dsimp only [C_big]
      have hnn : 0 ≤ Real.sqrt C_d + 4 * cMin + 1 / cMin := by positivity
      linarith only [hCD_nn, hCG_nn, hCQ_nn, hCds_nn, hnn]
    have h2 := (hterm_le_Cbig hle).2
    dsimp only [C_dm] at h2; linarith only [hQdd.2.1, h2, hη_tol]
  have hδs_bd : 1 / ((s0 : ℝ) ^ 8 * d) ≤ η_tol := by
    have hle : C_ds ≤ C_big := by
      dsimp only [C_big]
      have hnn : 0 ≤ Real.sqrt C_d + 4 * cMin + 1 / cMin := by positivity
      linarith only [hCD_nn, hCG_nn, hCQ_nn, hCdm_nn, hnn]
    have h2 := (hterm_le_Cbig hle).2
    dsimp only [C_ds] at h2; linarith only [hQdd.2.2, h2, hη_tol]
  have hlogV_bd : Real.log ((V l : ℝ) + 1) / (b * R l) ≤ η_tol := by
    have hRsq : (8 / η_tol) ^ 2 ≤ R l := by
      have h1 : (N5 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl5
      have h2 : (8 / η_tol) ^ 2 ≤ (N5 : ℝ) := Nat.le_ceil _
      unfold R; linarith only [h1, h2]
    have hsqrt_R : 8 / η_tol ≤ Real.sqrt (R l) := by
      have hsq : (8 / η_tol) ^ 2 ≤ Real.sqrt (R l) ^ 2 := by rw [Real.sq_sqrt hRpos.le]; exact hRsq
      nlinarith only [hsq, show 0 ≤ 8 / η_tol by positivity, Real.sqrt_nonneg (R l)]
    have hlog_nn : 0 ≤ Real.log ((V l : ℝ) + 1) := Real.log_nonneg (by linarith only [hVpos])
    have hR_le_bR : R l ≤ b * R l := by nlinarith only [hb_ge1, hRpos]
    calc Real.log ((V l : ℝ) + 1) / (b * R l)
        ≤ Real.log ((V l : ℝ) + 1) / R l := div_le_div_of_nonneg_left hlog_nn hRpos hR_le_bR
      _ ≤ (8 * Real.sqrt (R l)) / R l := div_le_div_of_nonneg_right (log_V_add_one_le l) hRpos.le
      _ = 8 / Real.sqrt (R l) := by
          have hspos : 0 < Real.sqrt (R l) := Real.sqrt_pos.mpr hRpos
          rw [div_eq_div_iff hRpos.ne' hspos.ne']
          linear_combination 8 * Real.sq_sqrt hRpos.le
      _ ≤ 8 / (8 / η_tol) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_R
      _ = η_tol := by field_simp [hη_tol.ne']
  have hinv_bR : 1 / (b * R l) ≤ η_tol := by
    have h1 : 1 / (b * R l) ≤ 1 / R l :=
      div_le_div_of_nonneg_left zero_le_one hRpos (by nlinarith only [hb_ge1, hRpos])
    exact h1.trans (hRinv_le.trans hγ_le_tol)
  exact ⟨h9l, hb_ge2, hd_pos, hsMin_1, hsMin_le_s0, h8s0, hs0_sqrtd_le1, hsMin5_d,
    h4Krig, h4Klb, hd_ge_init, hRinv_le.trans hγ_le_tol, hD_meas_bd, hG_err_bd,
    hsqrtQ_bd, hδm_bd, hδs_bd, hlogV_bd, hinv_bR⟩

end EntryParams

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
