import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.EntryParams
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.SectorTelescoping

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

section EntryMain

open scoped Classical BigOperators

private lemma caseB_lower_step
    {l p sMin s0 K_lb : ℕ} {βl d ε η_tol : ℝ}
    (hp : 2 * p ≤ V l) (hβ2 : 2 ≤ βl) (hd_pos : 0 < d)
    (hsMin1 : 1 ≤ sMin) (hs0_ge : sMin ≤ s0) (hs0_le : 8 * s0 ≤ l + 3)
    (hs0_d : (s0 : ℝ) * Real.sqrt d ≤ 1) (hsMin5_d : 16 ≤ (sMin : ℝ) ^ 5 * d)
    (hKlb1 : 1 ≤ K_lb) (hKlb_ge : 60000 / ε ≤ (K_lb : ℝ)) (h4Klb : 4 * K_lb ≤ l + 3)
    (hd_init : 20 / R l ^ 2 + (2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * FerroThermalTraceUniformBound.ferroC) *
      βl ^ (-(5 : ℝ) / 2) ≤ d)
    (hε : 0 < ε) (hηtol_pos : 0 < η_tol) (hηtol_half : η_tol ≤ 1 / 2)
    (hClb_tol : (1 + 1000000 + C_lowGrad K_lb + C_lowGrad K_lb ^ 2 + C_lowGrad K_lb ^ 3) * η_tol ≤ ε / 100)
    (hRinv : 1 / R l ≤ η_tol)
    (hDmeas : (3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) +
      108 * βl * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) / (βl * R l) ≤ η_tol)
    (hGerr : R l * (30000000 * (sMin : ℝ) * d +
      4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt ((10 * βl * R l +
            3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ)) / (βl * (V l : ℝ))) +
        252000000000000 * Real.sqrt (d / βl) / Real.sqrt (sMin : ℝ) +
        210000000 / (sMin : ℝ) ^ 4 +
        200000 / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
        50000 / ((sMin : ℝ) ^ 9 * d))) ≤ η_tol)
    (hsqrtQ : Real.sqrt (90000000000 * (s0 : ℝ) ^ 2 * d) ≤ η_tol)
    (hδm : 1088 / ((sMin : ℝ) ^ 8 * d) ≤ η_tol)
    (hδs : 1 / ((s0 : ℝ) ^ 8 * d) ≤ η_tol) :
    Real.pi ^ 2 / 2 * (1 - (1 - 2 * (p : ℝ) / (V l : ℝ)) ^ 2) - ε ≤
      -Real.log (pr l βl p) / (βl * R l) := by
  have hβpos_l : 0 < βl := by linarith only [hβ2]
  have hRpos : 0 < R l := R_pos l
  have hR3 : 3 ≤ R l := R_ge_three l
  have hVR : (V l : ℝ) = R l ^ 3 := V_eq_R_pow l
  have hR2_ge : R l ≤ R l ^ 2 := by nlinarith only [hR3]
  have hVinv_le : 1 / (V l : ℝ) ≤ η_tol := by
    have h1 : R l ≤ (V l : ℝ) := by rw [hVR]; nlinarith only [hR2_ge, hR3]
    exact (div_le_div_of_nonneg_left zero_le_one hRpos h1).trans hRinv
  have hR2inv_le : 1 / R l ^ 2 ≤ η_tol :=
    (div_le_div_of_nonneg_left zero_le_one hRpos hR2_ge).trans hRinv
  have hpi2_le10 : Real.pi ^ 2 ≤ 10 := by
    have h1 := Real.pi_lt_d2; have h2 := Real.pi_pos; nlinarith only [h1, h2]
  have hCKlb_nn : 0 ≤ C_lowGrad K_lb := C_lowGrad_nonneg K_lb
  have hQ_le_tol : 90000000000 * (s0 : ℝ) ^ 2 * d ≤ η_tol := by
    have hsq : (Real.sqrt (90000000000 * (s0 : ℝ) ^ 2 * d)) ^ 2 ≤ η_tol ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrtQ 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    nlinarith only [hsq, hηtol_half, hηtol_pos]
  have hlb := caseB_sector_lower_bound (K := K_lb) hp hβ2 hd_pos hsMin1 hs0_ge hs0_le hs0_d
    hsMin5_d hKlb1 h4Klb hd_init
  dsimp only at hlb
  let M0 := M_of d s0
  let D0_bd := 10 * βl * R l + 3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)
  let D_meas := (3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ) +
    108 * βl * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) / (βl * R l)
  let D_tot := 10 + D_meas
  let G_err := R l * (30000000 * (sMin : ℝ) * d +
    4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt (D0_bd / (βl * (V l : ℝ))) +
      252000000000000 * Real.sqrt (d / βl) / Real.sqrt (sMin : ℝ) +
      210000000 / (sMin : ℝ) ^ 4 +
      200000 / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
      50000 / ((sMin : ℝ) ^ 9 * d)))
  let Q_bd := 90000000000 * (s0 : ℝ) ^ 2 * d
  let δ_m := 1088 / ((sMin : ℝ) ^ 8 * d)
  let δ_s := 1 / ((s0 : ℝ) ^ 8 * d)
  let CK_lb := C_lowGrad K_lb
  let A := Real.pi ^ 2 / 2 * (1 - (1 - 2 * (p : ℝ) / (V l : ℝ)) ^ 2)
  change D_meas ≤ η_tol at hDmeas
  change G_err ≤ η_tol at hGerr
  change Real.sqrt Q_bd ≤ η_tol at hsqrtQ
  change Q_bd ≤ η_tol at hQ_le_tol
  change δ_m ≤ η_tol at hδm
  change δ_s ≤ η_tol at hδs
  have hlogM0_nn : 0 ≤ Real.log ((8 * M0 + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8 * M0 + 1 by omega))
  have hDtot_nn : 0 ≤ D_tot := by dsimp only [D_tot, D_meas]; positivity
  have hDtot_le : Real.sqrt D_tot ≤ 4 := by
    have hsq : Real.sqrt D_tot ^ 2 ≤ 4 ^ 2 := by
      rw [Real.sq_sqrt hDtot_nn]
      dsimp only [D_tot]; linarith only [hDmeas, hηtol_half]
    nlinarith only [hsq, Real.sqrt_nonneg D_tot]
  have hK_term : 24 / (K_lb : ℝ) * (G_err + 14 * Real.sqrt D_tot) ≤ 24 * η_tol + ε / 40 := by
    have hK_ge1 : (1 : ℝ) ≤ (K_lb : ℝ) := by exact_mod_cast hKlb1
    have h1 : 24 / (K_lb : ℝ) * G_err ≤ 24 * η_tol := by
      have ha : 24 / (K_lb : ℝ) ≤ 24 := div_le_self (by norm_num) hK_ge1
      have hGnn : 0 ≤ G_err := by dsimp only [G_err, D0_bd]; positivity
      exact mul_le_mul ha hGerr hGnn (by norm_num)
    have h2 : 24 / (K_lb : ℝ) * (14 * Real.sqrt D_tot) ≤ ε / 40 := by
      have hnum : 24 * (14 * Real.sqrt D_tot) ≤ 1500 := by linarith only [hDtot_le]
      calc 24 / (K_lb : ℝ) * (14 * Real.sqrt D_tot)
          = 24 * (14 * Real.sqrt D_tot) / (K_lb : ℝ) := by ring
        _ ≤ 1500 / (60000 / ε) := div_le_div₀ (by norm_num) hnum (by positivity) hKlb_ge
        _ = ε / 40 := by field_simp [hε.ne']; try ring
    linarith only [h1, h2, show 24 / (K_lb : ℝ) * (G_err + 14 * Real.sqrt D_tot) =
      24 / (K_lb : ℝ) * G_err + 24 / (K_lb : ℝ) * (14 * Real.sqrt D_tot) by ring]
  have hpi_err : Real.pi ^ 2 / 2 * (Real.pi ^ 2 / (3 * R l ^ 2) +
      2 * Q_bd + 4 * δ_m +
      2 / (V l : ℝ) + 12 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m) +
      24 / (K_lb : ℝ) * (G_err + 14 * Real.sqrt D_tot)) ≤ 600000 * η_tol + ε / 8 := by
    have hpi2 : Real.pi ^ 2 / 2 ≤ 5 := by linarith only [hpi2_le10]
    have hpi3 : Real.pi ^ 2 / (3 * R l ^ 2) ≤ 4 * η_tol := by
      have h1 : Real.pi ^ 2 / (3 * R l ^ 2) = (Real.pi ^ 2 / 3) * (1 / R l ^ 2) := by ring
      rw [h1]
      exact mul_le_mul (show Real.pi ^ 2 / 3 ≤ 4 by linarith only [hpi2_le10]) hR2inv_le
        (by positivity) (by norm_num)
    have hinner_nn : 0 ≤ Real.pi ^ 2 / (3 * R l ^ 2) + 2 * Q_bd + 4 * δ_m + 2 / (V l : ℝ) +
        12 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m) +
        24 / (K_lb : ℝ) * (G_err + 14 * Real.sqrt D_tot) := by
      dsimp only [Q_bd, δ_m, δ_s, G_err, D0_bd, D_tot, D_meas]; positivity
    have hinner_ub : Real.pi ^ 2 / (3 * R l ^ 2) + 2 * Q_bd + 4 * δ_m + 2 / (V l : ℝ) +
        12 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m) +
        24 / (K_lb : ℝ) * (G_err + 14 * Real.sqrt D_tot) ≤ 120000 * η_tol + ε / 40 := by
      have h2V : 2 / (V l : ℝ) = 2 * (1 / (V l : ℝ)) := by ring
      have h8V : 8 / (V l : ℝ) = 8 * (1 / (V l : ℝ)) := by ring
      linarith only [hpi3, hQ_le_tol, hδm, hVinv_le, hδs, hsqrtQ, hK_term, h2V, h8V, hηtol_pos]
    have hm := mul_le_mul hpi2 hinner_ub hinner_nn (by norm_num)
    linarith only [hm]
  have hrem_err : D_meas + (CK_lb / 4) * G_err + CK_lb ^ 2 * Real.sqrt Q_bd + CK_lb ^ 3 / (4 * R l) ≤
      (1 + CK_lb + CK_lb ^ 2 + CK_lb ^ 3) * η_tol := by
    have ht1 : (CK_lb / 4) * G_err ≤ CK_lb * η_tol := by
      have h1 := mul_le_mul_of_nonneg_left hGerr (by positivity : 0 ≤ CK_lb / 4)
      nlinarith only [h1, hCKlb_nn, hηtol_pos]
    have ht2 : CK_lb ^ 2 * Real.sqrt Q_bd ≤ CK_lb ^ 2 * η_tol :=
      mul_le_mul_of_nonneg_left hsqrtQ (sq_nonneg CK_lb)
    have ht3 : CK_lb ^ 3 / (4 * R l) ≤ CK_lb ^ 3 * η_tol := by
      have heq : CK_lb ^ 3 / (4 * R l) = (CK_lb ^ 3 / 4) * (1 / R l) := by ring
      rw [heq]
      have h1 := mul_le_mul_of_nonneg_left hRinv (by positivity : 0 ≤ CK_lb ^ 3 / 4)
      nlinarith only [h1, pow_nonneg hCKlb_nn 3, hηtol_pos]
    linarith only [hDmeas, ht1, ht2, ht3]
  have hsum_err : 600000 * η_tol + ε / 8 + (1 + CK_lb + CK_lb ^ 2 + CK_lb ^ 3) * η_tol ≤ ε := by
    have hle_C : (600000 + (1 + CK_lb + CK_lb ^ 2 + CK_lb ^ 3)) * η_tol ≤
        (1 + 1000000 + CK_lb + CK_lb ^ 2 + CK_lb ^ 3) * η_tol :=
      mul_le_mul_of_nonneg_right (by linarith only [hCKlb_nn]) hηtol_pos.le
    change (1 + 1000000 + CK_lb + CK_lb ^ 2 + CK_lb ^ 3) * η_tol ≤ ε / 100 at hClb_tol
    linarith only [hle_C, hClb_tol, hε]
  change A - (Real.pi ^ 2 / 2 * (Real.pi ^ 2 / (3 * R l ^ 2) +
      2 * Q_bd + 4 * δ_m +
      2 / (V l : ℝ) + 12 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m) +
      24 / (K_lb : ℝ) * (G_err + 14 * Real.sqrt D_tot)) +
     D_meas + (CK_lb / 4) * G_err + CK_lb ^ 2 * Real.sqrt Q_bd + CK_lb ^ 3 / (4 * R l)) ≤
    -Real.log (pr l βl p) / (βl * R l) at hlb
  change A - ε ≤ -Real.log (pr l βl p) / (βl * R l)
  linarith only [hlb, hpi_err, hrem_err, hsum_err]

private lemma caseB_upper_step
    {l p sMin s0 : ℕ} {βl d ε δ b_min η_ex δ_b α_cap δ_step η_tol : ℝ}
    (hp : 2 * p ≤ V l) (hβ2 : 2 ≤ βl) (hd_pos : 0 < d)
    (hsMin1 : 1 ≤ sMin) (hs0_ge : sMin ≤ s0) (hs0_le : 8 * s0 ≤ l + 3)
    (hs0_d : (s0 : ℝ) * Real.sqrt d ≤ 1) (hsMin5_d : 16 ≤ (sMin : ℝ) ^ 5 * d)
    (hd_init : 20 / R l ^ 2 + (2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * FerroThermalTraceUniformBound.ferroC) *
      βl ^ (-(5 : ℝ) / 2) ≤ d)
    (hε : 0 < ε) (hδ : 0 < δ) (hr_δ : 1 - 2 * (p : ℝ) / (V l : ℝ) ≤ 1 - δ)
    (hbmin_eq : b_min = Real.sqrt (δ / 2)) (hbmin_pos : 0 < b_min) (hbmin_le1 : b_min ≤ 1)
    (hηex_pos : 0 < η_ex) (hδb_pos : 0 < δ_b)
    (hα_pos : 0 < α_cap) (hα_eps : α_cap ≤ ε / 2) (hα_ex : α_cap ≤ η_ex / 2) (hα_1 : α_cap ≤ 1)
    (hδstep_pos : 0 < δ_step)
    (hδstep_δ : δ_step ≤ δ / 4) (hδstep_b : δ_step ≤ δ_b / 4) (hδstep_ex : δ_step ≤ η_ex / 40)
    (hδstep_small : δ_step ≤ α_cap * (b_min ^ 2 / 4) * b_min ^ 4 / 1200000000000)
    (hηtol_pos : 0 < η_tol) (hηtol_half : η_tol ≤ 1 / 2) (hηtol_δ2 : η_tol ≤ δ_step ^ 2 / 4)
    (hCtel_tol : (15552 / ((b_min ^ 2 / 4) * b_min ^ 2) +
      max 1 (Real.log (1728 / (b_min ^ 2 * (b_min ^ 2 / 4)))) + 1) * η_tol ≤ α_cap / 100)
    (hηpol_le : η_tol ≤ (min (1 / 2) (α_cap / (1000 * (1 + helixCE + helixCS / δ_step ^ 4)))) ^ 4 / 10000)
    (hRinv : 1 / R l ≤ η_tol)
    (hDmeas : (3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ) +
      108 * βl * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) / (βl * R l) ≤ η_tol)
    (hGerr : R l * (30000000 * (sMin : ℝ) * d +
      4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt ((10 * βl * R l +
            3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ)) / (βl * (V l : ℝ))) +
        252000000000000 * Real.sqrt (d / βl) / Real.sqrt (sMin : ℝ) +
        210000000 / (sMin : ℝ) ^ 4 +
        200000 / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
        50000 / ((sMin : ℝ) ^ 9 * d))) ≤ η_tol)
    (hsqrtQ : Real.sqrt (90000000000 * (s0 : ℝ) ^ 2 * d) ≤ η_tol)
    (hδm : 1088 / ((sMin : ℝ) ^ 8 * d) ≤ η_tol)
    (hlogV : Real.log ((V l : ℝ) + 1) / (βl * R l) ≤ η_tol)
    (hinv_bR : 1 / (βl * R l) ≤ η_tol)
    (hW_rig_l : ∀ (b : ℝ) (q : ℕ), 2 * q ≤ V l → b_min ≤ b → b ≤ 1 →
      let r_q : ℝ := 1 - 2 * (q : ℝ) / (V l : ℝ)
      let b_q : ℝ := Real.sqrt (1 - r_q ^ 2)
      b_min ≤ b_q → |b ^ 2 - b_q ^ 2| ≤ δ_b →
      -Real.log (pr l βl q) / (βl * R l) ≤ Real.pi ^ 2 / 2 * (1 - r_q ^ 2) + η_ex →
      ((1 ≤ q → b_min ^ 2 / 4 ≤ W_plus l b (tau_sec l βl q) q) ∧
       (2 * (q + 1) ≤ V l → b_min ^ 2 / 4 ≤ W_minus l b (tau_sec l βl q) q))) :
    -Real.log (pr l βl p) / (βl * R l) ≤
      Real.pi ^ 2 / 2 * (1 - (1 - 2 * (p : ℝ) / (V l : ℝ)) ^ 2) + ε := by
  have hβ1 : 1 ≤ βl := by linarith only [hβ2]
  have hβpos_l : 0 < βl := by linarith only [hβ2]
  have hRpos : 0 < R l := R_pos l
  have hR3 : 3 ≤ R l := R_ge_three l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hVR : (V l : ℝ) = R l ^ 3 := V_eq_R_pow l
  let r : ℝ := 1 - 2 * (p : ℝ) / (V l : ℝ)
  let A : ℝ := Real.pi ^ 2 / 2 * (1 - r ^ 2)
  change r ≤ 1 - δ at hr_δ
  have hr_nn : 0 ≤ r := by
    dsimp only [r]
    have h2 : 2 * (p : ℝ) ≤ V l := by exact_mod_cast hp
    rw [sub_nonneg, div_le_one hVpos]; exact h2
  have hr_le1 : r ≤ 1 := by
    dsimp only [r]
    have h0 : 0 ≤ 2 * (p : ℝ) / (V l : ℝ) := by positivity
    linarith only [h0]
  have hpi2_le10 : Real.pi ^ 2 ≤ 10 := by
    have h1 := Real.pi_lt_d2; have h2 := Real.pi_pos; nlinarith only [h1, h2]
  have hA_nn : 0 ≤ A := by
    dsimp only [A]
    have h1 : 0 ≤ 1 - r ^ 2 := by nlinarith only [hr_nn, hr_le1]
    positivity
  have hA_le5 : A ≤ 5 := by
    dsimp only [A]
    have h1 : 1 - r ^ 2 ≤ 1 := by linarith only [sq_nonneg r]
    nlinarith only [hpi2_le10, h1]
  have hVinv_le : 1 / (V l : ℝ) ≤ η_tol := by
    have hR2_ge : R l ≤ R l ^ 2 := by nlinarith only [hR3]
    have h1 : R l ≤ (V l : ℝ) := by rw [hVR]; nlinarith only [hR2_ge, hR3]
    exact (div_le_div_of_nonneg_left zero_le_one hRpos h1).trans hRinv
  have hQ_le_tol : 90000000000 * (s0 : ℝ) ^ 2 * d ≤ η_tol := by
    have hsq : (Real.sqrt (90000000000 * (s0 : ℝ) ^ 2 * d)) ^ 2 ≤ η_tol ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrtQ 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    nlinarith only [hsq, hηtol_half, hηtol_pos]
  let cW : ℝ := b_min ^ 2 / 4
  have hcW_pos : 0 < cW := by dsimp only [cW]; positivity
  let M_logW : ℝ := max 1 (Real.log (1728 / (b_min ^ 2 * cW)))
  have hMlogW_pos : 0 < M_logW := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_tel : ℝ := 15552 / (cW * b_min ^ 2) + M_logW + 1
  have hCtel_pos : 0 < C_tel := by dsimp only [C_tel]; positivity
  change C_tel * η_tol ≤ α_cap / 100 at hCtel_tol
  let C_pol : ℝ := 1 + helixCE + helixCS / δ_step ^ 4
  have hCpol_pos : 0 < C_pol := by
    dsimp only [C_pol]; unfold helixCE helixCS; positivity
  let η_pol_sq : ℝ := min (1 / 2) (α_cap / (1000 * C_pol))
  have hηpol_pos : 0 < η_pol_sq := lt_min (by norm_num) (by positivity)
  change η_tol ≤ η_pol_sq ^ 4 / 10000 at hηpol_le
  have hb_ge_bmin : b_min ≤ Real.sqrt (1 - r ^ 2) := by
    rw [hbmin_eq]
    refine Real.sqrt_le_sqrt ?_
    have h1 : δ ≤ 1 - r := by linarith only [hr_δ]
    have h2 : 1 - r ≤ 1 - r ^ 2 := by nlinarith only [hr_nn, hr_le1]
    linarith only [h1, h2, hδ]
  let b : ℝ := Real.sqrt (1 - r ^ 2)
  have hb0 : 0 < b := lt_of_lt_of_le hbmin_pos hb_ge_bmin
  have hb1 : b ≤ 1 := by
    have hsq : b ^ 2 ≤ 1 ^ 2 := by rw [Real.sq_sqrt (by nlinarith only [hr_nn, hr_le1])]; linarith only [sq_nonneg r]
    nlinarith only [hsq, hb0]
  have hVδ : 4 / (V l : ℝ) ≤ δ_step ^ 2 := by
    have h1 : 4 / (V l : ℝ) = 4 * (1 / (V l : ℝ)) := by ring
    linarith only [h1, hVinv_le, hηtol_δ2]
  have hd_ge_pol : (2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * FerroThermalTraceUniformBound.ferroC) *
      βl ^ (-(5 : ℝ) / 2) ≤ d := by
    have h20 : 0 ≤ 20 / R l ^ 2 := by positivity
    linarith only [hd_init, h20]
  let M0 := M_of d s0
  let D0_bd_pol : ℝ := 3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)
  let D_err : ℝ := (D0_bd_pol + 108 * βl * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) / (βl * R l)
  let R_err : ℝ := R l * (30000000 * (sMin : ℝ) * d +
      4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt (D0_bd_pol / (βl * (V l : ℝ))) +
        252000000000000 * Real.sqrt (d / βl) / Real.sqrt (sMin : ℝ) +
        210000000 / (sMin : ℝ) ^ 4 +
        200000 / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
        50000 / ((sMin : ℝ) ^ 9 * d)))
  let B_tot : ℝ := D_err + 90000000000 * (s0 : ℝ) ^ 2 * d + R_err + 14 * Real.sqrt D_err
  let η_p : ℝ := 2 * B_tot + 12000 / ((sMin : ℝ) ^ 8 * d)
  have hDerr_le : D_err ≤ η_tol := hDmeas
  have hlogM0_nn : 0 ≤ Real.log ((8 * M0 + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8 * M0 + 1 by omega))
  have hDerr_nn : 0 ≤ D_err := by dsimp only [D_err, D0_bd_pol]; positivity
  have hRerr_le : R_err ≤ η_tol := by
    dsimp only [R_err, D0_bd_pol, M0]
    refine le_trans ?_ hGerr
    refine mul_le_mul_of_nonneg_left ?_ hRpos.le
    have hsq_mono : Real.sqrt ((3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ)) /
        (βl * (V l : ℝ))) ≤
        Real.sqrt ((10 * βl * R l + 3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M_of d s0 + 1 : ℕ) : ℝ)) /
        (βl * (V l : ℝ))) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith only [mul_pos hβpos_l hRpos]) (by positivity))
    have hm := mul_le_mul_of_nonneg_left hsq_mono (by positivity : 0 ≤ 7000000 * (s0 : ℝ) * Real.sqrt d)
    linarith only [hm]
  have h12k_le : 12000 / ((sMin : ℝ) ^ 8 * d) ≤ 12 * η_tol := by
    have h1 : 12000 / ((sMin : ℝ) ^ 8 * d) ≤ 12 * (1088 / ((sMin : ℝ) ^ 8 * d)) := by
      rw [show 12 * (1088 / ((sMin : ℝ) ^ 8 * d)) = 13056 / ((sMin : ℝ) ^ 8 * d) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [h1, hδm]
  have hηp_nn : 0 ≤ η_p := by dsimp only [η_p, B_tot, R_err, D_err, D0_bd_pol]; positivity
  have hηpol_le_half : η_pol_sq ≤ 1 / 2 := min_le_left _ _
  have hηpol_r : η_pol_sq ≤ α_cap / (1000 * C_pol) := min_le_right _ _
  have hηpol_C : C_pol * η_pol_sq ≤ α_cap / 1000 :=
    (mul_le_mul_of_nonneg_left hηpol_r hCpol_pos.le).trans_eq (by field_simp [hCpol_pos.ne'])
  have hηpol4_le2 : η_pol_sq ^ 4 ≤ η_pol_sq ^ 2 := by
    have h2 : η_pol_sq ^ 2 ≤ 1 := by nlinarith only [hηpol_pos, hηpol_le_half]
    nlinarith only [h2, sq_nonneg η_pol_sq]
  have hsqrt_Derr : Real.sqrt D_err ≤ η_pol_sq ^ 2 / 100 := by
    have h1 : D_err ≤ (η_pol_sq ^ 2 / 100) ^ 2 := by
      have heq : (η_pol_sq ^ 2 / 100) ^ 2 = η_pol_sq ^ 4 / 10000 := by ring
      linarith only [hDerr_le, hηpol_le, heq]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hηp_le_sq : η_p ≤ η_pol_sq ^ 2 := by
    have h4 : η_p ≤ 18 * η_tol + 28 * Real.sqrt D_err := by
      dsimp only [η_p, B_tot]; linarith only [hDerr_le, hQ_le_tol, hRerr_le, h12k_le]
    linarith only [h4, hηpol_le, hηpol4_le2, hsqrt_Derr, sq_nonneg η_pol_sq]
  have hsqrt_ηp : Real.sqrt η_p ≤ η_pol_sq :=
    (Real.sqrt_le_sqrt hηp_le_sq).trans_eq (Real.sqrt_sq hηpol_pos.le)
  have hηp_le1 : η_p ≤ 1 := hηp_le_sq.trans (by nlinarith only [hηpol_pos, hηpol_le_half])
  have hVinv_le_pol : 1 / (V l : ℝ) ≤ η_pol_sq := by
    have h1 : η_pol_sq ^ 4 ≤ η_pol_sq := by nlinarith only [hηpol4_le2, hηpol_pos, hηpol_le_half]
    linarith only [hVinv_le, hηpol_le, h1, hηpol_pos]
  let s_err : ℝ := helixCS * (Real.sqrt η_p + 1 / (V l : ℝ)) / δ_step ^ 4
  have hserr_bd : s_err ≤ α_cap / 500 := by
    have hCS_le : helixCS / δ_step ^ 4 ≤ C_pol := by
      have hCE_nn : 0 ≤ 1 + helixCE := by unfold helixCE; norm_num
      dsimp only [C_pol]; linarith only [hCE_nn]
    have hrew : s_err = (helixCS / δ_step ^ 4) * (Real.sqrt η_p + 1 / (V l : ℝ)) := by
      dsimp only [s_err]; ring
    rw [hrew]
    have h1 : (helixCS / δ_step ^ 4) * (Real.sqrt η_p + 1 / (V l : ℝ)) ≤ C_pol * (2 * η_pol_sq) :=
      mul_le_mul hCS_le (by linarith only [hsqrt_ηp, hVinv_le_pol]) (by positivity) hCpol_pos.le
    linarith only [h1, hηpol_C]
  have hserr_half : s_err ≤ 1 / 2 := hserr_bd.trans (by linarith only [hα_1])
  rcases exists_nearby_good_sector hβ2 hd_pos hsMin1 hs0_ge hs0_le hs0_d hsMin5_d hd_ge_pol
    hr_nn hr_le1 hδstep_pos hVδ hηp_le1 hserr_half with ⟨q0, hq0, hq0_near, hq0_F⟩
  change -Real.log (pr l βl q0) / (βl * R l) ≤
    (A + η_p + helixCE * Real.sqrt η_p + Real.log 2 / (βl * R l)) / (1 - s_err) +
    Real.log ((V l : ℝ) + 1) / (βl * R l) at hq0_F
  let F_cap : ℝ := A + α_cap
  have hFcap_nn : 0 ≤ F_cap := by dsimp only [F_cap]; linarith only [hA_nn, hα_pos]
  have hFcap_le6 : F_cap ≤ 6 := by dsimp only [F_cap]; linarith only [hA_le5, hα_1]
  have hlog2_le : Real.log 2 / (βl * R l) ≤ η_tol := by
    have h2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [h]
    calc Real.log 2 / (βl * R l) ≤ 1 / (βl * R l) := div_le_div_of_nonneg_right h2 (by positivity)
      _ ≤ η_tol := hinv_bR
  have hF0_bd : sectorF l βl q0 ≤ A + α_cap / 2 := by
    have hηp_le_pol : η_p ≤ η_pol_sq := hηp_le_sq.trans (by nlinarith only [hηpol_pos, hηpol_le_half])
    have hCE_le : 1 + helixCE ≤ C_pol := by
      dsimp only [C_pol]; unfold helixCS
      have h0 : 0 ≤ (7000 : ℝ) / δ_step ^ 4 := by positivity
      linarith only [h0]
    have h1c_tel : 1 ≤ C_tel := by
      dsimp only [C_tel]
      have h0 : 0 ≤ 15552 / (cW * b_min ^ 2) + M_logW := by positivity
      linarith only [h0]
    have hnum_err : η_p + helixCE * Real.sqrt η_p + Real.log 2 / (βl * R l) ≤ α_cap / 20 := by
      have h1 : η_p + helixCE * Real.sqrt η_p ≤ (1 + helixCE) * η_pol_sq := by
        have hCE_nn : 0 ≤ helixCE := by unfold helixCE; norm_num
        nlinarith only [hηp_le_pol, hsqrt_ηp, hCE_nn]
      have h2 : (1 + helixCE) * η_pol_sq ≤ C_pol * η_pol_sq :=
        mul_le_mul_of_nonneg_right hCE_le hηpol_pos.le
      have h3 : η_tol ≤ α_cap / 100 := by
        nlinarith only [hCtel_tol, h1c_tel, hηtol_pos]
      linarith only [h1, h2, hηpol_C, hlog2_le, h3, hα_pos]
    have hfrac : (A + η_p + helixCE * Real.sqrt η_p + Real.log 2 / (βl * R l)) / (1 - s_err) ≤
        A + α_cap / 4 := by
      have h1ms_pos : 0 < 1 - s_err := by linarith only [hserr_half]
      rw [div_le_iff₀ h1ms_pos]
      have hAs : A * s_err ≤ α_cap / 100 := by
        have hserr_nn : 0 ≤ s_err := by dsimp only [s_err]; unfold helixCS; positivity
        nlinarith only [hA_le5, hserr_bd, hserr_nn]
      have hαs : α_cap / 4 * s_err ≤ α_cap / 8 := by nlinarith only [hserr_half, hα_pos]
      linarith only [hnum_err, hAs, hαs, hα_pos]
    have hlogV_α : Real.log ((V l : ℝ) + 1) / (βl * R l) ≤ α_cap / 4 := by
      have h1 : η_tol ≤ α_cap / 100 := by nlinarith only [hCtel_tol, h1c_tel, hηtol_pos]
      linarith only [hlogV, h1, hα_pos]
    unfold sectorF
    linarith only [hq0_F, hfrac, hlogV_α]
  have hF0_cap : sectorF l βl q0 ≤ F_cap := by dsimp only [F_cap]; linarith only [hF0_bd, hα_pos]
  have hcW_le : cW ≤ 1728 / b ^ 2 := by
    have hb2_le1 : b ^ 2 ≤ 1 := by nlinarith only [hb0, hb1]
    have hcW_le1 : cW ≤ 1 := by dsimp only [cW]; nlinarith only [hbmin_pos, hbmin_le1]
    have h1 : (1 : ℝ) ≤ 1728 / b ^ 2 := by rw [le_div_iff₀ (pow_pos hb0 2)]; linarith only [hb2_le1]
    linarith only [hcW_le1, h1]
  have htel_t1 : Real.log (1728 / (b ^ 2 * cW)) / (βl * R l) ≤ α_cap / 8 := by
    have hlog_le : Real.log (1728 / (b ^ 2 * cW)) ≤ M_logW := by
      have h1 : 1728 / (b ^ 2 * cW) ≤ 1728 / (b_min ^ 2 * cW) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbmin_pos.le hb_ge_bmin 2) hcW_pos.le)
      exact (Real.log_le_log (by positivity) h1).trans (le_max_right _ _)
    have hM_le : M_logW ≤ C_tel := by
      dsimp only [C_tel]
      have h0 : 0 ≤ 15552 / (cW * b_min ^ 2) + 1 := by positivity
      linarith only [h0]
    calc Real.log (1728 / (b ^ 2 * cW)) / (βl * R l)
        ≤ M_logW * (1 / (βl * R l)) := by rw [mul_one_div]; exact div_le_div_of_nonneg_right hlog_le (by positivity)
      _ ≤ C_tel * η_tol := mul_le_mul hM_le hinv_bR (by positivity) hCtel_pos.le
      _ ≤ α_cap / 8 := by linarith only [hCtel_tol, hα_pos]
  have htel_t2 : 15552 * (1 + Real.log ((V l : ℝ) + 1)) / (cW * b ^ 2 * βl * R l) ≤ α_cap / 8 := by
    have h1 : 15552 / (cW * b ^ 2) ≤ 15552 / (cW * b_min ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbmin_pos.le hb_ge_bmin 2) hcW_pos.le)
    have h2 : 15552 / (cW * b_min ^ 2) ≤ C_tel := by
      dsimp only [C_tel]
      have h0 : 0 ≤ M_logW + 1 := by positivity
      linarith only [h0]
    have hrew : 15552 * (1 + Real.log ((V l : ℝ) + 1)) / (cW * b ^ 2 * βl * R l) =
        (15552 / (cW * b ^ 2)) * (1 / (βl * R l) + Real.log ((V l : ℝ) + 1) / (βl * R l)) := by ring
    rw [hrew]
    have hlogV_nn : 0 ≤ Real.log ((V l : ℝ) + 1) := Real.log_nonneg (by linarith only [hVpos])
    have h3 : (15552 / (cW * b ^ 2)) * (1 / (βl * R l) + Real.log ((V l : ℝ) + 1) / (βl * R l)) ≤
        C_tel * (2 * η_tol) :=
      mul_le_mul (h1.trans h2) (by linarith only [hinv_bR, hlogV]) (by positivity) hCtel_pos.le
    linarith only [h3, hCtel_tol, hα_pos]
  have htel_t3 : ((Int.natAbs ((p : ℤ) - (q0 : ℤ)) : ℝ) / (V l : ℝ)) *
      (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4) ≤ α_cap / 8 := by
    have hdiff_r : ((Int.natAbs ((p : ℤ) - (q0 : ℤ)) : ℝ) / (V l : ℝ)) ≤ δ_step / 2 := by
      have habs : (Int.natAbs ((p : ℤ) - (q0 : ℤ)) : ℝ) = |(p : ℝ) - (q0 : ℝ)| := by
        rw [← Int.cast_natCast (Int.natAbs ((p : ℤ) - (q0 : ℤ))), Int.natCast_natAbs, Int.cast_abs]
        push_cast; rfl
      have hrew : 1 - 2 * (q0 : ℝ) / (V l : ℝ) - r = 2 * ((p : ℝ) - (q0 : ℝ)) / (V l : ℝ) := by
        dsimp only [r]; ring
      rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hVpos] at hq0_near
      have h2x : 2 * |(p : ℝ) - (q0 : ℝ)| / (V l : ℝ) = 2 * (|(p : ℝ) - (q0 : ℝ)| / (V l : ℝ)) := by ring
      rw [habs]; linarith only [hq0_near, h2x]
    have hsqrt16 : Real.sqrt (F_cap + 10) ≤ 4 := by
      have h1 : Real.sqrt (F_cap + 10) ^ 2 ≤ 4 ^ 2 := by
        rw [Real.sq_sqrt (by linarith only [hFcap_nn])]; linarith only [hFcap_le6]
      nlinarith only [h1, Real.sqrt_nonneg (F_cap + 10)]
    have hb4 : b_min ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hbmin_pos.le hb_ge_bmin 4
    have hnum : ((Int.natAbs ((p : ℤ) - (q0 : ℤ)) : ℝ) / (V l : ℝ)) *
        (35100000000 * Real.sqrt (F_cap + 10)) ≤ (δ_step / 2) * (35100000000 * 4) :=
      mul_le_mul hdiff_r (by linarith only [hsqrt16]) (by positivity) (by positivity)
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity : 0 < cW * b_min ^ 4)
      (mul_le_mul_of_nonneg_left hb4 hcW_pos.le)
    have hfin : (δ_step / 2) * (35100000000 * 4) / (cW * b_min ^ 4) ≤ α_cap / 8 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hδstep_small (by norm_num : (0 : ℝ) ≤ 70200000000)
      change δ_step * 70200000000 ≤ α_cap * cW * b_min ^ 4 / 1200000000000 * 70200000000 at h1
      have hpos_x : 0 ≤ α_cap * cW * b_min ^ 4 := by positivity
      linarith only [h1, hpos_x,
        show (δ_step / 2) * (35100000000 * 4) = δ_step * 70200000000 by ring,
        show α_cap * cW * b_min ^ 4 / 1200000000000 * 70200000000 =
          (70200000000 / 1200000000000) * (α_cap * cW * b_min ^ 4) by ring,
        show α_cap / 8 * (cW * b_min ^ 4) = (1 / 8) * (α_cap * cW * b_min ^ 4) by ring]
    exact hdiv.trans hfin
  have hbudget : sectorF l βl q0 +
      Real.log (1728 / (b ^ 2 * cW)) / (βl * R l) +
      15552 * (1 + Real.log ((V l : ℝ) + 1)) / (cW * b ^ 2 * βl * R l) +
      ((Int.natAbs ((p : ℤ) - (q0 : ℤ)) : ℝ) / (V l : ℝ)) *
        (35100000000 * Real.sqrt (F_cap + 10)) / (cW * b ^ 4) ≤ F_cap := by
    dsimp only [F_cap]; linarith only [hF0_bd, htel_t1, htel_t2, htel_t3, hα_pos]
  have hW_oracle : ∀ q : ℕ, min q0 p ≤ q → q ≤ max q0 p → sectorF l βl q ≤ F_cap →
      ((1 ≤ q → cW ≤ W_plus l b (tau_sec l βl q) q) ∧
       (2 * (q + 1) ≤ V l → cW ≤ W_minus l b (tau_sec l βl q) q)) := by
    intro q hq_lo hq_hi hFq
    have hq_le : 2 * q ≤ V l := by
      have : q ≤ max q0 p := hq_hi
      rcases le_total q0 p with h | h
      · rw [max_eq_right h] at this; omega
      · rw [max_eq_left h] at this; omega
    let r_q : ℝ := 1 - 2 * (q : ℝ) / (V l : ℝ)
    let b_q : ℝ := Real.sqrt (1 - r_q ^ 2)
    have hrq_nn : 0 ≤ r_q := by
      dsimp only [r_q]
      have h2 : 2 * (q : ℝ) ≤ V l := by exact_mod_cast hq_le
      rw [sub_nonneg, div_le_one hVpos]; exact h2
    have hrq_le1 : r_q ≤ 1 := by
      dsimp only [r_q]
      have h0 : 0 ≤ 2 * (q : ℝ) / (V l : ℝ) := by positivity
      linarith only [h0]
    have hrq_near : |r_q - r| ≤ δ_step := by
      have hqp_le : |(q : ℝ) - (p : ℝ)| ≤ |(q0 : ℝ) - (p : ℝ)| := by
        rw [abs_le]
        rcases le_total q0 p with h | h
        · rw [min_eq_left h] at hq_lo; rw [max_eq_right h] at hq_hi
          have h1 : (q0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_lo
          have h2 : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hq_hi
          rw [abs_of_nonpos (by linarith only [h1, h2])]; constructor <;> linarith only [h1, h2]
        · rw [min_eq_right h] at hq_lo; rw [max_eq_left h] at hq_hi
          have h1 : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_lo
          have h2 : (q : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast hq_hi
          rw [abs_of_nonneg (by linarith only [h1, h2])]; constructor <;> linarith only [h1, h2]
      have hrew1 : r_q - r = -2 * ((q : ℝ) - (p : ℝ)) / (V l : ℝ) := by dsimp only [r_q, r]; ring
      have hrew2 : 1 - 2 * (q0 : ℝ) / (V l : ℝ) - r = -2 * ((q0 : ℝ) - (p : ℝ)) / (V l : ℝ) := by
        dsimp only [r]; ring
      have habs2 : |(-2 : ℝ)| = 2 := by norm_num
      rw [hrew2, abs_div, abs_mul, habs2, abs_of_pos hVpos] at hq0_near
      rw [hrew1, abs_div, abs_mul, habs2, abs_of_pos hVpos]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqp_le (by norm_num)) hVpos.le).trans hq0_near.le
    have hbq_ge : b_min ≤ b_q := by
      rw [hbmin_eq]; dsimp only [b_q]
      refine Real.sqrt_le_sqrt ?_
      have hrq_ub : r_q ≤ 1 - 3 * δ / 4 := by linarith only [(abs_le.mp hrq_near).2, hr_δ, hδstep_δ]
      have h1 : 3 * δ / 4 ≤ 1 - r_q := by linarith only [hrq_ub]
      have h2 : 1 - r_q ≤ 1 - r_q ^ 2 := by nlinarith only [hrq_nn, hrq_le1]
      linarith only [h1, h2, hδ]
    have hb2_diff : |b ^ 2 - b_q ^ 2| ≤ δ_b := by
      have hb2 : b ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith only [hr_nn, hr_le1])
      have hbq2 : b_q ^ 2 = 1 - r_q ^ 2 := Real.sq_sqrt (by nlinarith only [hrq_nn, hrq_le1])
      rw [hb2, hbq2, show (1 - r ^ 2) - (1 - r_q ^ 2) = (r_q - r) * (r_q + r) by ring, abs_mul]
      have hsum2 : |r_q + r| ≤ 2 := by rw [abs_of_nonneg (by linarith only [hrq_nn, hr_nn])]; linarith only [hrq_le1, hr_le1]
      have hm := mul_le_mul hrq_near hsum2 (abs_nonneg _) hδstep_pos.le
      linarith only [hm, hδstep_b, hδb_pos]
    have hFq_ex : -Real.log (pr l βl q) / (βl * R l) ≤ Real.pi ^ 2 / 2 * (1 - r_q ^ 2) + η_ex := by
      have hdiff_A : A - Real.pi ^ 2 / 2 * (1 - r_q ^ 2) ≤ η_ex / 2 := by
        dsimp only [A]
        have h1 : Real.pi ^ 2 / 2 * (1 - r ^ 2) - Real.pi ^ 2 / 2 * (1 - r_q ^ 2) =
            (Real.pi ^ 2 / 2) * ((r_q - r) * (r_q + r)) := by ring
        rw [h1]
        have habs : |(r_q - r) * (r_q + r)| ≤ 2 * δ_step := by
          rw [abs_mul]
          have hsum2 : |r_q + r| ≤ 2 := by rw [abs_of_nonneg (by linarith only [hrq_nn, hr_nn])]; linarith only [hrq_le1, hr_le1]
          exact (mul_le_mul hrq_near hsum2 (abs_nonneg _) hδstep_pos.le).trans_eq (by ring)
        have h2 : (Real.pi ^ 2 / 2) * ((r_q - r) * (r_q + r)) ≤ 5 * (2 * δ_step) := by
          have ha := (abs_le.mp habs).2
          nlinarith only [ha, hpi2_le10, hδstep_pos, sq_nonneg Real.pi]
        linarith only [h2, hδstep_ex, hηex_pos]
      unfold sectorF at hFq
      dsimp only [F_cap] at hFq
      linarith only [hFq, hdiff_A, hα_ex]
    exact hW_rig_l b q hq_le hb_ge_bmin hb1 hbq_ge hb2_diff hFq_ex
  have htel := sector_telescoping_upper_bound l hβ1 hb0 hb1 hcW_pos hcW_le hFcap_nn hq0 hp
    hF0_cap hbudget hW_oracle
  have hfin : sectorF l βl p ≤ F_cap := htel.trans hbudget
  unfold sectorF at hfin
  dsimp only [F_cap, A, r] at hfin
  linarith only [hfin, hα_eps, hε]

private theorem main_large_deviation_internal
    (β : ℕ → ℝ) (hβpos : ∀ l, 0 < β l)
    (hβ_top : Filter.Tendsto β Filter.atTop Filter.atTop)
    (hβ_sqrt : Filter.Tendsto (fun l => β l / Real.sqrt (R l)) Filter.atTop Filter.atTop)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ l ≥ N, ∀ p : ℕ, 2 * p ≤ V l →
      let r : ℝ := 1 - 2 * (p : ℝ) / (V l : ℝ)
      r ≤ 1 - δ → |-Real.log (pr l (β l) p) / (β l * R l) - Real.pi ^ 2 / 2 * (1 - r ^ 2)| ≤ ε := by
  by_cases hδ1 : 1 < δ
  · refine ⟨0, fun l _ p hp => ?_⟩
    dsimp only
    intro hr
    have hVpos : (0 : ℝ) < V l := V_real_pos l
    have h2p : 2 * (p : ℝ) ≤ (V l : ℝ) := by exact_mod_cast hp
    have hr_nn : 0 ≤ 1 - 2 * (p : ℝ) / (V l : ℝ) := by
      rw [sub_nonneg, div_le_one hVpos]; exact h2p
    linarith only [hr_nn, hr, hδ1]
  push_neg at hδ1
  rcases high_beta_bound hε with ⟨M_hi, N_hi, hMhi_pos, hHi⟩
  let b_min : ℝ := Real.sqrt (δ / 2)
  have hbmin_pos : 0 < b_min := Real.sqrt_pos.mpr (by positivity)
  have hbmin_le1 : b_min ≤ 1 := by
    have h1 : b_min ^ 2 ≤ 1 ^ 2 := by dsimp only [b_min]; rw [Real.sq_sqrt (by positivity)]; linarith only [hδ1]
    nlinarith only [h1, hbmin_pos]
  rcases sector_W_oracle_rigidity b_min hbmin_pos hbmin_le1 with
    ⟨η_ex, δ_b, hηex_pos, hδb_pos, K_rig, _, η_err, hηerr_pos, hW_rig⟩
  let cW : ℝ := b_min ^ 2 / 4
  have hcW_pos : 0 < cW := by dsimp only [cW]; positivity
  let α_cap : ℝ := min (ε / 2) (min (η_ex / 2) 1)
  have hα_pos : 0 < α_cap := lt_min (by positivity) (lt_min (by positivity) zero_lt_one)
  have hα_eps : α_cap ≤ ε / 2 := min_le_left _ _
  have hα_ex : α_cap ≤ η_ex / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hα_1 : α_cap ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let δ_step : ℝ := min (δ / 4) (min (δ_b / 4) (min (η_ex / 40) (α_cap * cW * b_min ^ 4 / 1200000000000)))
  have hδstep_pos : 0 < δ_step :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hδstep_δ : δ_step ≤ δ / 4 := min_le_left _ _
  have hδstep_b : δ_step ≤ δ_b / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδstep_ex : δ_step ≤ η_ex / 40 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδstep_small : δ_step ≤ α_cap * cW * b_min ^ 4 / 1200000000000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let K_lb : ℕ := max 1 (Nat.ceil (60000 / ε))
  have hKlb1 : 1 ≤ K_lb := le_max_left 1 _
  have hKlb_ge : 60000 / ε ≤ (K_lb : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 (Nat.ceil (60000 / ε))))
  let CK_lb : ℝ := C_lowGrad K_lb
  have hCKlb_nn : 0 ≤ CK_lb := C_lowGrad_nonneg K_lb
  let C_lb_err : ℝ := 1 + 1000000 + CK_lb + CK_lb ^ 2 + CK_lb ^ 3
  have hClb_pos : 0 < C_lb_err := by dsimp only [C_lb_err]; positivity
  let M_logW : ℝ := max 1 (Real.log (1728 / (b_min ^ 2 * cW)))
  have hMlogW_pos : 0 < M_logW := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_tel : ℝ := 15552 / (cW * b_min ^ 2) + M_logW + 1
  have hCtel_pos : 0 < C_tel := by dsimp only [C_tel]; positivity
  let C_pol : ℝ := 1 + helixCE + helixCS / δ_step ^ 4
  have hCpol_pos : 0 < C_pol := by
    dsimp only [C_pol]; unfold helixCE helixCS; positivity
  let η_pol_sq : ℝ := min (1 / 2) (α_cap / (1000 * C_pol))
  have hηpol_pos : 0 < η_pol_sq := lt_min (by norm_num) (by positivity)
  let η_tol : ℝ := min (min η_err (min (1 / 2) (δ_step ^ 2 / 4)))
    (min (ε / (100 * C_lb_err)) (min (α_cap / (100 * C_tel)) (η_pol_sq ^ 4 / 10000)))
  have hηtol_pos : 0 < η_tol :=
    lt_min (lt_min hηerr_pos (lt_min (by norm_num) (by positivity)))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hηtol_err : η_tol ≤ η_err := (min_le_left _ _).trans (min_le_left _ _)
  have hηtol_half : η_tol ≤ 1 / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηtol_δ2 : η_tol ≤ δ_step ^ 2 / 4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hηtol_lb : η_tol ≤ ε / (100 * C_lb_err) := (min_le_right _ _).trans (min_le_left _ _)
  have hηtol_tel : η_tol ≤ α_cap / (100 * C_tel) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηtol_pol : η_tol ≤ η_pol_sq ^ 4 / 10000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hClb_tol : C_lb_err * η_tol ≤ ε / 100 :=
    (mul_le_mul_of_nonneg_left hηtol_lb hClb_pos.le).trans_eq (by field_simp [hClb_pos.ne'])
  have hCtel_tol : C_tel * η_tol ≤ α_cap / 100 :=
    (mul_le_mul_of_nonneg_left hηtol_tel hCtel_pos.le).trans_eq (by field_simp [hCtel_pos.ne'])
  rcases caseB_params_eventually hβpos hβ_top hβ_sqrt hMhi_pos K_rig K_lb hηtol_pos with ⟨N_B, hNB⟩
  refine ⟨max N_hi N_B, fun l hl p hp => ?_⟩
  dsimp only
  intro hr_δ
  by_cases hA : M_hi * R l ^ ((4 : ℝ) / 5) ≤ β l
  · exact hHi l (le_trans (le_max_left _ _) hl) (β l) hA p hp
  push_neg at hA
  rcases hNB l (le_trans (le_max_right _ _) hl) hA with
    ⟨h9l, hβ2, hd_pos, hsMin1, hs0_ge, hs0_le, hs0_d, hsMin5_d, h4Krig, h4Klb, hd_init,
     hRinv, hDmeas, hGerr, hsqrtQ, hδm, hδs, hlogV, hinv_bR⟩
  have hlower := caseB_lower_step hp hβ2 hd_pos hsMin1 hs0_ge hs0_le hs0_d hsMin5_d
    hKlb1 hKlb_ge h4Klb hd_init hε hηtol_pos hηtol_half hClb_tol
    hRinv hDmeas hGerr hsqrtQ hδm hδs
  have hW_rig_l : ∀ (b : ℝ) (q : ℕ), 2 * q ≤ V l → b_min ≤ b → b ≤ 1 →
      let r_q : ℝ := 1 - 2 * (q : ℝ) / (V l : ℝ)
      let b_q : ℝ := Real.sqrt (1 - r_q ^ 2)
      b_min ≤ b_q → |b ^ 2 - b_q ^ 2| ≤ δ_b →
      -Real.log (pr l (β l) q) / (β l * R l) ≤ Real.pi ^ 2 / 2 * (1 - r_q ^ 2) + η_ex →
      ((1 ≤ q → b_min ^ 2 / 4 ≤ W_plus l b (tau_sec l (β l) q) q) ∧
       (2 * (q + 1) ≤ V l → b_min ^ 2 / 4 ≤ W_minus l b (tau_sec l (β l) q) q)) :=
    fun b q hq_le hb_lo hb1 hbq_ge hb2_diff hFq_ex =>
      hW_rig l _ _ (β l) _ b q h9l hq_le hβ2 hd_pos hsMin1 hs0_ge hs0_le hs0_d hsMin5_d
        h4Krig hd_init hb_lo hb1 hbq_ge hb2_diff hFq_ex
        ⟨hRinv.trans hηtol_err, hDmeas.trans hηtol_err, hGerr.trans hηtol_err,
         hsqrtQ.trans hηtol_err, hδm.trans hηtol_err, hδs.trans hηtol_err⟩
  have hupper := caseB_upper_step hp hβ2 hd_pos hsMin1 hs0_ge hs0_le hs0_d hsMin5_d
    hd_init hε hδ hr_δ rfl hbmin_pos hbmin_le1 hηex_pos hδb_pos
    hα_pos hα_eps hα_ex hα_1 hδstep_pos hδstep_δ hδstep_b hδstep_ex hδstep_small
    hηtol_pos hηtol_half hηtol_δ2 hCtel_tol hηtol_pol
    hRinv hDmeas hGerr hsqrtQ hδm hlogV hinv_bR hW_rig_l
  rw [abs_le]
  exact ⟨by linarith only [hlower], by linarith only [hupper]⟩

end EntryMain

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

theorem Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)

let R := fun l : ℕ => (l:ℝ)+3
let gap := fun l => 1-Real.cos (2*Real.pi/R l)
let bg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-3*(V l:ℝ)*t/2)*tot l t f
let Z := fun l t => bg l t (wt 0)

let fix := fun {l : ℕ} (p : ℕ) (σ : Equiv.Perm (X l)) =>
 (((Finset.univ.powersetCard p).filter (fun A : Finset (X l) => A.image σ = A)).card:ℝ)
let W := fun l t p => bg l t (fix p)-(if p = 0 then 0 else bg l t (fix (p-1)))
let pr := fun l t p => ((V l:ℝ)-2*p+1)*W l t p/Z l t

∀ β : ℕ → ℝ, (∀ l, 0 < β l) → Filter.Tendsto β Filter.atTop Filter.atTop →
 Filter.Tendsto (fun l => β l/R l^2) Filter.atTop (nhds 0) →

Filter.Tendsto (fun l => β l/Real.sqrt (R l)) Filter.atTop Filter.atTop →
∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ N : ℕ, ∀ l ≥ N, ∀ p : ℕ, 2*p ≤ V l →
 let r := 1-2*(p:ℝ)/V l
 r ≤ 1-δ → |-Real.log (pr l (β l) p)/(β l*R l)-Real.pi^2/2*(1-r^2)| ≤ ε)) := by
  intro X E V tip net len wt tot av R gap bg Z fix W pr
  intro β hβpos hβ_top _ hβ_sqrt ε δ hε hδ
  have htip : ∀ {l : ℕ} (e : E l),
      tip e = Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.tip e := by
    intro l e; funext i
    dsimp only [tip]; unfold Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.tip
    split_ifs <;> rfl
  have hnet : ∀ {l n : ℕ} (e : Fin n → E l),
      net e = Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.net e := by
    intro l n e
    dsimp only [net]; unfold Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.net
    refine congrArg (fun f => List.foldl f 1 (List.finRange n)) ?_
    funext a i
    refine congrArg (Equiv.trans a) ?_
    ext x
    simp only [htip, Equiv.swap_apply_def]
  have htot : ∀ (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ),
      tot l t f = Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.tot l t f := by
    intro l t f
    dsimp only [tot]; unfold Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.tot
    refine congrArg tsum (funext fun n => congrArg ((t / 2) ^ n / (n.factorial : ℝ) * ·) ?_)
    exact Finset.sum_congr (by ext e; simp) (fun e _ => congrArg f (hnet e))
  have hlen : ∀ {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l),
      len σ x = Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.len σ x := by
    intro l σ x
    dsimp only [len]; unfold Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.len
    apply congr_arg (fun L : List ℕ => L.headD 0)
    apply congr_arg (fun p => (List.range (V l + 1)).filter p)
    funext j
    by_cases h : 0 < j ∧ (σ ^ j) x = x <;> simp [h]
  have hwt : ∀ {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)),
      wt h σ = Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.wt h σ := by
    intro l h σ
    dsimp only [wt]; unfold Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.wt
    exact Finset.prod_congr (by ext x; simp) (fun x _ => by rw [hlen])
  have hbg : ∀ (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ),
      bg l t f = Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.bg l t f := by
    intro l t f
    dsimp only [bg]; unfold Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.bg
    rw [htot]
  have hZ : ∀ (l : ℕ) (t : ℝ),
      Z l t = Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.Z l t := by
    intro l t
    dsimp only [Z]; unfold Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.Z
    rw [hbg, show wt 0 = Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.wt 0 from funext (hwt 0)]
  have hfix : ∀ {l : ℕ} (p : ℕ) (σ : Equiv.Perm (X l)),
      fix p σ = Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.fix p σ := by
    intro l p σ
    dsimp only [fix]; unfold Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.fix
    congr 2
  have hW : ∀ (l : ℕ) (t : ℝ) (p : ℕ),
      W l t p = Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.W l t p := by
    intro l t p
    dsimp only [W]; unfold Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.W
    rw [hbg, show fix p = Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.fix p from funext (hfix p)]
    split_ifs
    · rfl
    · rw [hbg, show fix (p - 1) = Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.fix (p - 1) from
        funext (hfix (p - 1))]
  have hpr : ∀ (l : ℕ) (t : ℝ) (p : ℕ),
      pr l t p = Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.pr l t p := by
    intro l t p
    dsimp only [pr]; unfold Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.pr
    rw [hW, hZ]
  rcases Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.main_large_deviation_internal
    β hβpos hβ_top hβ_sqrt ε δ hε hδ with ⟨N, hN⟩
  refine ⟨N, fun l hl p hp hr => ?_⟩
  have h := hN l hl p hp hr
  rw [← hpr] at h
  exact h
