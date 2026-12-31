import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ExtPotentialNear
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ExtPotentialShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ExtPotentialTail

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ExtPotential

/-! ### Section 5: Intermediate Shell Bounds (`1 ≤ T ≤ W`) and Main Theorem Eq. (16) -/

lemma shellK_ext_fderiv_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_se > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) (z0 : Ed d) {W T : ℝ},
        1 ≤ W → (d : ℝ) * W ≤ R_scale d N / 128 →
        ‖z0‖ + (8 * (d : ℝ)) * W ≤ R_scale d N / 16 →
        1 ≤ T → T ≤ W →
        let D := extBox d z0 W
        let K_T := ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1) ((2 * T) ^ (-2 : ℝ)) (T ^ (-2 : ℝ))
        let f_T : Ed d → ℝ := fun u => potOnSphVec d N x (eaMicroSph d N hd U D)ᶜ K_T (eaUnit d hd U ((R_scale d N)⁻¹ • u))
        ContDiffOn ℝ 2 f_T (ball 0 (R_scale d N / 4)) ∧
        (∀ u ∈ closedBall z0 (2 * (d : ℝ) * W), ∀ k ≤ 2,
          ‖iteratedFDeriv ℝ k f_T u‖ ≤ C_se * T ^ (-(k : ℤ)) * log (2 * T)) ∧
        (∀ u ∈ D, ∀ k ≤ 2,
          ‖iteratedFDeriv ℝ k f_T u‖ ≤ C_se * T ^ (-(k : ℤ)) * log (2 * T) *
            exp (-(boxDistIn d (by omega) z0 W u) ^ 2 / (16384 * T ^ 2))) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hs : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  obtain ⟨C_pg, hCpg_pos, hCpg⟩ := shellK_ext_pot_G_bound d hd
  obtain ⟨C_ch, hCch_pos, hCch⟩ := norm_iteratedFDeriv_comp_eaUnit_scale d hd
  obtain ⟨C_ψ, hCψ_ge1, hrad⟩ := radCut_bound_exists (d + 1)
  choose Ck hCk_pos hCk using fun j => ShortKernel.shellKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) j hs
  let M_k : ℝ := max (Ck 0) (max (Ck 1) (max (Ck 2) (max (Ck 3) (Ck 4))))
  have hMk_pos : 0 < M_k := lt_of_lt_of_le (hCk_pos 0) (le_max_left _ _)
  have hCk_le : ∀ j ≤ 4, Ck j ≤ M_k := fun j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [M_k]
  let C_base : ℝ := C_ch * (C_pg * (1 + C_ψ) * M_k)
  let C_se : ℝ := C_base * exp (1 / 256)
  refine ⟨C_se, by positivity, fun {N} hN {x} hx U z0 {W T} hW1 hdW hz0 hT1 hTW => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega); have hT_pos : 0 < T := by linarith
  let D := extBox d z0 W; let D_sph := eaMicroSph d N hd U D
  let K_T := ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1) ((2 * T) ^ (-2 : ℝ)) (T ^ (-2 : ℝ))
  have ha_pos : 0 < (2 * T) ^ (-2 : ℝ) := rpow_pos_of_pos (by positivity) _
  have hab : (2 * T) ^ (-2 : ℝ) ≤ T ^ (-2 : ℝ) := by
    rw [ShortKernel.rpow_neg_two_eq_inv_sq (by positivity), ShortKernel.rpow_neg_two_eq_inv_sq hT_pos]
    exact inv_anti₀ (sq_pos_of_pos hT_pos) (by nlinarith)
  have hKT_cd : ContDiff ℝ (⊤ : ℕ∞) K_T := ShortKernel.shellKVec_contDiff_infty hs ha_pos hab
  obtain ⟨hH_cd, _, _⟩ := potOnSphVec_derivs (by omega : 1 ≤ N) x D_sphᶜ hKT_cd
  have hea_cd : ContDiffOn ℝ 2 (fun u : Ed d => eaUnit d hd U (R⁻¹ • u)) (ball 0 (R / 4)) := by
    have heq : (fun u : Ed d => eaUnit d hd U (R⁻¹ • u)) = fun u => R⁻¹ • eaMicro d hd U R u := funext fun u => by simp [eaMicro, inv_smul_smul₀ hR.ne']
    rw [heq]; exact ((eaMicro_contDiffOn d hd U hR).of_le (WithTop.coe_le_coe.mpr le_top)).const_smul R⁻¹ |>.mono (ball_subset_ball (by linarith))
  let f_T : Ed d → ℝ := fun u => potOnSphVec d N x D_sphᶜ K_T (eaUnit d hd U (R⁻¹ • u))
  have hlogT_nn : 0 ≤ log (2 * T) := log_nonneg (by linarith)
  have hcore : ∀ (u0 : Ed d), ‖u0 - z0‖ ≤ 2 * (d : ℝ) * W →
      ∀ (r_sph : ℝ), 0 ≤ r_sph → R * r_sph ≤ (d : ℝ) * W / 2 →
      (r_sph = 0 ∨ 2 * T ≤ R * r_sph ∧ ∀ ζ ∈ D_sphᶜ, r_sph * 2 ≤ ‖ζ.1 - eaUnit d hd U (R⁻¹ • u0)‖) →
      ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f_T u0‖ ≤ C_base * T ^ (-(k : ℤ)) * log (2 * T) * exp (-(R * r_sph) ^ 2 / (1024 * T ^ 2)) := by
    intro u0 hu0z r_sph hrs_nn hrs_le hcase
    have hu0_16 : ‖u0‖ < R / 16 := by have htri := norm_add_le (u0 - z0) z0; rw [sub_add_cancel] at htri; nlinarith [hd2, hW1]
    have hu0_le2 : ‖u0‖ ≤ R / 2 := by linarith
    have hu0'_le : ‖R⁻¹ • u0‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      exact (mul_le_mul_of_nonneg_left hu0_le2 (inv_nonneg.mpr hR.le)).trans_eq (by field_simp [hR.ne'])
    let y0 : Sphere d := eaUnitSphere d hd U (R⁻¹ • u0)
    have hy0 : y0.1 = eaUnit d hd U (R⁻¹ • u0) := eaUnitSphere_val_of_le d hd U hu0'_le
    set E_sph := exp (-(R * r_sph) ^ 2 / (1024 * T ^ 2))
    have hEsph_pos : 0 < E_sph := exp_pos _
    let cut : E d → ℝ := if r_sph = 0 then fun _ => 1 else fun w => 1 - radCut y0.1 r_sph w
    have hcut_props : ContDiff ℝ 2 cut ∧ (∀ ζ ∈ D_sphᶜ, cut ζ.1 = 1) ∧ (∀ w, ‖w - y0.1‖ < r_sph → cut w = 0) ∧
        (∀ j ≤ 2, ∀ w, ‖iteratedFDeriv ℝ j cut w‖ ≤ (1 + C_ψ) * (R / T) ^ j) := by
      rcases hcase with rfl | ⟨h2T, hfar⟩
      · refine ⟨by simp only [cut, ↓reduceIte]; exact contDiff_const, fun _ _ => by simp [cut], fun _ hw => absurd hw (not_lt_of_ge (norm_nonneg _)), fun j _ w => ?_⟩
        simp only [cut, ↓reduceIte]; cases j with
        | zero => simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_one, pow_zero, mul_one]; linarith
        | succ j' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j'), Pi.zero_apply, norm_zero]; positivity
      · have hrs_pos : 0 < r_sph := by nlinarith
        obtain ⟨hrc_s, hrc_01, hrc_1, hrc_0, hrc_bd⟩ := hrad y0.1 hrs_pos
        have hcut_eq : cut = fun w => 1 - radCut y0.1 r_sph w := by simp [cut, hrs_pos.ne']
        refine ⟨by rw [hcut_eq]; exact contDiff_const.sub (cd2 hrc_s),
          fun ζ hζ => by rw [hcut_eq]; dsimp only; rw [hrc_0 ζ.1 (by rw [hy0]; linarith [hfar ζ hζ]), sub_zero],
          fun w hw => by rw [hcut_eq]; dsimp only; rw [hrc_1 w hw.le, sub_self], fun j hj w => ?_⟩
        rw [hcut_eq]
        have h1 := radCut_one_sub_bd hrs_pos (div_pos hT_pos hR) hCψ_ge1 (c := 1) zero_lt_one (by rw [one_mul, div_le_iff₀ hR]; linarith) hrc_01 hrc_s hrc_bd hj w
        have hpow : (T / R) ^ (-(j : ℤ)) = (R / T) ^ j := by rw [zpow_neg, zpow_natCast, div_pow, div_pow, inv_div]
        simpa [hpow] using h1
    have hpot_G : ∀ {G : E d → ℝ} {M_G : ℝ}, ContDiff ℝ (⊤ : ℕ∞) G → 0 ≤ M_G →
        (∀ m ≤ 2, ∀ z : E d, ‖iteratedFDeriv ℝ m G z‖ ≤ M_G * T ^ (-(m : ℤ)) * exp (-(‖z‖ ^ 2) / (8 * T ^ 2))) →
        |potOnSphVec d N x D_sphᶜ G y0.1| ≤ (C_pg * (1 + C_ψ) * log (2 * T) * E_sph) * M_G * T ^ (d - 1) :=
      fun {G M_G} hG hMG hGbd =>
        hCpg hN hx U z0 u0 hW1 hdW hz0 hu0z hT1 hTW hrs_nn hrs_le (by positivity) hMG hG hcut_props.1 hcut_props.2.1 hcut_props.2.2.1 hcut_props.2.2.2 hGbd
    have hH_bd := potOnSphVec_kernel_fderiv_bound hd (by omega) x D_sphᶜ hKT_cd hT_pos hMk_pos.le (by positivity)
      (fun z => (exp_pos _).le)
      (fun j hj z => (hCk j T hT_pos z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCk_le j hj) (by positivity)) (exp_pos _).le))
      hpot_G
    intro k hk
    exact (hCch U (H := potOnSphVec d N x D_sphᶜ K_T) hT_pos (by nlinarith [hd2, hW1, hdW, hTW]) (by positivity) hu0_le2 hH_cd.contDiffAt (fun j hj => hy0 ▸ hH_bd j hj) k hk).trans_eq
      (by dsimp [C_base, E_sph]; ring)
  have hexp1 : 1 ≤ exp (1 / 256 : ℝ) := one_le_exp (by norm_num)
  refine ⟨hH_cd.comp_contDiffOn hea_cd, fun u hu k hk => ?_, fun u hu k hk => ?_⟩
  · have h0 := hcore u (by simpa [mem_closedBall, dist_eq_norm] using hu) 0 le_rfl (by rw [mul_zero]; positivity) (Or.inl rfl) k hk
    simp only [mul_zero, zero_pow two_ne_zero, zero_div, neg_zero, exp_zero, mul_one] at h0
    exact h0.trans ((le_mul_of_one_le_right (by positivity) hexp1).trans_eq (by dsimp only [C_se]; ring))
  · have huz : ‖u - z0‖ ≤ 2 * (d : ℝ) * W := by
      have h1 : ‖u - z0‖ ≤ (d : ℝ) * W := by simpa [mem_closedBall, dist_eq_norm] using extBox_subset_closedBall d (by omega) z0 (by linarith) hu
      nlinarith [hd2, hW1, h1]
    have hrin_nn := boxDistIn_nonneg (by omega) hu
    have hrin_le : boxDistIn d (by omega) z0 W u ≤ W / 2 := boxDistIn_le_half (by omega)
    obtain ⟨r_in, hr_in⟩ : ∃ r, boxDistIn d (by omega) z0 W u = r := ⟨_, rfl⟩
    rw [hr_in] at hrin_nn hrin_le ⊢
    by_cases hsmall : r_in < 8 * T
    · have h0 := hcore u huz 0 le_rfl (by rw [mul_zero]; positivity) (Or.inl rfl) k hk
      simp only [mul_zero, zero_pow two_ne_zero, zero_div, neg_zero, exp_zero, mul_one] at h0
      have hexp : 1 ≤ exp (1 / 256 : ℝ) * exp (-r_in ^ 2 / (16384 * T ^ 2)) := by
        rw [← exp_add]; refine one_le_exp ?_
        have hsq := pow_le_pow_left₀ hrin_nn hsmall.le 2
        have hle : r_in ^ 2 / (16384 * T ^ 2) ≤ 1 / 256 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        rw [neg_div]; linarith
      exact h0.trans ((le_mul_of_one_le_right (by positivity) hexp).trans_eq (by dsimp only [C_se]; ring))
    · push Not at hsmall
      obtain ⟨r_sph, hr_sph⟩ : ∃ s, s = r_in / (4 * R) := ⟨_, rfl⟩
      have hRrs : R * r_sph = r_in / 4 := by rw [hr_sph, mul_div_assoc', mul_comm R r_in, mul_div_mul_right _ _ hR.ne']
      have hrs_nn : 0 ≤ r_sph := by rw [hr_sph]; positivity
      have hfar : ∀ ζ ∈ D_sphᶜ, r_sph * 2 ≤ ‖ζ.1 - eaUnit d hd U (R⁻¹ • u)‖ := fun ζ hζ => by
        have hm := micro_dist_ge_half_boxDistIn hd (by omega) U hdW hz0 hW1 hu hζ
        rw [hr_in] at hm; rw [norm_sub_rev]; refine le_of_mul_le_mul_left ?_ hR
        rw [← mul_assoc, hRrs]
        calc r_in / 4 * 2 = 1 / 2 * r_in := by ring
          _ ≤ _ := hm
      have hdec := hcore u huz r_sph hrs_nn (by rw [hRrs]; nlinarith [hd2, hW1, hrin_le]) (Or.inr ⟨by rw [hRrs]; linarith, hfar⟩) k hk
      rw [hRrs, show -(r_in / 4) ^ 2 / (1024 * T ^ 2) = -r_in ^ 2 / (16384 * T ^ 2) by ring] at hdec
      exact hdec.trans ((le_mul_of_one_le_right (by positivity) hexp1).trans_eq (by dsimp only [C_se]; ring))

private lemma P_shell_bump_bound {d : ℕ} (hd : 2 ≤ d) {N : ℕ} (hN : 2 ≤ N)
    {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x)
    (U : E d ≃ₗᵢ[ℝ] E d) (z0 : Ed d) {W T C_se C_pou C13 : ℝ}
    (hW1 : 1 ≤ W) (hdW : (d : ℝ) * W ≤ R_scale d N / 128)
    (hz0 : ‖z0‖ + (8 * (d : ℝ)) * W ≤ R_scale d N / 16)
    (hT1 : 1 ≤ T) (hTW : T ≤ W) (hCse_pos : 0 < C_se) (hCpou_pos : 0 < C_pou)
    {φ : Ed d → ℝ} (hφ_s : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_supp : ∀ y : Ed d, (∃ i : Fin d, 1 ≤ |y.ofLp i|) → φ y = 0)
    (hφ_bd : ∀ k ≤ 2, ∀ x : Ed d, ‖iteratedFDeriv ℝ k φ x‖ ≤ C_pou)
    {f_T : Ed d → ℝ} (hf_cd : ContDiffOn ℝ 2 f_T (ball 0 (R_scale d N / 4)))
    (hf_cb : ∀ u ∈ closedBall z0 (2 * (d : ℝ) * W), ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f_T u‖ ≤ C_se * T ^ (-(k : ℤ)) * log (2 * T))
    (hf_dec : ∀ u ∈ extBox d z0 W, ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f_T u‖ ≤ C_se * T ^ (-(k : ℤ)) * log (2 * T) *
      exp (-(boxDistIn d (by omega) z0 W u) ^ 2 / (16384 * T ^ 2)))
    {C12_f : ℝ} (hch : CoarseCountHyp d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (R_scale d N / 16) (R_scale d N / 64) C12_f)
    (hC13 : ∀ (M_n : ℕ) (pts : Fin M_n → Ed d), (∀ p q, p ≠ q → c_sep d / 2 ≤ ‖pts p - pts q‖) →
      ∀ (R_dom R_max : ℝ), 1 ≤ R_max → CoarseCountHyp d M_n pts (ρ_sph d) R_dom R_max C12_f →
      ∀ (u : Fin (2 * d) → Ed d), (∀ l, ‖u l‖ = 1) → ∀ (c : Fin (2 * d) → ℝ) (cl : Fin (2 * d) → Bool)
        (z : Ed d) (t B : ℝ), 1 ≤ t → t ≤ R_max → ‖z‖ + 4 * t ≤ R_dom → 0 ≤ B →
      ∀ g : Ed d → ℝ, ContDiff ℝ 2 g → (∀ v : Ed d, t < ‖v - z‖ → g v = 0) →
        (∀ k ≤ 2, ∀ v : Ed d, ‖iteratedFDeriv ℝ k g v‖ ≤ B * t ^ (-(k : ℤ))) →
        |eucSigned d M_n pts (ρ_sph d) (PolyRegion d (2 * d) u c cl) g| ≤ C13 * B * t ^ (d - 1) * log (2 * t))
    (p : Fin d → ℤ) {u0 : Ed d} (hu0D : u0 ∈ extBox d z0 W)
    (hu0cp : ‖u0 - (T / (d : ℝ)) • latticePt d p‖ ≤ T) :
    |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (extBox d z0 W)
        (fun u => φ ((T / (d : ℝ))⁻¹ • (u - (T / (d : ℝ)) • latticePt d p)) * f_T u)| ≤
      (C13 * (4 * (C_pou * (d : ℝ) ^ 2) * (C_se * exp (1 / 16384)))) *
        T ^ (d - 1) * (log (2 * T)) ^ 2 * exp (-(boxDistIn d (by omega) z0 W u0) ^ 2 / (262144 * T ^ 2)) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega); have hT_pos : 0 < T := by linarith
  have hlogT_nn : 0 ≤ log (2 * T) := log_nonneg (by linarith)
  let D := extBox d z0 W
  have hD_sub_cb : D ⊆ closedBall z0 ((d : ℝ) * W) := extBox_subset_closedBall d (by omega) z0 (by linarith)
  have hcb_ball4 : ∀ u : Ed d, ‖u - z0‖ ≤ 4 * (d : ℝ) * W → u ∈ ball (0 : Ed d) (R / 4) := fun u hu => by
    rw [mem_ball, dist_zero_right]; have htri := norm_add_le (u - z0) z0; rw [sub_add_cancel] at htri
    dsimp only [R]; linarith [hz0, hu, htri, hR, show (0 : ℝ) ≤ (d : ℝ) * W by positivity]
  let a_s : ℝ := T / (d : ℝ)
  let cp : Ed d := a_s • latticePt d p
  let bp : Ed d → ℝ := fun u => φ (a_s⁻¹ • (u - cp))
  have hbp_cd : ContDiff ℝ 2 bp := (cd2 hφ_s).comp ((contDiff_id.sub contDiff_const).const_smul a_s⁻¹)
  have hu0z : ‖u0 - z0‖ ≤ (d : ℝ) * W := by simpa [mem_closedBall, dist_eq_norm] using hD_sub_cb hu0D
  have hcp_z : ‖cp - z0‖ ≤ 2 * (d : ℝ) * W := by
    have htri := norm_add_le (cp - u0) (u0 - z0); rw [sub_add_sub_cancel, norm_sub_rev cp u0] at htri
    dsimp only [cp, a_s] at htri; nlinarith [hd2, hTW, hu0z, hu0cp, htri]
  have hcp_dom : ‖cp‖ + 4 * T ≤ R / 16 := by
    have htri := norm_add_le (cp - z0) z0; rw [sub_add_cancel] at htri; dsimp only [R]; nlinarith [hd2, hTW, hz0, hcp_z, htri]
  let B_f : ℝ := C_se * exp (1 / 16384) * log (2 * T) * exp (-(boxDistIn d (by omega) z0 W u0) ^ 2 / (262144 * T ^ 2))
  have hBf_nn : 0 ≤ B_f := by dsimp [B_f]; positivity
  have hcd_prod : ContDiff ℝ 2 (fun u => bp u * f_T u) := contDiff_iff_contDiffAt.mpr fun u => by
    by_cases hu : ‖u - cp‖ < 5 * T / 4
    · have hu4 : u ∈ ball (0 : Ed d) (R / 4) := hcb_ball4 u (by
        have htri := norm_add_le (u - cp) (cp - z0); rw [sub_add_sub_cancel] at htri; nlinarith [hd2, hTW])
      exact hbp_cd.contDiffAt.mul (hf_cd.contDiffAt (isOpen_ball.mem_nhds hu4))
    · push Not at hu
      exact contDiffAt_const.congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds (show T < ‖u - cp‖ by linarith)] with v hv
        change T < ‖v - cp‖ at hv
        exact mul_eq_zero_of_left (pou_bump_eq_zero_of_norm_gt (by omega) hφ_supp hT_pos p hv) _)
  have hbd_prod : ∀ k ≤ 2, ∀ u : Ed d, ‖iteratedFDeriv ℝ k (fun v => bp v * f_T v) u‖ ≤
      (4 * (C_pou * (d : ℝ) ^ 2) * B_f) * T ^ (-(k : ℤ)) := fun k hk u => by
    by_cases hu1 : T < ‖u - cp‖
    · have hev : (fun v => bp v * f_T v) =ᶠ[𝓝 u] 0 := by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hu1] with v hv
        change T < ‖v - cp‖ at hv
        exact mul_eq_zero_of_left (pou_bump_eq_zero_of_norm_gt (by omega) hφ_supp hT_pos p hv) _
      rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev k, norm_zero]; positivity
    · push Not at hu1
      have hu_u0 : ‖u - u0‖ ≤ 2 * T := by
        have htri := norm_add_le (u - cp) (cp - u0); rw [sub_add_sub_cancel, norm_sub_rev cp u0] at htri; linarith
      have hu_cb2 : u ∈ closedBall z0 (2 * (d : ℝ) * W) := by
        rw [mem_closedBall, dist_eq_norm]; have htri := norm_add_le (u - u0) (u0 - z0); rw [sub_add_sub_cancel] at htri; nlinarith [hd2, hTW]
      have hu4 : u ∈ ball (0 : Ed d) (R / 4) := hcb_ball4 u (by rw [mem_closedBall, dist_eq_norm] at hu_cb2; nlinarith [hd2, hW1])
      have hf_u : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j f_T u‖ ≤ B_f * T ^ (-(j : ℤ)) := fun j hj => by
        set d0 := boxDistIn d (by omega) z0 W u0
        have hd0_nn : 0 ≤ d0 := boxDistIn_nonneg (by omega) hu0D
        by_cases hsm : d0 < 4 * T
        · have hexp : 1 ≤ exp (1 / 16384 : ℝ) * exp (-d0 ^ 2 / (262144 * T ^ 2)) := by
            rw [← exp_add]; refine one_le_exp ?_
            have hsq := pow_le_pow_left₀ hd0_nn hsm.le 2
            have hle : d0 ^ 2 / (262144 * T ^ 2) ≤ 1 / 16384 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            rw [neg_div]; linarith
          exact (hf_cb u hu_cb2 j hj).trans ((le_mul_of_one_le_right (by positivity) hexp).trans_eq (by dsimp [B_f]; ring))
        · push Not at hsm
          have huD : u ∈ D := mem_extBox_of_norm_lt_boxDistIn (by omega) hu0D (by linarith)
          have hdu : d0 / 2 ≤ boxDistIn d (by omega) z0 W u := by
            have hlip := boxDistIn_lipschitz (by omega) z0 W u0 u; rw [norm_sub_rev] at hlip; linarith
          have hsq : (d0 / 2) ^ 2 ≤ (boxDistIn d (by omega) z0 W u) ^ 2 := pow_le_pow_left₀ (by positivity) hdu 2
          have hneg : -(boxDistIn d (by omega) z0 W u) ^ 2 ≤ -(d0 / 2) ^ 2 := by linarith [hsq]
          have he1 : exp (-(boxDistIn d (by omega) z0 W u) ^ 2 / (16384 * T ^ 2)) ≤ exp (-d0 ^ 2 / (262144 * T ^ 2)) :=
            (exp_le_exp.mpr (div_le_div_of_nonneg_right hneg (by positivity))).trans
              (by rw [show -(d0 / 2) ^ 2 / (16384 * T ^ 2) = -d0 ^ 2 / (65536 * T ^ 2) by ring]
                  exact exp_neg_div_le (sq_nonneg d0) (by positivity) (by nlinarith [sq_nonneg T]))
          have he2 : 1 ≤ exp (1 / 16384 : ℝ) := one_le_exp (by norm_num)
          exact (hf_dec u huD j hj).trans ((mul_le_mul_of_nonneg_left he1 (by positivity)).trans
            ((le_mul_of_one_le_right (by positivity) he2).trans_eq (by dsimp [B_f]; ring)))
      exact norm_iteratedFDeriv_mul_pt_le hbp_cd.contDiffAt (hf_cd.contDiffAt (isOpen_ball.mem_nhds hu4))
        (by positivity) hBf_nn hT_pos
        (fun j hj => norm_iteratedFDeriv_pou_bump_le (by omega) hCpou_pos.le hφ_s hφ_bd hT_pos p hj u) hf_u hk
  obtain ⟨u_p, c_p, cl_p, hu_p, hD_poly⟩ := extBox_eq_polyRegion d z0 W
  have h13 := hC13 _ _ (chartPts_separation hd hN U hx) (R / 16) (R / 64) (by nlinarith [hd2, hW1, hdW]) hch
    u_p hu_p c_p cl_p cp T (4 * (C_pou * (d : ℝ) ^ 2) * B_f) hT1 (by nlinarith [hd2, hW1, hdW, hTW]) hcp_dom
    (by positivity) (fun u => bp u * f_T u) hcd_prod
    (fun u hu => mul_eq_zero_of_left (pou_bump_eq_zero_of_norm_gt (by omega) hφ_supp hT_pos p hu) _) hbd_prod
  rw [← hD_poly] at h13; exact h13.trans_eq (by dsimp [B_f]; ring)

private lemma P_shell_single_bounds (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_sh > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) (z0 : Ed d) {W T : ℝ},
        1 ≤ W → (d : ℝ) * W ≤ R_scale d N / 128 →
        ‖z0‖ + (8 * (d : ℝ)) * W ≤ R_scale d N / 16 →
        1 ≤ T → T ≤ W →
        let D := extBox d z0 W
        let K_T := ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1) ((2 * T) ^ (-2 : ℝ)) (T ^ (-2 : ℝ))
        let f_T : Ed d → ℝ := fun u => potOnSphVec d N x (eaMicroSph d N hd U D)ᶜ K_T (eaUnit d hd U ((R_scale d N)⁻¹ • u))
        IntegrableOn f_T D volume ∧
        (∀ u ∈ D, |f_T u| ≤ C_sh * log (2 * T)) ∧
        (∫ u in D, |f_T u| ∂volume ≤ C_sh * W ^ (d - 1) * T * log (2 * T)) ∧
        (|eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D f_T| ≤
          C_sh * W ^ (d - 1) * (log (2 * T)) ^ 2) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  obtain ⟨C_se, hCse_pos, hCse⟩ := shellK_ext_fderiv_bound d hd
  obtain ⟨C12_f, hC12f_pos, hC12f⟩ := chartPts_coarseCountHyp d hd
  obtain ⟨C13, hC13_pos, hC13⟩ := truncated_count_bound d hd (2 * d) (half_pos (c_sep_pos hd)) (ρ_sph_pos d) hC12f_pos
  obtain ⟨φ, C_pou, hCpou_pos, hφ_s, _, hφ_supp, hφ_bd, hφ_cov⟩ := exists_smooth_pou d (by omega)
  have h1s16 : 0 < 1 - exp (-(1 / 16384 : ℝ)) := by linarith [exp_lt_one_iff.mpr (show -(1 / 16384 : ℝ) < 0 by norm_num)]
  have h1s262 : 0 < 1 - exp (-(1 / 262144 : ℝ)) := by linarith [exp_lt_one_iff.mpr (show -(1 / 262144 : ℝ) < 0 by norm_num)]
  let C_int : ℝ := C_se * (2 * (d : ℝ) * (2 : ℝ) ^ (d - 1) * (1 + 1 / (1 - exp (-(1 / 16384 : ℝ)))))
  let C_1p : ℝ := C13 * (4 * (C_pou * (d : ℝ) ^ 2) * (C_se * exp (1 / 16384)))
  let C_grid : ℝ := 2 * (d : ℝ) * (2 : ℝ) ^ (d - 1) * (1 + 1 / (1 - exp (-(1 / 262144 : ℝ))))
  let C_sgn : ℝ := (((4 * d + 2 : ℕ) : ℝ) ^ d) * C_1p * C_grid
  let C_sh : ℝ := max C_se (max C_int C_sgn)
  refine ⟨C_sh, lt_of_lt_of_le hCse_pos (le_max_left _ _), fun {N} hN {x} hx U z0 {W T} hW1 hdW hz0 hT1 hTW => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega); have hT_pos : 0 < T := by linarith
  have hlogT_nn : 0 ≤ log (2 * T) := log_nonneg (by linarith)
  let D := extBox d z0 W; have hD_meas : MeasurableSet D := extBox_measurableSet d z0 W
  have hD_sub_cb : D ⊆ closedBall z0 ((d : ℝ) * W) := extBox_subset_closedBall d (by omega) z0 (by linarith)
  have hcb_ball4 : ∀ u : Ed d, ‖u - z0‖ ≤ 4 * (d : ℝ) * W → u ∈ ball (0 : Ed d) (R / 4) := fun u hu => by
    rw [mem_ball, dist_zero_right]; have htri := norm_add_le (u - z0) z0; rw [sub_add_cancel] at htri
    dsimp only [R]; linarith [hz0, hu, htri, hR, show (0 : ℝ) ≤ (d : ℝ) * W by positivity]
  obtain ⟨hf_cd, hf_cb, hf_dec⟩ := hCse hN hx U z0 hW1 hdW hz0 hT1 hTW
  let K_T := ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1) ((2 * T) ^ (-2 : ℝ)) (T ^ (-2 : ℝ))
  let f_T : Ed d → ℝ := fun u => potOnSphVec d N x (eaMicroSph d N hd U D)ᶜ K_T (eaUnit d hd U (R⁻¹ • u))
  change ContDiffOn ℝ 2 f_T (ball 0 (R / 4)) at hf_cd
  change ∀ u ∈ closedBall z0 (2 * (d : ℝ) * W), ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f_T u‖ ≤ C_se * T ^ (-(k : ℤ)) * log (2 * T) at hf_cb
  change ∀ u ∈ D, ∀ k ≤ 2, ‖iteratedFDeriv ℝ k f_T u‖ ≤ C_se * T ^ (-(k : ℤ)) * log (2 * T) * exp (-(boxDistIn d (by omega) z0 W u) ^ 2 / (16384 * T ^ 2)) at hf_dec
  have hf_int : IntegrableOn f_T D volume :=
    ((hf_cd.continuousOn.mono fun u hu => hcb_ball4 u (by rw [mem_closedBall, dist_eq_norm] at hu; nlinarith [hd2, hW1])).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set hD_sub_cb
  have hf_pt : ∀ u ∈ D, |f_T u| ≤ C_se * log (2 * T) := fun u hu => by
    have h0 := hf_cb u (closedBall_subset_closedBall (by nlinarith [hd2, hW1]) (hD_sub_cb hu)) 0 (by omega)
    simpa [f_T, K_T, R, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
  have hf_L1 : ∫ u in D, |f_T u| ∂volume ≤ C_int * W ^ (d - 1) * T * log (2 * T) := by
    have hbd_u : ∀ u ∈ D, |f_T u| ≤ (C_se * log (2 * T)) * exp (-(1 / 16384 : ℝ) * (boxDistIn d (by omega) z0 W u) ^ 2 / T ^ 2) := fun u hu => by
      have h0 := hf_dec u hu 0 (by omega)
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at h0
      exact h0.trans_eq (by ring)
    have hcont_exp : Continuous (fun u => (C_se * log (2 * T)) * exp (-(1 / 16384 : ℝ) * (boxDistIn d (by omega) z0 W u) ^ 2 / T ^ 2)) := by
      have hc_d : Continuous (boxDistIn d (by omega) z0 W) := continuous_iff_continuousAt.mpr fun u => by
        rw [Metric.continuousAt_iff]; intro ε hε; refine ⟨ε, hε, fun v hv => ?_⟩
        rw [Real.dist_eq, abs_lt]; rw [dist_eq_norm] at hv
        have h1 := boxDistIn_lipschitz (by omega) z0 W u v; have h2 := boxDistIn_lipschitz (by omega) z0 W v u
        rw [norm_sub_rev] at h1; exact ⟨by linarith, by linarith⟩
      fun_prop
    have hint_exp : IntegrableOn (fun u => (C_se * log (2 * T)) * exp (-(1 / 16384 : ℝ) * (boxDistIn d (by omega) z0 W u) ^ 2 / T ^ 2)) D volume :=
      (hcont_exp.continuousOn.integrableOn_compact (isCompact_closedBall z0 ((d : ℝ) * W))).mono_set hD_sub_cb
    calc ∫ u in D, |f_T u| ∂volume
        ≤ ∫ u in D, (C_se * log (2 * T)) * exp (-(1 / 16384 : ℝ) * (boxDistIn d (by omega) z0 W u) ^ 2 / T ^ 2) ∂volume :=
          setIntegral_mono_on hf_int.abs hint_exp hD_meas hbd_u
      _ = (C_se * log (2 * T)) * ∫ u in D, exp (-(1 / 16384 : ℝ) * (boxDistIn d (by omega) z0 W u) ^ 2 / T ^ 2) ∂volume := integral_const_mul _ _
      _ ≤ (C_se * log (2 * T)) * ((2 * (d : ℝ) * (2 : ℝ) ^ (d - 1) * (1 + 1 / (1 - exp (-(1 / 16384 : ℝ))))) * W ^ (d - 1) * T) :=
          mul_le_mul_of_nonneg_left (integral_extBox_exp_neg_sq_le (by omega) (by norm_num) z0 hT_pos hTW) (by positivity)
      _ = C_int * W ^ (d - 1) * T * log (2 * T) := by dsimp [C_int]; ring
  have hf_sgn : |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D f_T| ≤ C_sgn * W ^ (d - 1) * (log (2 * T)) ^ 2 := by
    let a_s : ℝ := T / (d : ℝ); have has_pos : 0 < a_s := by positivity
    obtain ⟨G, _, hG_sum, _⟩ := hφ_cov a_s ((d : ℝ) * W) z0 has_pos (by positivity)
    let cp : (Fin d → ℤ) → Ed d := fun p => a_s • latticePt d p
    let bp : (Fin d → ℤ) → Ed d → ℝ := fun p u => φ (a_s⁻¹ • (u - cp p))
    have hbp_cd : ∀ p, ContDiff ℝ 2 (bp p) := fun p => (cd2 hφ_s).comp ((contDiff_id.sub contDiff_const).const_smul a_s⁻¹)
    have hbp_int : ∀ p ∈ G, IntegrableOn (fun u => bp p u * f_T u) D volume := fun p _ =>
      (((hbp_cd p).continuous.continuousOn.mul (hf_cd.continuousOn.mono fun u hu => hcb_ball4 u (by rw [mem_closedBall, dist_eq_norm] at hu; nlinarith [hd2, hW1]))).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set hD_sub_cb
    have hdecomp : eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D f_T =
        ∑ p ∈ G, eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D (fun u => bp p u * f_T u) := by
      rw [eucSigned_congr hD_meas (g := fun u => ∑ p ∈ G, bp p u * f_T u) fun u hu => by
        dsimp only [bp, cp, latticePt]; rw [← Finset.sum_mul, hG_sum u (hD_sub_cb hu), one_mul],
        eucSigned_finset_sum G (fun p u => bp p u * f_T u) hbp_int]
    classical
    let Act := G.filter fun p => ∃ u ∈ D, ‖u - cp p‖ ≤ T
    have hsum_act : |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D f_T| ≤
        ∑ p ∈ Act, |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D (fun u => bp p u * f_T u)| := by
      rw [hdecomp]
      have hfilt : ∑ p ∈ G, eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D (fun u => bp p u * f_T u) =
          ∑ p ∈ Act, eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D (fun u => bp p u * f_T u) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ G) fun p hpG hpA => ?_
        have hgt : ∀ u ∈ D, T < ‖u - cp p‖ := by
          intro u hu; by_contra hle; push Not at hle; exact hpA (Finset.mem_filter.mpr ⟨hpG, u, hu, hle⟩)
        rw [eucSigned_congr hD_meas (g := fun _ => 0) fun u hu =>
          mul_eq_zero_of_left (pou_bump_eq_zero_of_norm_gt (by omega) hφ_supp hT_pos p (hgt u hu)) _]
        simp [eucSigned]
      rw [hfilt]; exact Finset.abs_sum_le_sum_abs _ _
    let wit : (Fin d → ℤ) → Ed d := fun p => if h : ∃ u ∈ D, ‖u - cp p‖ ≤ T then Classical.choose h else z0
    have hwit : ∀ p ∈ Act, wit p ∈ D ∧ ‖wit p - cp p‖ ≤ T := fun p hp => by
      have h := (Finset.mem_filter.mp hp).2; simp only [wit, h, ↓reduceDIte]; exact Classical.choose_spec h
    let K := ⌈W / T⌉₊
    let Grid : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d => Finset.range K
    obtain ⟨hcov, hlay, _⟩ := extBox_grid_layer_props (by omega) z0 hT_pos hTW
    let cellBumps : (Fin d → ℕ) → Finset (Fin d → ℤ) := fun q => Act.filter fun p => wit p ∈ gridCell d z0 T q
    have hcov_act : Act ⊆ Grid.biUnion cellBumps := fun p hp => by
      obtain ⟨q, hq, hqc⟩ := hcov (wit p) (hwit p hp).1
      exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hp, hqc⟩⟩
    have hcell_bd : ∀ q ∈ Grid, ∑ p ∈ cellBumps q, |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D (fun u => bp p u * f_T u)| ≤
        ((((4 * d + 2 : ℕ) : ℝ) ^ d) * C_1p * T ^ (d - 1) * (log (2 * T)) ^ 2) *
          exp (-(1 / 262144 : ℝ) * (((gridLayer d (by omega) K q - 1 : ℕ) : ℝ) ^ 2)) := fun q hq => by
      let m_q : Fin d → ℤ := fun i => ⌊(z0.ofLp i + (q i : ℝ) * T) / a_s⌋
      let BoxZ : Finset (Fin d → ℤ) := Fintype.piFinset fun i => Finset.Icc (m_q i - 2 * (d : ℤ)) (m_q i + 2 * (d : ℤ) + 1)
      have hsub_Z : cellBumps q ⊆ BoxZ := fun p hp => by
        have hpA : p ∈ Act := (Finset.mem_filter.mp hp).1
        have hpc : wit p ∈ gridCell d z0 T q := (Finset.mem_filter.mp hp).2
        rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
        have h1 := hpc i
        have h2 : |(wit p).ofLp i - a_s * (p i : ℝ)| ≤ T := by
          have hc := PiLp.norm_apply_le (wit p - cp p) i
          simpa [PiLp.sub_apply, cp, latticePt, Real.norm_eq_abs] using hc.trans (hwit p hpA).2
        rw [abs_le] at h2
        have h3 : |a_s * (p i : ℝ) - (z0.ofLp i + (q i : ℝ) * T)| ≤ 2 * T := by rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        have h4 : |(p i : ℝ) - (z0.ofLp i + (q i : ℝ) * T) / a_s| ≤ 2 * (d : ℝ) := by
          rw [show (p i : ℝ) - (z0.ofLp i + (q i : ℝ) * T) / a_s = (a_s * (p i : ℝ) - (z0.ofLp i + (q i : ℝ) * T)) / a_s by field_simp [has_pos.ne'],
            abs_div, abs_of_pos has_pos, div_le_iff₀ has_pos]
          exact h3.trans_eq (by dsimp [a_s]; field_simp [show (d : ℝ) ≠ 0 by positivity])
        rw [abs_le] at h4
        have hfl1 : (m_q i : ℝ) ≤ (z0.ofLp i + (q i : ℝ) * T) / a_s := Int.floor_le _
        have hfl2 : (z0.ofLp i + (q i : ℝ) * T) / a_s < (m_q i : ℝ) + 1 := Int.lt_floor_add_one _
        exact ⟨by exact_mod_cast (by push_cast; linarith : ((m_q i - 2 * (d : ℤ) : ℤ) : ℝ) ≤ (p i : ℝ)),
               by exact_mod_cast (by push_cast; linarith : (p i : ℝ) ≤ ((m_q i + 2 * (d : ℤ) + 1 : ℤ) : ℝ))⟩
      have hcard_Z : (BoxZ.card : ℝ) = ((4 * d + 2 : ℕ) : ℝ) ^ d := by
        dsimp only [BoxZ]; rw [Fintype.card_piFinset]
        have heach : ∀ i : Fin d, (Finset.Icc (m_q i - 2 * (d : ℤ)) (m_q i + 2 * (d : ℤ) + 1)).card = 4 * d + 2 := fun i => by
          rw [Int.card_Icc]; omega
        simp_rw [heach, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; push_cast; rfl
      have hcard_le : ((cellBumps q).card : ℝ) ≤ ((4 * d + 2 : ℕ) : ℝ) ^ d :=
        hcard_Z ▸ (by exact_mod_cast Finset.card_le_card hsub_Z)
      have hterm_p : ∀ p ∈ cellBumps q, |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D (fun u => bp p u * f_T u)| ≤
          C_1p * T ^ (d - 1) * (log (2 * T)) ^ 2 * exp (-(1 / 262144 : ℝ) * (((gridLayer d (by omega) K q - 1 : ℕ) : ℝ) ^ 2)) := fun p hp => by
        have hpA := (Finset.mem_filter.mp hp).1
        have hpc := (Finset.mem_filter.mp hp).2
        have hlay_p := hlay q hq (wit p) ⟨hpc, (hwit p hpA).1⟩
        have hbb := P_shell_bump_bound hd hN hx U z0 hW1 hdW hz0 hT1 hTW hCse_pos hCpou_pos hφ_s hφ_supp hφ_bd
          hf_cd hf_cb hf_dec (hC12f hN U hx) hC13 p (hwit p hpA).1 (hwit p hpA).2
        refine hbb.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
        have hsq := pow_le_pow_left₀ (by positivity) hlay_p 2
        rw [show -(1 / 262144 : ℝ) * (((gridLayer d (by omega) K q - 1 : ℕ) : ℝ) ^ 2) =
          -((((gridLayer d (by omega) K q - 1 : ℕ) : ℝ) * T) ^ 2) / (262144 * T ^ 2) by field_simp [hT_pos.ne']]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc _ ≤ ((cellBumps q).card : ℝ) * (C_1p * T ^ (d - 1) * (log (2 * T)) ^ 2 * exp (-(1 / 262144 : ℝ) * (((gridLayer d (by omega) K q - 1 : ℕ) : ℝ) ^ 2))) := by
            refine (Finset.sum_le_sum hterm_p).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := (mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq (by ring)
    have hWT_pow : T ^ (d - 1) * (W / T) ^ (d - 1) = W ^ (d - 1) := by rw [← mul_pow]; congr 1; field_simp [hT_pos.ne']
    calc |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D f_T|
        ≤ ∑ p ∈ Grid.biUnion cellBumps, |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D (fun u => bp p u * f_T u)| :=
          hsum_act.trans (Finset.sum_le_sum_of_subset_of_nonneg hcov_act fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ q ∈ Grid, ∑ p ∈ cellBumps q, |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D (fun u => bp p u * f_T u)| :=
          finset_sum_biUnion_le fun _ => abs_nonneg _
      _ ≤ ((((4 * d + 2 : ℕ) : ℝ) ^ d) * C_1p * T ^ (d - 1) * (log (2 * T)) ^ 2) *
            ∑ q ∈ Grid, exp (-(1 / 262144 : ℝ) * (((gridLayer d (by omega) K q - 1 : ℕ) : ℝ) ^ 2)) :=
          (Finset.sum_le_sum hcell_bd).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ ((((4 * d + 2 : ℕ) : ℝ) ^ d) * C_1p * T ^ (d - 1) * (log (2 * T)) ^ 2) * (C_grid * (W / T) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left (sum_grid_exp_le (by omega) (by norm_num) z0 hT_pos hTW) (by positivity)
      _ = C_sgn * (T ^ (d - 1) * (W / T) ^ (d - 1)) * (log (2 * T)) ^ 2 := by dsimp [C_sgn]; ring
      _ = C_sgn * W ^ (d - 1) * (log (2 * T)) ^ 2 := by rw [hWT_pow]
  refine ⟨hf_int, fun u hu => (hf_pt u hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogT_nn),
    hf_L1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)) hT_pos.le) hlogT_nn),
    hf_sgn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)) (sq_nonneg _))⟩

private lemma P_shells_sum_bounds (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_ss > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) (z0 : Ed d) {W : ℝ},
        1 ≤ W → (d : ℝ) * W ≤ R_scale d N / 128 →
        ‖z0‖ + (8 * (d : ℝ)) * W ≤ R_scale d N / 16 →
        let D := extBox d z0 W
        let J_W := Nat.clog 2 ⌈W⌉₊
        let P_shells : Ed d → ℝ := fun u => ∑ j ∈ Finset.range J_W,
          potOnSphVec d N x (eaMicroSph d N hd U D)ᶜ
            (ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ)))
            (eaUnit d hd U ((R_scale d N)⁻¹ • u))
        IntegrableOn P_shells D volume ∧
        (∀ u ∈ D, |P_shells u| ≤ C_ss * (log (2 * W)) ^ 2) ∧
        (∫ u in D, |P_shells u| ∂volume ≤ C_ss * W ^ d * log (2 * W)) ∧
        (|eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D P_shells| ≤
          C_ss * W ^ (d - 1) * (log (2 * W)) ^ 3) := by
  obtain ⟨C_sh, hCsh_pos, hCsh⟩ := P_shell_single_bounds d hd
  have hlog2_pos : 0 < log 2 := log_pos (by norm_num)
  let C_ss : ℝ := max (C_sh / log 2) (2 * C_sh)
  refine ⟨C_ss, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {N} hN {x} hx U z0 {W} hW1 hdW hz0 => ?_⟩
  let D := extBox d z0 W; let J_W := Nat.clog 2 ⌈W⌉₊
  have hJW_bds := dyadic_clog_bounds zero_lt_one (by linarith : 0 < W) (by linarith : 1 ≤ 2 * W)
  simp only [div_one, mul_one] at hJW_bds
  have hJW_le : (J_W : ℝ) ≤ log (2 * W) / log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hlog := log_le_log (pow_pos two_pos J_W) hJW_bds.2
    rwa [log_pow] at hlog
  have hTj_le : ∀ j ∈ Finset.range J_W, 1 ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ W := fun j hj => by
    have hj_lt : j < J_W := Finset.mem_range.mp hj
    have hceil_gt1 : 1 < ⌈W⌉₊ := by
      by_contra hle; push Not at hle
      have hge1 : 1 ≤ ⌈W⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
      have heq : ⌈W⌉₊ = 1 := by omega
      have : J_W = 0 := by dsimp [J_W]; rw [heq]; simp
      omega
    have hnat : 2 ^ j ≤ ⌈W⌉₊ - 1 := (Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ J_W - 1)).trans
      (Nat.le_sub_one_of_lt (Nat.pow_pred_clog_lt_self 2 hceil_gt1))
    have hcast : ((2 ^ j : ℕ) : ℝ) ≤ ((⌈W⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ ⌈W⌉₊), Nat.cast_one] at hcast
    exact ⟨one_le_pow₀ (by norm_num), hcast.trans (Nat.ceil_lt_add_one (by linarith : 0 ≤ W) |> fun h => by linarith)⟩
  let fj : ℕ → Ed d → ℝ := fun j u => potOnSphVec d N x (eaMicroSph d N hd U D)ᶜ
    (ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ)))
    (eaUnit d hd U ((R_scale d N)⁻¹ • u))
  have hterm : ∀ j ∈ Finset.range J_W, IntegrableOn (fj j) D volume ∧
      (∀ u ∈ D, |fj j u| ≤ C_sh * log (2 * (2 : ℝ) ^ j)) ∧
      (∫ u in D, |fj j u| ∂volume ≤ C_sh * W ^ (d - 1) * (2 : ℝ) ^ j * log (2 * (2 : ℝ) ^ j)) ∧
      (|eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D (fj j)| ≤
        C_sh * W ^ (d - 1) * (log (2 * (2 : ℝ) ^ j)) ^ 2) := fun j hj => by
    have h1 := hCsh hN hx U z0 hW1 hdW hz0 (hTj_le j hj).1 (hTj_le j hj).2
    simpa only [fj, pow_succ'] using h1
  have hlogW_nn : 0 ≤ log (2 * W) := log_nonneg (by linarith)
  have hInt : IntegrableOn (fun u => ∑ j ∈ Finset.range J_W, fj j u) D volume := integrable_finsetSum _ fun j hj => (hterm j hj).1
  refine ⟨hInt, fun u hu => ?_, ?_, ?_⟩
  · calc |∑ j ∈ Finset.range J_W, fj j u| ≤ ∑ j ∈ Finset.range J_W, |fj j u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range J_W, (C_sh * log (2 * W)) := Finset.sum_le_sum fun j hj =>
            ((hterm j hj).2.1 u hu).trans (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by linarith [(hTj_le j hj).2])) hCsh_pos.le)
      _ = (J_W : ℝ) * (C_sh * log (2 * W)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (log (2 * W) / log 2) * (C_sh * log (2 * W)) := mul_le_mul_of_nonneg_right hJW_le (by positivity)
      _ = (C_sh / log 2) * (log (2 * W)) ^ 2 := by ring
      _ ≤ C_ss * (log (2 * W)) ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have hsum_pow : ∑ j ∈ Finset.range J_W, (2 : ℝ) ^ j ≤ 2 * W := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; linarith [hJW_bds.2]
    have hL1_each : ∀ j ∈ Finset.range J_W, ∫ u in D, |fj j u| ∂volume ≤ (C_sh * W ^ (d - 1) * log (2 * W)) * (2 : ℝ) ^ j := fun j hj =>
      ((hterm j hj).2.2.1.trans (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (show 2 * (2 : ℝ) ^ j ≤ 2 * W by linarith [(hTj_le j hj).2])) (by positivity))).trans_eq (by ring)
    have hint_abs : IntegrableOn (fun u => ∑ j ∈ Finset.range J_W, |fj j u|) D volume := integrable_finsetSum _ fun j hj => (hterm j hj).1.abs
    calc ∫ u in D, |∑ j ∈ Finset.range J_W, fj j u| ∂volume
        ≤ ∫ u in D, (∑ j ∈ Finset.range J_W, |fj j u|) ∂volume :=
          setIntegral_mono_on hInt.abs hint_abs (extBox_measurableSet d z0 W) fun u _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range J_W, ∫ u in D, |fj j u| ∂volume := integral_sum_finset _ fun j hj => (hterm j hj).1.abs
      _ ≤ (C_sh * W ^ (d - 1) * log (2 * W)) * ∑ j ∈ Finset.range J_W, (2 : ℝ) ^ j := (Finset.sum_le_sum hL1_each).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ (C_sh * W ^ (d - 1) * log (2 * W)) * (2 * W) := mul_le_mul_of_nonneg_left hsum_pow (by positivity)
      _ = (2 * C_sh) * W ^ d * log (2 * W) := by rw [show W ^ d = W ^ (d - 1) * W by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]; ring
      _ ≤ C_ss * W ^ d * log (2 * W) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hlogW_nn
  · rw [eucSigned_finset_sum (Finset.range J_W) fj fun j hj => (hterm j hj).1]
    calc |∑ j ∈ Finset.range J_W, eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D (fj j)|
        ≤ ∑ j ∈ Finset.range J_W, |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D (fj j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range J_W, (C_sh * W ^ (d - 1) * (log (2 * W)) ^ 2) := Finset.sum_le_sum fun j hj =>
            (hterm j hj).2.2.2.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (log_nonneg (by linarith [(hTj_le j hj).1])) (log_le_log (by positivity) (by linarith [(hTj_le j hj).2])) 2) (by positivity))
      _ = (J_W : ℝ) * (C_sh * W ^ (d - 1) * (log (2 * W)) ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (log (2 * W) / log 2) * (C_sh * W ^ (d - 1) * (log (2 * W)) ^ 2) := mul_le_mul_of_nonneg_right hJW_le (by positivity)
      _ = (C_sh / log 2) * W ^ (d - 1) * (log (2 * W)) ^ 3 := by ring
      _ ≤ C_ss * W ^ (d - 1) * (log (2 * W)) ^ 3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)

/-- Eq. (16) (Exterior Potential Bounds on Microscopic Boxes, Section 12). -/
theorem extPot_bounds_eq16 (d : ℕ) (hd : 2 ≤ d) :
    ∃ C16 > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) (z0 : Ed d) {W : ℝ},
        1 ≤ W → (d : ℝ) * W ≤ R_scale d N / 128 →
        ‖z0‖ + (8 * (d : ℝ)) * W ≤ R_scale d N / 16 →
        let D := extBox d z0 W
        IntegrableOn (extPot d N hd U x D) D volume ∧
        (∀ u ∈ D, -(C16 * (Real.log (2 * W)) ^ 2) ≤ extPot d N hd U x D u) ∧
        (∫ u in D, |extPot d N hd U x D u| ∂volume ≤ C16 * W ^ d * (Real.log (2 * W)) ^ 2) ∧
        (|eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D
            (extPot d N hd U x D)| ≤ C16 * W ^ (d - 1) * (Real.log (2 * W)) ^ 3) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hs : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  obtain ⟨C_near, hCn_pos, hCn⟩ := P_near_bounds d hd
  obtain ⟨C_ss, hCss_pos, hCss⟩ := P_shells_sum_bounds d hd
  obtain ⟨C_t, hCt_pos, hCt⟩ := P_tail_bounds d hd
  have hlog2_pos : 0 < log 2 := log_pos (by norm_num)
  let C16 : ℝ := C_near / (log 2) ^ 3 + C_ss / log 2 + C_t / log 2 + C_near / (log 2) ^ 2 + C_ss + C_t
  refine ⟨C16, by positivity, fun {N} hN {x} hx U z0 {W} hW1 hdW hz0 => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega)
  let D := extBox d z0 W; have hD_meas : MeasurableSet D := extBox_measurableSet d z0 W
  let D_sph := eaMicroSph d N hd U D
  let J_W := Nat.clog 2 ⌈W⌉₊; let L_W : ℝ := (2 : ℝ) ^ J_W
  have hLW_pos : 0 < L_W := by dsimp [L_W]; positivity
  let P_near : Ed d → ℝ := fun u => potOnSph d N x D_sphᶜ (ShortKernel.shortK ((d : ℝ) - 1) 1) (eaUnit d hd U (R⁻¹ • u))
  let P_shells : Ed d → ℝ := fun u => ∑ j ∈ Finset.range J_W, potOnSphVec d N x D_sphᶜ
    (ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ))) (eaUnit d hd U (R⁻¹ • u))
  let P_tail : Ed d → ℝ := fun u => potOnSphVec d N x D_sphᶜ (ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W) (eaUnit d hd U (R⁻¹ • u))
  obtain ⟨hPn_int, hPn_lb, hPn_L1, hPn_sgn⟩ := hCn hN hx U z0 hW1 hdW hz0
  obtain ⟨hPs_int, hPs_pt, hPs_L1, hPs_sgn⟩ := hCss hN hx U z0 hW1 hdW hz0
  obtain ⟨hPt_int, hPt_pt, hPt_L1, hPt_sgn⟩ := hCt hN hx U z0 hW1 hdW hz0
  change IntegrableOn P_near D volume at hPn_int
  change IntegrableOn P_shells D volume at hPs_int
  change IntegrableOn P_tail D volume at hPt_int
  have hsplit_D : ∀ u ∈ D, extPot d N hd U x D u = P_near u + P_shells u + P_tail u := fun u hu => by
    have hu_le2 : ‖u‖ ≤ R / 2 := by
      have hcb : ‖u - z0‖ ≤ (d : ℝ) * W := by simpa [mem_closedBall, dist_eq_norm] using extBox_subset_closedBall d (by omega) z0 (by linarith) hu
      have htri := norm_add_le (u - z0) z0; rw [sub_add_cancel] at htri; nlinarith [hd2, hW1, hdW, hz0]
    have hu'_le : ‖R⁻¹ • u‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      exact (mul_le_mul_of_nonneg_left hu_le2 (inv_nonneg.mpr hR.le)).trans_eq (by field_simp [hR.ne'])
    let yu : Sphere d := eaUnitSphere d hd U (R⁻¹ • u)
    have hyu : yu.1 = eaUnit d hd U (R⁻¹ • u) := eaUnitSphere_val_of_le d hd U hu'_le
    have hyu_in : yu ∈ D_sph := ⟨R⁻¹ • u, ⟨u, hu, rfl⟩, hyu.symm⟩
    have hpos_out : ∀ ζ ∈ D_sphᶜ, 0 < R * ‖yu.1 - ζ.1‖ := fun ζ hζ =>
      mul_pos hR (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hζ (Subtype.ext h ▸ hyu_in)))
    have hsum_eq : (∑ j ∈ (letI := Classical.decPred (fun j : Fin N => x j ∈ D_sph); Finset.univ.filter (fun j => x j ∉ D_sph)),
          (R * ‖yu.1 - (x j).1‖) ^ (-((d : ℝ) - 1))) =
        (∑ j ∈ (letI := Classical.decPred (fun j : Fin N => x j ∈ D_sphᶜ); Finset.univ.filter (fun j => x j ∈ D_sphᶜ)),
          ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖yu.1 - (x j).1‖)) +
        (∑ k ∈ Finset.range J_W, ∑ j ∈ (letI := Classical.decPred (fun j : Fin N => x j ∈ D_sphᶜ); Finset.univ.filter (fun j => x j ∈ D_sphᶜ)),
          ShortKernel.shellK ((d : ℝ) - 1) (((2 : ℝ) ^ (k + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ k) ^ (-2 : ℝ)) (R * ‖yu.1 - (x j).1‖)) +
        (∑ j ∈ (letI := Classical.decPred (fun j : Fin N => x j ∈ D_sphᶜ); Finset.univ.filter (fun j => x j ∈ D_sphᶜ)),
          ShortKernel.tailK ((d : ℝ) - 1) L_W (R * ‖yu.1 - (x j).1‖)) := by
      have hfilt_eq : (letI := Classical.decPred (fun j : Fin N => x j ∈ D_sph); Finset.univ.filter (fun j => x j ∉ D_sph)) =
          (letI := Classical.decPred (fun j : Fin N => x j ∈ D_sphᶜ); Finset.univ.filter (fun j => x j ∈ D_sphᶜ)) := by ext j; simp
      rw [hfilt_eq]
      have hpt : ∀ j ∈ (letI := Classical.decPred (fun j : Fin N => x j ∈ D_sphᶜ); Finset.univ.filter (fun j => x j ∈ D_sphᶜ)),
          (R * ‖yu.1 - (x j).1‖) ^ (-((d : ℝ) - 1)) =
            ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖yu.1 - (x j).1‖) +
            (∑ k ∈ Finset.range J_W, ShortKernel.shellK ((d : ℝ) - 1) (((2 : ℝ) ^ (k + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ k) ^ (-2 : ℝ)) (R * ‖yu.1 - (x j).1‖)) +
            ShortKernel.tailK ((d : ℝ) - 1) L_W (R * ‖yu.1 - (x j).1‖) := fun j hj => by
        let := Classical.decPred (fun j : Fin N => x j ∈ D_sphᶜ)
        exact rpow_eq_shortK_add_shells_add_tailK hs (hpos_out (x j) (Finset.mem_filter.mp hj).2) J_W
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
    have hint_sh : ∀ k ∈ Finset.range J_W, IntegrableOn (fun ζ : Sphere d =>
        ShortKernel.shellK ((d : ℝ) - 1) (((2 : ℝ) ^ (k + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ k) ^ (-2 : ℝ)) (R * ‖yu.1 - ζ.1‖)) D_sphᶜ (σ d) := fun k _ => by
      have ha : 0 < ((2 : ℝ) ^ (k + 1)) ^ (-2 : ℝ) := rpow_pos_of_pos (by positivity) _
      have hab : ((2 : ℝ) ^ (k + 1)) ^ (-2 : ℝ) ≤ ((2 : ℝ) ^ k) ^ (-2 : ℝ) := by
        rw [ShortKernel.rpow_neg_two_eq_inv_sq (by positivity), ShortKernel.rpow_neg_two_eq_inv_sq (by positivity)]
        exact inv_anti₀ (sq_pos_of_pos (by positivity)) (pow_le_pow_left₀ (by positivity) (by rw [pow_succ']; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]) 2)
      have hc : Continuous (fun ζ : Sphere d => ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1) (((2 : ℝ) ^ (k + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ k) ^ (-2 : ℝ)) (R • (yu.1 - ζ.1))) :=
        (ShortKernel.shellKVec_contDiff_infty hs ha hab).continuous.comp ((continuous_const.sub continuous_subtype_val).const_smul R)
      simpa [ShortKernel.shellKVec, norm_smul, Real.norm_eq_abs, abs_of_pos hR] using (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
    have hint_tail : IntegrableOn (fun ζ : Sphere d => ShortKernel.tailK ((d : ℝ) - 1) L_W (R * ‖yu.1 - ζ.1‖)) D_sphᶜ (σ d) := by
      have hc : Continuous (fun ζ : Sphere d => ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W (R • (yu.1 - ζ.1))) :=
        (ShortKernel.tailKVec_contDiff_infty hs hLW_pos).continuous.comp ((continuous_const.sub continuous_subtype_val).const_smul R)
      simpa [ShortKernel.tailKVec, norm_smul, Real.norm_eq_abs, abs_of_pos hR] using (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
    have hint_short : IntegrableOn (fun ζ : Sphere d => ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖yu.1 - ζ.1‖)) D_sphᶜ (σ d) :=
      (shortK_sphere_integrable (N := N) hd (by omega) yu).integrableOn
    have hint_eq : ∫ ζ in D_sphᶜ, (R * ‖yu.1 - ζ.1‖) ^ (-((d : ℝ) - 1)) ∂(σ d) =
        (∫ ζ in D_sphᶜ, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖yu.1 - ζ.1‖) ∂(σ d)) +
        (∑ k ∈ Finset.range J_W, ∫ ζ in D_sphᶜ, ShortKernel.shellK ((d : ℝ) - 1) (((2 : ℝ) ^ (k + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ k) ^ (-2 : ℝ)) (R * ‖yu.1 - ζ.1‖) ∂(σ d)) +
        (∫ ζ in D_sphᶜ, ShortKernel.tailK ((d : ℝ) - 1) L_W (R * ‖yu.1 - ζ.1‖) ∂(σ d)) := by
      have hD_sub4 : D ⊆ ball 0 (R / 4) := fun v hv => by
        rw [mem_ball, dist_zero_right]
        have hcb : ‖v - z0‖ ≤ (d : ℝ) * W := by simpa [mem_closedBall, dist_eq_norm] using extBox_subset_closedBall d (by omega) z0 (by linarith) hv
        have htri := norm_add_le (v - z0) z0; rw [sub_add_cancel] at htri; dsimp only [R]; nlinarith [hd2, hW1, hdW, hz0, hcb, htri]
      have hDsph_m : MeasurableSet D_sph := measurableSet_eaMicroSph d N hd (by omega) U hD_meas (hD_sub4.trans (ball_subset_ball (by linarith)))
      have hint_sum_sh : IntegrableOn (fun ζ : Sphere d => ∑ k ∈ Finset.range J_W, ShortKernel.shellK ((d : ℝ) - 1)
          (((2 : ℝ) ^ (k + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ k) ^ (-2 : ℝ)) (R * ‖yu.1 - ζ.1‖)) D_sphᶜ (σ d) :=
        integrable_finsetSum _ hint_sh
      have hint_12 : IntegrableOn (fun ζ : Sphere d => ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖yu.1 - ζ.1‖) +
          ∑ k ∈ Finset.range J_W, ShortKernel.shellK ((d : ℝ) - 1) (((2 : ℝ) ^ (k + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ k) ^ (-2 : ℝ)) (R * ‖yu.1 - ζ.1‖)) D_sphᶜ (σ d) :=
        hint_short.add hint_sum_sh
      rw [setIntegral_congr_fun hDsph_m.compl fun ζ hζ => rpow_eq_shortK_add_shells_add_tailK hs (hpos_out ζ hζ) J_W,
        integral_add hint_12 hint_tail, integral_add hint_short hint_sum_sh, integral_sum_finset _ hint_sh]
    dsimp only [extPot, extPotSph, P_near, P_shells, P_tail, potOnSph, potOnSphVec]
    rw [← hyu]
    simp only [ShortKernel.shellKVec, ShortKernel.tailKVec, norm_smul, Real.norm_eq_abs, abs_of_pos (R_scale_pos (by omega : 1 ≤ N)), Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_eq, hint_eq]; ring
  have hInt : IntegrableOn (extPot d N hd U x D) D volume :=
    ((hPn_int.add hPs_int).add hPt_int).congr_fun (fun u hu => (hsplit_D u hu).symm) hD_meas
  have hlogW_ge : log 2 ≤ log (2 * W) := log_le_log (by norm_num) (by linarith)
  have hlogW_nn : 0 ≤ log (2 * W) := by linarith
  have hl1 : (1 : ℝ) ≤ log (2 * W) / log 2 := (one_le_div hlog2_pos).mpr hlogW_ge
  have hl2 : (1 : ℝ) ≤ (log (2 * W)) ^ 2 / (log 2) ^ 2 := by rw [← div_pow]; exact one_le_pow₀ hl1
  have hl3 : (1 : ℝ) ≤ (log (2 * W)) ^ 3 / (log 2) ^ 3 := by rw [← div_pow]; exact one_le_pow₀ hl1
  have hW_pow : W ^ (d - 1) ≤ W ^ d := pow_le_pow_right₀ hW1 (by omega)
  refine ⟨hInt, fun u hu => ?_, ?_, ?_⟩
  · have h1 : -C_near ≤ P_near u := hPn_lb u hu
    have h2 : -(C_ss * (log (2 * W)) ^ 2) ≤ P_shells u := (abs_le.mp (hPs_pt u hu)).1
    have h3 : -(C_t * log (2 * W)) ≤ P_tail u := (abs_le.mp (hPt_pt u hu)).1
    have hc1 : C_near ≤ (C_near / (log 2) ^ 2) * (log (2 * W)) ^ 2 := by
      calc C_near ≤ C_near * ((log (2 * W)) ^ 2 / (log 2) ^ 2) := le_mul_of_one_le_right hCn_pos.le hl2
        _ = _ := by ring
    have hc3 : C_t * log (2 * W) ≤ (C_t / log 2) * (log (2 * W)) ^ 2 := by
      calc C_t * log (2 * W) ≤ (C_t * log (2 * W)) * (log (2 * W) / log 2) := le_mul_of_one_le_right (by positivity) hl1
        _ = _ := by ring
    have hC_ge : C_near / (log 2) ^ 2 + C_ss + C_t / log 2 ≤ C16 := by dsimp [C16]; linarith [show 0 ≤ C_near / (log 2) ^ 3 + C_ss / log 2 + C_t by positivity]
    have hmul : (C_near / (log 2) ^ 2 + C_ss + C_t / log 2) * (log (2 * W)) ^ 2 ≤ C16 * (log (2 * W)) ^ 2 :=
      mul_le_mul_of_nonneg_right hC_ge (sq_nonneg _)
    rw [hsplit_D u hu]; linarith [h1, h2, h3, hc1, hc3, hmul]
  · have hmono : ∫ u in D, |extPot d N hd U x D u| ∂volume ≤ (∫ u in D, |P_near u| ∂volume) + (∫ u in D, |P_shells u| ∂volume) + ∫ u in D, |P_tail u| ∂volume := by
      have h12 : IntegrableOn (fun u => |P_near u| + |P_shells u|) D volume := hPn_int.abs.add hPs_int.abs
      have h123 : IntegrableOn (fun u => |P_near u| + |P_shells u| + |P_tail u|) D volume := h12.add hPt_int.abs
      have h1 := setIntegral_mono_on hInt.abs h123 hD_meas fun u hu => by
        rw [hsplit_D u hu]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      rwa [integral_add h12 hPt_int.abs, integral_add hPn_int.abs hPs_int.abs] at h1
    have h1 : ∫ u in D, |P_near u| ∂volume ≤ C_near * W ^ (d - 1) := hPn_L1
    have h2 : ∫ u in D, |P_shells u| ∂volume ≤ C_ss * W ^ d * log (2 * W) := hPs_L1
    have h3 : ∫ u in D, |P_tail u| ∂volume ≤ C_t * W ^ d * log (2 * W) := hPt_L1
    have hc1 : C_near * W ^ (d - 1) ≤ (C_near / (log 2) ^ 2) * W ^ d * (log (2 * W)) ^ 2 := by
      calc C_near * W ^ (d - 1) ≤ (C_near * W ^ d) * ((log (2 * W)) ^ 2 / (log 2) ^ 2) :=
            (mul_le_mul_of_nonneg_left hW_pow hCn_pos.le).trans (le_mul_of_one_le_right (by positivity) hl2)
        _ = _ := by ring
    have hc2 : C_ss * W ^ d * log (2 * W) ≤ (C_ss / log 2) * W ^ d * (log (2 * W)) ^ 2 := by
      calc _ ≤ (C_ss * W ^ d * log (2 * W)) * (log (2 * W) / log 2) := le_mul_of_one_le_right (by positivity) hl1
        _ = _ := by ring
    have hc3 : C_t * W ^ d * log (2 * W) ≤ (C_t / log 2) * W ^ d * (log (2 * W)) ^ 2 := by
      calc _ ≤ (C_t * W ^ d * log (2 * W)) * (log (2 * W) / log 2) := le_mul_of_one_le_right (by positivity) hl1
        _ = _ := by ring
    have hC_ge : C_near / (log 2) ^ 2 + C_ss / log 2 + C_t / log 2 ≤ C16 := by dsimp [C16]; linarith [show 0 ≤ C_near / (log 2) ^ 3 + C_ss + C_t by positivity]
    have hmul : (C_near / (log 2) ^ 2 + C_ss / log 2 + C_t / log 2) * (W ^ d * (log (2 * W)) ^ 2) ≤ C16 * (W ^ d * (log (2 * W)) ^ 2) :=
      mul_le_mul_of_nonneg_right hC_ge (by positivity)
    linarith [hmono, h1, h2, h3, hc1, hc2, hc3, hmul]
  · have heq : eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D (extPot d N hd U x D) =
        eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D P_near +
        eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D P_shells +
        eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D P_tail := by
      have h12 : IntegrableOn (fun u => P_near u + P_shells u) D volume := hPn_int.add hPs_int
      rw [eucSigned_congr hD_meas hsplit_D, eucSigned_add h12 hPt_int, eucSigned_add hPn_int hPs_int]
    rw [heq]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have h1 : |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D P_near| ≤ C_near * W ^ (d - 1) := hPn_sgn
    have h2 : |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D P_shells| ≤ C_ss * W ^ (d - 1) * (log (2 * W)) ^ 3 := hPs_sgn
    have h3 : |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D P_tail| ≤ C_t * W ^ (d - 1) * (log (2 * W)) ^ 2 := hPt_sgn
    have hc1 : C_near * W ^ (d - 1) ≤ (C_near / (log 2) ^ 3) * W ^ (d - 1) * (log (2 * W)) ^ 3 := by
      calc _ ≤ (C_near * W ^ (d - 1)) * ((log (2 * W)) ^ 3 / (log 2) ^ 3) := le_mul_of_one_le_right (by positivity) hl3
        _ = _ := by ring
    have hc3 : C_t * W ^ (d - 1) * (log (2 * W)) ^ 2 ≤ (C_t / log 2) * W ^ (d - 1) * (log (2 * W)) ^ 3 := by
      calc _ ≤ (C_t * W ^ (d - 1) * (log (2 * W)) ^ 2) * (log (2 * W) / log 2) := le_mul_of_one_le_right (by positivity) hl1
        _ = _ := by ring
    have hC_ge : C_near / (log 2) ^ 3 + C_ss + C_t / log 2 ≤ C16 := by dsimp [C16]; linarith [show 0 ≤ C_ss / log 2 + C_near / (log 2) ^ 2 + C_t by positivity]
    have hmul : (C_near / (log 2) ^ 3 + C_ss + C_t / log 2) * (W ^ (d - 1) * (log (2 * W)) ^ 3) ≤ C16 * (W ^ (d - 1) * (log (2 * W)) ^ 3) :=
      mul_le_mul_of_nonneg_right hC_ge (by positivity)
    linarith [h1, h2, h3, hc1, hc3, hmul]

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ExtPotential
