import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergy
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialAvgLift
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.StressUniformity
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorRepair
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTail
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgLocal
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgGrid
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgDiag

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergy
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialAvgLift
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.StressUniformity
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailBase
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTail
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgBase
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgLocal
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgGrid
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgDiag

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvg

/-! ### Scaling and Parameter-Selection Helpers for Eq. (20) -/

/-- Linearity of `H_box_deriv` in its second continuous linear map argument. -/
private lemma H_box_deriv_smul_right (d : ℕ) (L : ℝ) (A B : Ed d →L[ℝ] Ed d)
    (c : ℝ) (M : ℕ) (pts : Fin M → Ed d) (ρ : ℝ) (S : Set (Ed d)) :
    H_box_deriv d L A (c • B) M pts ρ S = c * H_box_deriv d L A B M pts ρ S := by
  unfold H_box_deriv
  rw [← bivSignedOffDiag_smul]
  congr 1; funext x y
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [hxy, ite_false, smul_apply, inner_smul_right]; ring

/-- Scaled version of the stress-uniformity bound for any `M_D` with `‖M_D‖ ≤ S_M` (`0 < S_M`). -/
private lemma stress_uniformity_scaled {d N : ℕ} (hd : 2 ≤ d)
    {x : Fin N → Sphere d} (U : E d ≃ₗᵢ[ℝ] E d) {W C18 q_W S_M : ℝ} (k_L : ℕ)
    (hSM_pos : 0 < S_M)
    (z_D : Ed d) (M_D : Ed d →L[ℝ] Ed d) (hMD : ‖M_D‖ ≤ S_M)
    (hbound' : ∀ (M_op : Ed d →L[ℝ] Ed d), ‖M_op‖ ≤ 1 →
      let R := R_scale d N
      let M := chartCard d hd U N x
      let pts := chartPts d hd U N x
      let A_D := chartDist d hd (R⁻¹ • boxCenter d z_D W)
      |H_box_deriv d ((2 : ℝ) ^ k_L) A_D (M_op.comp A_D) M pts (ρ_sph d) (boxSet d z_D W) +
        (((d : ℝ) - 1) / (d : ℝ)) * q_W * W ^ d * LinearMap.trace ℝ (Ed d) M_op.toLinearMap| ≤
        C18 * W ^ ((d : ℝ) - 1 / 40)) :
    let R := R_scale d N
    let M := chartCard d hd U N x
    let pts := chartPts d hd U N x
    let A_D := chartDist d hd (R⁻¹ • boxCenter d z_D W)
    |H_box_deriv d ((2 : ℝ) ^ k_L) A_D (M_D.comp A_D) M pts (ρ_sph d) (boxSet d z_D W) +
      (((d : ℝ) - 1) / (d : ℝ)) * q_W * W ^ d * LinearMap.trace ℝ (Ed d) M_D.toLinearMap| ≤
      S_M * C18 * W ^ ((d : ℝ) - 1 / 40) := by
  let M_op : Ed d →L[ℝ] Ed d := S_M⁻¹ • M_D
  have hMop_norm : ‖M_op‖ ≤ 1 := by
    dsimp only [M_op]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hSM_pos)]
    calc S_M⁻¹ * ‖M_D‖ ≤ S_M⁻¹ * S_M := mul_le_mul_of_nonneg_left hMD (inv_nonneg.mpr hSM_pos.le)
      _ = 1 := inv_mul_cancel₀ hSM_pos.ne'
  have h1 := hbound' M_op hMop_norm
  have hcomp : M_D.comp (chartDist d hd ((R_scale d N)⁻¹ • boxCenter d z_D W)) =
      S_M • (M_op.comp (chartDist d hd ((R_scale d N)⁻¹ • boxCenter d z_D W))) := by
    ext v; dsimp only [M_op]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_inv_smul₀ hSM_pos.ne']
  have htr : LinearMap.trace ℝ (Ed d) M_D.toLinearMap = S_M * LinearMap.trace ℝ (Ed d) M_op.toLinearMap := by
    have hM_eq : M_D.toLinearMap = S_M • M_op.toLinearMap := by
      ext v; dsimp only [M_op]; simp [smul_inv_smul₀ hSM_pos.ne']
    rw [hM_eq, map_smul, smul_eq_mul]
  dsimp only
  rw [hcomp, H_box_deriv_smul_right, htr]
  have hfac : S_M * H_box_deriv d ((2 : ℝ) ^ k_L) (chartDist d hd ((R_scale d N)⁻¹ • boxCenter d z_D W))
        (M_op.comp (chartDist d hd ((R_scale d N)⁻¹ • boxCenter d z_D W))) (chartCard d hd U N x)
        (chartPts d hd U N x) (ρ_sph d) (boxSet d z_D W) +
      (((d : ℝ) - 1) / (d : ℝ)) * q_W * W ^ d * (S_M * LinearMap.trace ℝ (Ed d) M_op.toLinearMap) =
      S_M * (H_box_deriv d ((2 : ℝ) ^ k_L) (chartDist d hd ((R_scale d N)⁻¹ • boxCenter d z_D W))
        (M_op.comp (chartDist d hd ((R_scale d N)⁻¹ • boxCenter d z_D W))) (chartCard d hd U N x)
        (chartPts d hd U N x) (ρ_sph d) (boxSet d z_D W) +
        (((d : ℝ) - 1) / (d : ℝ)) * q_W * W ^ d * LinearMap.trace ℝ (Ed d) M_op.toLinearMap) := by ring
  rw [hfac, abs_mul, abs_of_pos hSM_pos]
  exact (mul_le_mul_of_nonneg_left h1 hSM_pos.le).trans_eq (by ring)

/-- Dyadic scale `2 ^ k_L ∈ [(1/2) * W^(1/10), W^(1/10)]` for `W ≥ 1024`. -/
private lemma exists_dyadic_L {W : ℝ} (hW : 1024 ≤ W) :
    ∃ k_L : ℕ, 1 ≤ (2 : ℝ) ^ k_L ∧
      (1 / 2 : ℝ) * W ^ ((1 : ℝ) / 10) ≤ (2 : ℝ) ^ k_L ∧
      (2 : ℝ) ^ k_L ≤ W ^ ((1 : ℝ) / 10) := by
  have hW_pos : 0 < W := by linarith only [hW]
  have hW10_ge2 : 2 ≤ W ^ ((1 : ℝ) / 10) := by
    have h1 : (2 : ℝ) = ((2 : ℝ) ^ (10 : ℝ)) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have h2 : (2 : ℝ) ^ (10 : ℝ) = 1024 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h1, h2]; exact Real.rpow_le_rpow (by norm_num) hW (by norm_num)
  let n : ℕ := Nat.floor (W ^ ((1 : ℝ) / 10))
  have hn_ge2 : 2 ≤ n := Nat.le_floor hW10_ge2
  let k_L : ℕ := Nat.log 2 n
  refine ⟨k_L, one_le_pow₀ (by norm_num), ?_, ?_⟩
  · have hlt : n < 2 ^ (k_L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hle : n + 1 ≤ 2 ^ (k_L + 1) := hlt
    have h1 : W ^ ((1 : ℝ) / 10) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (k_L + 1) := by exact_mod_cast hle
    have hpow : (2 : ℝ) ^ (k_L + 1) = 2 * (2 : ℝ) ^ k_L := by rw [pow_succ, mul_comm]
    rw [hpow] at h2; linarith only [h1, h2]
  · have h1 : (2 : ℝ) ^ k_L ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    exact h1.trans (Nat.floor_le (by linarith only [hW10_ge2]))

/-- Elementary `T`-power exponent helper: for `1 ≤ T` and `a ≤ b`, `T ^ a ≤ T ^ b`. -/
private lemma rpow_le_of_one_le {T a b : ℝ} (hT : 1 ≤ T) (hab : a ≤ b) :
    T ^ a ≤ T ^ b := Real.rpow_le_rpow_of_exponent_le hT hab

/-- Conversion of the `k ≤ 2` `iteratedFDeriv` hypothesis in `DivAvgHyp` to the 0th, 1st, and 2nd derivative bounds. -/
private lemma deriv_bounds_of_iterated {d : ℕ} {T B : ℝ} (_hT_pos : 0 < T)
    {w : Ed d → Ed d} (hw_bd : ∀ k ≤ 2, ∀ u : Ed d, ‖iteratedFDeriv ℝ k w u‖ ≤ B * T ^ (1 - (k : ℝ))) :
    (∀ u : Ed d, ‖w u‖ ≤ B * T) ∧ (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B) ∧ (∀ u : Ed d, ‖iteratedFDeriv ℝ 2 w u‖ ≤ B / T) := by
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_⟩
  · have h0 := hw_bd 0 (by omega) u
    rw [norm_iteratedFDeriv_zero] at h0
    simpa only [Nat.cast_zero, sub_zero, Real.rpow_one] using h0
  · have h1 := hw_bd 1 (by omega) u
    rw [norm_iteratedFDeriv_one] at h1
    simpa only [Nat.cast_one, sub_self, Real.rpow_zero, mul_one] using h1
  · have h2 := hw_bd 2 (by omega) u
    have hpow : T ^ (1 - ((2 : ℕ) : ℝ)) = T⁻¹ := by
      rw [Nat.cast_ofNat, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    rw [hpow, ← div_eq_mul_inv] at h2; exact h2

/-- Core large-`T` (`2 ^ 20 ≤ T`) divergence-average bound given all assembled analytic constants. -/
private lemma div_avg_large_T {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x)
    (U : E d ≃ₗᵢ[ℝ] E d)
    {c_str C_q C18 C_tail C_ext C_grid C_M C_lin C_dist C_ep1 C_ep2 : ℝ}
    (hcstr_pos : 0 < c_str) (hCq_pos : 0 < C_q) (hC18_pos : 0 < C18)
    (hCtail_pos : 0 < C_tail) (hCext_pos : 0 < C_ext) (hCgrid_pos : 0 < C_grid)
    (hCM_pos : 0 < C_M) (hClin_pos : 0 < C_lin) (hCdist_pos : 0 < C_dist)
    (hCep1_pos : 0 < C_ep1) (hCep2_pos : 0 < C_ep2)
    (hstr : ∀ {W : ℝ} (k_L : ℕ), 1 ≤ W → W ^ 2 ≤ R_scale d N →
      (1 / 2 : ℝ) * W ^ ((1 : ℝ) / 10) ≤ (2 : ℝ) ^ k_L → (2 : ℝ) ^ k_L ≤ W ^ ((1 : ℝ) / 10) →
      ∃ q_W : ℝ, |q_W| ≤ C_q ∧
        ∀ (z_D : Ed d) (M_op : Ed d →L[ℝ] Ed d),
          ‖boxCenter d z_D W‖ ≤ c_str * R_scale d N → ‖M_op‖ ≤ 1 →
          let R := R_scale d N
          let M := chartCard d hd U N x
          let pts := chartPts d hd U N x
          let A_D := chartDist d hd (R⁻¹ • boxCenter d z_D W)
          |H_box_deriv d ((2 : ℝ) ^ k_L) A_D (M_op.comp A_D) M pts (ρ_sph d) (boxSet d z_D W) +
            (((d : ℝ) - 1) / (d : ℝ)) * q_W * W ^ d * LinearMap.trace ℝ (Ed d) M_op.toLinearMap| ≤
            C18 * W ^ ((d : ℝ) - 1 / 40))
    (htail : ∀ {T L B : ℝ}, 1 ≤ L → L ≤ T → T ≤ R_scale d N / (64 * (d : ℝ)) → 0 ≤ B →
      ∀ {w : Ed d → Ed d}, ContDiff ℝ (⊤ : ℕ∞) w →
        (∀ u : Ed d, T ≤ ‖u‖ → w u = 0) →
        (∀ u : Ed d, ‖w u‖ ≤ B * T) → (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B) →
        (∀ u : Ed d, ‖iteratedFDeriv ℝ 2 w u‖ ≤ B / T) →
        |B_sph_smooth d N x (eaMicroPush d hd U (R_scale d N) w)
          (fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) L))| ≤ C_tail * B * T ^ d / L)
    (hext : ∀ {T W L B : ℝ} {K_g : ℕ}, 2 ≤ W → 1 ≤ L → W ≤ T → T + W ≤ (K_g : ℝ) * W →
      4 * (d : ℝ) * ((K_g : ℝ) * W) ≤ R_scale d N / 4 → 0 ≤ B →
      ∀ {w : Ed d → Ed d}, ContDiff ℝ (⊤ : ℕ∞) w →
        (∀ u : Ed d, T ≤ ‖u‖ → w u = 0) →
        (∀ u : Ed d, ‖w u‖ ≤ B * T) → (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B) →
        |B_sph d N x (eaMicroPush d hd U (R_scale d N) w) (shortKDeriv ((d : ℝ) - 1) L) -
          bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
            (gridUnion d W K_g) (K_chart_short d hd U (R_scale d N) L w)| ≤
          C_ext * B * T ^ d * L ^ d * Real.exp (-(W ^ 2) / (16 * L ^ 2)))
    (hgrid : ∀ {T W L δ B : ℝ} {K_g : ℕ}, 16 ≤ W → 1 ≤ L → 1 ≤ δ → 2 * δ ≤ W → W ≤ T →
      4 * (d : ℝ) * ((K_g : ℝ) * W) ≤ R_scale d N / 4 → T ≤ R_scale d N / 16 → 0 ≤ B →
      ∀ {w : Ed d → Ed d}, ContDiff ℝ (⊤ : ℕ∞) w →
        (∀ u : Ed d, ‖w u‖ ≤ B * T) → (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B) →
        |bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
            (gridUnion d W K_g) (K_chart_short d hd U (R_scale d N) L w) -
          ∑ k ∈ gridFinset d K_g,
            bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
              (gridBox d W k) (K_chart_short d hd U (R_scale d N) L w)| ≤
          C_grid * B * (2 * (K_g : ℝ)) ^ d *
            (δ * W ^ (d - 1) * L + W ^ d * L * Real.exp (-(δ ^ 2) / (16 * L ^ 2))))
    (hlin : ∀ (z0 : Ed d) {W L T B : ℝ}, 1 ≤ W → 1 ≤ L → W ≤ T → T ≤ R_scale d N / 16 →
      2 * ((d : ℝ) * W) ≤ R_scale d N / 8 → 0 ≤ B →
      let zc := boxCenter d z0 W
      let u0 := (R_scale d N)⁻¹ • zc
      let A_D := chartDist d hd u0
      ‖u0‖ ≤ 1 / 8 → ‖A_D - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 16 →
      ∀ {w : Ed d → Ed d}, ContDiff ℝ (⊤ : ℕ∞) w →
        (∀ u : Ed d, ‖w u‖ ≤ B * T) → (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B) →
        (∀ u : Ed d, ‖iteratedFDeriv ℝ 2 w u‖ ≤ B / T) →
        ∃ M_D : Ed d →L[ℝ] Ed d,
          LinearMap.trace ℝ (Ed d) M_D.toLinearMap = EqualAreaDiv.eucDiv d w zc ∧
          ‖M_D‖ ≤ C_M * B ∧
          |bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
              (boxSet d z0 W) (K_chart_short d hd U (R_scale d N) L w) -
            H_box_deriv d L A_D (M_D.comp A_D) (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
              (boxSet d z0 W)| ≤ C_lin * B * (W / T) * W ^ d * L)
    (hdist : ∀ u0 : Ed d, ‖u0‖ ≤ 1 / 8 → ‖chartDist d hd u0 - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ C_dist * ‖u0‖)
    (hep1 : ∀ u : ℝ, 0 ≤ u → u ^ (4 * d + 1) * Real.exp (-(u ^ 2) / 16) ≤ C_ep1)
    (hep2 : ∀ u : ℝ, 0 ≤ u → u ^ 1 * Real.exp (-(u ^ 2) / 16) ≤ C_ep2)
    {T B : ℝ} (hT_big : (2 : ℝ) ^ (20 : ℕ) ≤ T)
    (hT_R : T ≤ min (c_str / (4 * (d : ℝ) ^ 2)) (min (1 / (64 * (d : ℝ) ^ 2)) (1 / (64 * (d : ℝ) ^ 2 * C_dist))) * R_scale d N)
    (hB_pos : 0 < B)
    {w : Ed d → Ed d} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_supp : ∀ u : Ed d, (∃ i : Fin d, T ≤ |u.ofLp i|) → w u = 0)
    (hw0 : ∀ u : Ed d, ‖w u‖ ≤ B * T) (hw1 : ∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B)
    (hw2 : ∀ u : Ed d, ‖iteratedFDeriv ℝ 2 w u‖ ≤ B / T) :
    |∫ u : Ed d, (R_scale d N ^ (-((d : ℝ) - 1)) *
      (U_full d N x (eaUnitSphere d hd U ((R_scale d N)⁻¹ • u)).1 - (N : ℝ))) *
      EqualAreaDiv.eucDiv d w u ∂volume| ≤
      ((2 * ρ_sph d)⁻¹ * (2 * C_tail * (d : ℝ) ^ (d + 1) + C_ext * (d : ℝ) ^ (d + 1) * C_ep1 +
        C_grid * (d : ℝ) * (8 * (d : ℝ)) ^ d * (1 + C_ep2) + C_lin * (8 * (d : ℝ)) ^ d +
        C_M * (d : ℝ) * C18 * (8 * (d : ℝ)) ^ d + C_q * (d : ℝ) ^ 2 * (8 * (d : ℝ)) ^ d)) *
        B * T ^ ((d : ℝ) - 1 / 80) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let R : ℝ := R_scale d N
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have hT1 : 1 ≤ T := le_trans (by norm_num) hT_big
  have hT_pos : 0 < T := by linarith only [hT1]
  -- Choose window `W = T^(1/2)`, dyadic `L = 2^k_L`, strip width `δ = T^(1/8)`, and grid count `K_g`
  let W : ℝ := T ^ ((1 : ℝ) / 2)
  have hW_pos : 0 < W := Real.rpow_pos_of_pos hT_pos _
  have hW_sq : W ^ 2 = T := by
    dsimp only [W]; rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
  have hW_ge1024 : 1024 ≤ W := by
    have h1 : (1024 : ℝ) = ((2 : ℝ) ^ (20 : ℕ)) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [h1]; exact Real.rpow_le_rpow (by positivity) hT_big (by norm_num)
  have hW16 : 16 ≤ W := by linarith only [hW_ge1024]
  have hW2 : 2 ≤ W := by linarith only [hW_ge1024]
  have hW1 : 1 ≤ W := by linarith only [hW_ge1024]
  have hWT : W ≤ T := by
    dsimp only [W]; conv_rhs => rw [← Real.rpow_one T]
    exact rpow_le_of_one_le hT1 (by norm_num)
  obtain ⟨k_L, hL1, hL_lo, hL_hi⟩ := exists_dyadic_L hW_ge1024
  let L : ℝ := (2 : ℝ) ^ k_L
  have hL_pos : 0 < L := by linarith only [hL1]
  have hW10_eq : W ^ ((1 : ℝ) / 10) = T ^ ((1 : ℝ) / 20) := by
    dsimp only [W]; rw [← Real.rpow_mul hT_pos.le]; norm_num
  have hL_loT : (1 / 2 : ℝ) * T ^ ((1 : ℝ) / 20) ≤ L := by rwa [← hW10_eq]
  have hL_hiT : L ≤ T ^ ((1 : ℝ) / 20) := by rwa [← hW10_eq]
  let δ : ℝ := T ^ ((1 : ℝ) / 8)
  have hδ1 : 1 ≤ δ := Real.one_le_rpow hT1 (by norm_num)
  have hδ_pos : 0 < δ := by linarith only [hδ1]
  have h2δW : 2 * δ ≤ W := by
    have h4 : (2 * δ) ^ (4 : ℕ) ≤ W ^ (4 : ℕ) := by
      have hδ4 : δ ^ (4 : ℕ) = W := by
        dsimp only [δ, W]; rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
      rw [mul_pow, hδ4]
      have h16_le : (16 : ℝ) ≤ W ^ (3 : ℕ) := by
        have h1 : (16 : ℝ) ≤ W := hW16
        have h2 : W ≤ W ^ (3 : ℕ) := le_self_pow₀ hW1 (by decide : (3 : ℕ) ≠ 0)
        linarith only [h1, h2]
      calc (2 : ℝ) ^ 4 * W = 16 * W := by norm_num
        _ ≤ W ^ 3 * W := mul_le_mul_of_nonneg_right h16_le hW_pos.le
        _ = W ^ 4 := by ring
    exact le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) hW_pos.le h4
  -- Ball-support radius `T_rad = d * T` and derivative scale `B_rad = d * B`
  let T_rad : ℝ := (d : ℝ) * T
  let B_rad : ℝ := (d : ℝ) * B
  have hTrad_pos : 0 < T_rad := mul_pos hd_pos hT_pos
  have hBrad_pos : 0 < B_rad := mul_pos hd_pos hB_pos
  have hWT_rad : W ≤ T_rad := hWT.trans (le_mul_of_one_le_left hT_pos.le hd1)
  have hLT_rad : L ≤ T_rad := hL_hiT.trans ((rpow_le_of_one_le hT1 (by norm_num : (1 : ℝ) / 20 ≤ 1)).trans (by rw [Real.rpow_one]; exact le_mul_of_one_le_left hT_pos.le hd1))
  have hw_supp_rad : ∀ u : Ed d, T_rad ≤ ‖u‖ → w u = 0 := (supp_of_coord_supp (by omega : 1 ≤ d) hT_pos hw_supp).1
  have hw0_rad : ∀ u : Ed d, ‖w u‖ ≤ B_rad * T_rad := fun u => (hw0 u).trans (by
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
    calc B * T = 1 * (B * T) := (one_mul _).symm
      _ ≤ (d : ℝ) ^ 2 * (B * T) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = B_rad * T_rad := by dsimp only [B_rad, T_rad]; ring)
  have hw1_rad : ∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B_rad := fun u => (hw1 u).trans (le_mul_of_one_le_left hB_pos.le hd1)
  have hw2_rad : ∀ u : Ed d, ‖iteratedFDeriv ℝ 2 w u‖ ≤ B_rad / T_rad := fun u => (hw2 u).trans_eq (by
    dsimp only [B_rad, T_rad]; field_simp [hd_pos.ne', hT_pos.ne'])
  -- Grid size `K_g = ceil(T_rad / W) + 2`
  let K_g : ℕ := Nat.ceil (T_rad / W) + 2
  have hTW_Kg : T_rad + W ≤ (K_g : ℝ) * W := by
    have h1 : T_rad / W ≤ (Nat.ceil (T_rad / W) : ℝ) := Nat.le_ceil _
    have h2 : T_rad ≤ (Nat.ceil (T_rad / W) : ℝ) * W := (div_le_iff₀ hW_pos).mp h1
    have hKg_eq : (K_g : ℝ) * W = (Nat.ceil (T_rad / W) : ℝ) * W + 2 * W := by dsimp only [K_g]; push_cast; ring
    linarith only [h2, hKg_eq, hW_pos]
  have hT_Kg : T ≤ (K_g : ℝ) * W := by
    have h1 : T ≤ T_rad := le_mul_of_one_le_left hT_pos.le hd1
    linarith only [h1, hTW_Kg, hW_pos]
  have hKgW_le : (K_g : ℝ) * W ≤ 4 * T_rad := by
    have h1 : (Nat.ceil (T_rad / W) : ℝ) < T_rad / W + 1 := Nat.ceil_lt_add_one (div_nonneg hTrad_pos.le hW_pos.le)
    have h2 : (Nat.ceil (T_rad / W) : ℝ) * W < T_rad + W := by
      have hm := mul_lt_mul_of_pos_right h1 hW_pos
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hW_pos.ne'] at hm
    have hKg_eq : (K_g : ℝ) * W = (Nat.ceil (T_rad / W) : ℝ) * W + 2 * W := by dsimp only [K_g]; push_cast; ring
    linarith only [h2, hKg_eq, hWT_rad]
  have h2KgW_pow : (2 * (K_g : ℝ) * W) ^ d ≤ (8 * (d : ℝ)) ^ d * T ^ d := by
    have h1 : 2 * (K_g : ℝ) * W ≤ (8 * (d : ℝ)) * T := by
      have h2 := mul_le_mul_of_nonneg_left hKgW_le zero_le_two
      dsimp only [T_rad] at h2; linarith only [h2]
    exact (pow_le_pow_left₀ (by positivity) h1 d).trans_eq (mul_pow _ _ _)
  have h2Kg_W_pow : (2 * (K_g : ℝ)) ^ d * W ^ d ≤ (8 * (d : ℝ)) ^ d * T ^ d := by
    rw [← mul_pow]; exact h2KgW_pow
  -- Smallness inequalities from `hT_R`
  have hc1 : T ≤ (c_str / (4 * (d : ℝ) ^ 2)) * R :=
    hT_R.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR_pos.le)
  have hc2 : T ≤ (1 / (64 * (d : ℝ) ^ 2)) * R :=
    hT_R.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hR_pos.le)
  have hc3 : T ≤ (1 / (64 * (d : ℝ) ^ 2 * C_dist)) * R :=
    hT_R.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hR_pos.le)
  have h4d2_T_R64 : 4 * (d : ℝ) ^ 2 * T ≤ R / 16 := by
    have hm := mul_le_mul_of_nonneg_left hc2 (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ) ^ 2)
    have hEq : 4 * (d : ℝ) ^ 2 * ((1 / (64 * (d : ℝ) ^ 2)) * R) = R / 16 := by field_simp [hd_pos.ne']; ring
    linarith only [hm, hEq]
  have hTrad_64d : T_rad ≤ R / (64 * (d : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hc2 hd_pos.le
    have hEq : (d : ℝ) * ((1 / (64 * (d : ℝ) ^ 2)) * R) = R / (64 * (d : ℝ)) := by field_simp [hd_pos.ne']
    dsimp only [T_rad]; linarith only [hm, hEq]
  have hTrad_16 : T_rad ≤ R / 16 := by
    have h16 : (16 : ℝ) ≤ 64 * (d : ℝ) := by linarith only [hd2]
    exact hTrad_64d.trans (div_le_div_of_nonneg_left hR_pos.le (by norm_num) h16)
  have hKgR : 4 * (d : ℝ) * ((K_g : ℝ) * W) ≤ R / 4 := by
    have h1 : 4 * (d : ℝ) * ((K_g : ℝ) * W) ≤ 16 * (d : ℝ) ^ 2 * T := by
      have hm := mul_le_mul_of_nonneg_left hKgW_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd_pos.le)
      dsimp only [T_rad] at hm; linarith only [hm]
    linarith only [h1, h4d2_T_R64]
  have h2dW_8 : 2 * ((d : ℝ) * W) ≤ R / 8 := by
    have h1 : 2 * ((d : ℝ) * W) ≤ 4 * (d : ℝ) ^ 2 * T := by
      have h2 : (d : ℝ) * W ≤ (d : ℝ) ^ 2 * T := mul_le_mul (le_self_pow₀ hd1 (by decide : (2 : ℕ) ≠ 0)) hWT hW_pos.le (by positivity)
      have hdt_nn : 0 ≤ (d : ℝ) ^ 2 * T := by positivity
      linarith only [h2, hdt_nn]
    linarith only [h1, h4d2_T_R64, hR_pos]
  have hWsq_R : W ^ 2 ≤ R := by
    rw [hW_sq]
    have h1 : T ≤ 4 * (d : ℝ) ^ 2 * T := le_mul_of_one_le_left hT_pos.le (by have := one_le_pow₀ hd1 (n := 2); linarith only [this])
    linarith only [h1, h4d2_T_R64, hR_pos]
  -- Step 1: First-variation identity + tail/short split
  have hfv := first_variation_identity hd hN hx U hTrad_pos hTrad_16 hw hw_supp_rad
  have hsp := B_sph_split_tail_short hd hN hx U hTrad_pos hTrad_16 hL_pos hw hw_supp_rad
  -- Term 1: Tail bound `≤ 2 * C_tail * d^(d+1) * B * T^(d - 1/80)`
  have hErr1 : |B_sph_smooth d N x (eaMicroPush d hd U R w) (fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) L))| ≤
      (2 * C_tail * (d : ℝ) ^ (d + 1)) * B * T ^ ((d : ℝ) - 1 / 80) := by
    have h1 := htail hL1 hLT_rad hTrad_64d hBrad_pos.le hw hw_supp_rad hw0_rad hw1_rad hw2_rad
    have hpow_d : T_rad ^ d = (d : ℝ) ^ d * T ^ d := mul_pow _ _ _
    have hL_inv : L⁻¹ ≤ 2 * T ^ (-((1 : ℝ) / 20)) := by
      have hpos20 : 0 < (1 / 2 : ℝ) * T ^ ((1 : ℝ) / 20) := mul_pos (by norm_num) (Real.rpow_pos_of_pos hT_pos _)
      have hi := inv_anti₀ hpos20 hL_loT
      rwa [mul_inv, inv_div, div_one, ← Real.rpow_neg hT_pos.le] at hi
    have hT_exp : T ^ d * T ^ (-((1 : ℝ) / 20)) ≤ T ^ ((d : ℝ) - 1 / 80) := by
      rw [← Real.rpow_natCast T d, ← Real.rpow_add hT_pos]
      exact rpow_le_of_one_le hT1 (by linarith only)
    calc _ ≤ C_tail * B_rad * T_rad ^ d / L := h1
      _ = C_tail * (d : ℝ) ^ (d + 1) * B * (T ^ d * L⁻¹) := by
          rw [hpow_d, div_eq_mul_inv]; dsimp only [B_rad]; rw [pow_succ]; ring
      _ ≤ C_tail * (d : ℝ) ^ (d + 1) * B * (T ^ d * (2 * T ^ (-((1 : ℝ) / 20)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL_inv (pow_nonneg hT_pos.le d)) (by positivity)
      _ = (2 * C_tail * (d : ℝ) ^ (d + 1)) * B * (T ^ d * T ^ (-((1 : ℝ) / 20))) := by ring
      _ ≤ (2 * C_tail * (d : ℝ) ^ (d + 1)) * B * T ^ ((d : ℝ) - 1 / 80) :=
          mul_le_mul_of_nonneg_left hT_exp (by positivity)
  -- Term 2: Exterior pullback bound `≤ C_ext * d^(d+1) * C_ep1 * B * T^(d - 1/80)`
  have hErr2 : |B_sph d N x (eaMicroPush d hd U R w) (shortKDeriv ((d : ℝ) - 1) L) -
      bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
        (gridUnion d W K_g) (K_chart_short d hd U R L w)| ≤
      (C_ext * (d : ℝ) ^ (d + 1) * C_ep1) * B * T ^ ((d : ℝ) - 1 / 80) := by
    have h1 := hext hW2 hL1 hWT_rad hTW_Kg hKgR hBrad_pos.le hw hw_supp_rad hw0_rad hw1_rad
    have hL_leT : L ^ d ≤ T ^ d := pow_le_pow_left₀ hL_pos.le (hL_hiT.trans ((rpow_le_of_one_le hT1 (by norm_num)).trans_eq (Real.rpow_one T))) d
    have hT_sq : (T ^ ((1 : ℝ) / 4)) ^ 2 ≤ W ^ 2 / L ^ 2 := by
      have hL2 : L ^ 2 ≤ T ^ ((1 : ℝ) / 10) := by
        calc L ^ 2 ≤ (T ^ ((1 : ℝ) / 20)) ^ 2 := pow_le_pow_left₀ hL_pos.le hL_hiT 2
          _ = T ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
      have h14 : (T ^ ((1 : ℝ) / 4)) ^ 2 = T ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
      rw [h14, hW_sq, le_div_iff₀ (pow_pos hL_pos 2)]
      calc T ^ ((1 : ℝ) / 2) * L ^ 2 ≤ T ^ ((1 : ℝ) / 2) * T ^ ((1 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hT_pos.le _)
        _ = T ^ ((3 : ℝ) / 5) := by rw [← Real.rpow_add hT_pos]; norm_num
        _ ≤ T := (rpow_le_of_one_le hT1 (by norm_num)).trans_eq (Real.rpow_one T)
    have hexp_le : T ^ d * Real.exp (-(W ^ 2) / (16 * L ^ 2)) ≤ C_ep1 * T ^ (-((1 : ℝ) / 4)) := by
      have hE := hep1 (T ^ ((1 : ℝ) / 4)) (Real.rpow_nonneg hT_pos.le _)
      have hexp_mono : Real.exp (-(W ^ 2) / (16 * L ^ 2)) ≤ Real.exp (-((T ^ ((1 : ℝ) / 4)) ^ 2) / 16) := by
        refine Real.exp_le_exp.mpr ?_
        have hEq : -(W ^ 2) / (16 * L ^ 2) = -(W ^ 2 / L ^ 2) / 16 := by ring
        rw [hEq]; exact div_le_div_of_nonneg_right (neg_le_neg hT_sq) (by norm_num)
      have hpow_4d : (T ^ ((1 : ℝ) / 4)) ^ (4 * d + 1) = T ^ d * T ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
          show (1 : ℝ) / 4 * (4 * (d : ℝ) + 1) = (d : ℝ) + 1 / 4 by ring, Real.rpow_add hT_pos, Real.rpow_natCast]
      rw [hpow_4d] at hE
      have hprod : (T ^ d * T ^ ((1 : ℝ) / 4)) * Real.exp (-(W ^ 2) / (16 * L ^ 2)) ≤ C_ep1 :=
        (mul_le_mul_of_nonneg_left hexp_mono (by positivity)).trans hE
      have hmul := mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hT_pos.le (-((1 : ℝ) / 4)))
      have hcancel : T ^ ((1 : ℝ) / 4) * T ^ (-((1 : ℝ) / 4)) = 1 := by
        rw [← Real.rpow_add hT_pos, add_neg_cancel, Real.rpow_zero]
      have hEq : (T ^ d * T ^ ((1 : ℝ) / 4)) * Real.exp (-(W ^ 2) / (16 * L ^ 2)) * T ^ (-((1 : ℝ) / 4)) =
          T ^ d * Real.exp (-(W ^ 2) / (16 * L ^ 2)) := by
        calc _ = T ^ d * Real.exp (-(W ^ 2) / (16 * L ^ 2)) * (T ^ ((1 : ℝ) / 4) * T ^ (-((1 : ℝ) / 4))) := by ring
          _ = T ^ d * Real.exp (-(W ^ 2) / (16 * L ^ 2)) := by rw [hcancel, mul_one]
      rwa [hEq] at hmul
    have hT_exp : T ^ d * T ^ (-((1 : ℝ) / 4)) ≤ T ^ ((d : ℝ) - 1 / 80) := by
      rw [← Real.rpow_natCast T d, ← Real.rpow_add hT_pos]
      exact rpow_le_of_one_le hT1 (by linarith only)
    have hpow_d : T_rad ^ d = (d : ℝ) ^ d * T ^ d := mul_pow _ _ _
    calc _ ≤ C_ext * B_rad * T_rad ^ d * L ^ d * Real.exp (-(W ^ 2) / (16 * L ^ 2)) := h1
      _ = C_ext * (d : ℝ) ^ (d + 1) * B * T ^ d * (L ^ d * Real.exp (-(W ^ 2) / (16 * L ^ 2))) := by
          rw [hpow_d]; dsimp only [B_rad]; rw [pow_succ]; ring
      _ ≤ C_ext * (d : ℝ) ^ (d + 1) * B * T ^ d * (T ^ d * Real.exp (-(W ^ 2) / (16 * L ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL_leT (Real.exp_pos _).le) (by positivity)
      _ ≤ C_ext * (d : ℝ) ^ (d + 1) * B * T ^ d * (C_ep1 * T ^ (-((1 : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (C_ext * (d : ℝ) ^ (d + 1) * C_ep1) * B * (T ^ d * T ^ (-((1 : ℝ) / 4))) := by ring
      _ ≤ (C_ext * (d : ℝ) ^ (d + 1) * C_ep1) * B * T ^ ((d : ℝ) - 1 / 80) :=
          mul_le_mul_of_nonneg_left hT_exp (by positivity)
  -- Term 3: Grid diagonalization bound `≤ C_grid * d * (8 d)^d * (1 + C_ep2) * B * T^(d - 1/80)`
  have hErr3 : |bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
        (gridUnion d W K_g) (K_chart_short d hd U R L w) -
      ∑ k ∈ gridFinset d K_g,
        bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
          (gridBox d W k) (K_chart_short d hd U R L w)| ≤
      (C_grid * (d : ℝ) * (8 * (d : ℝ)) ^ d * (1 + C_ep2)) * B * T ^ ((d : ℝ) - 1 / 80) := by
    have h1 := hgrid hW16 hL1 hδ1 h2δW hWT_rad hKgR hTrad_16 hBrad_pos.le hw hw0_rad hw1_rad
    have hpart1 : δ * W ^ (d - 1) * L = W ^ d * (δ * L / W) := by
      have hpow : W ^ d = W ^ (d - 1) * W := by conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      rw [hpow]; field_simp [hW_pos.ne']
    have hδL_W : δ * L / W ≤ T ^ (-((1 : ℝ) / 80)) := by
      calc δ * L / W ≤ T ^ ((1 : ℝ) / 8) * T ^ ((1 : ℝ) / 20) / T ^ ((1 : ℝ) / 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL_hiT hδ_pos.le) hW_pos.le
        _ = T ^ (-((13 : ℝ) / 40)) := by
            rw [← Real.rpow_add hT_pos, ← Real.rpow_sub hT_pos]; norm_num
        _ ≤ T ^ (-((1 : ℝ) / 80)) := rpow_le_of_one_le hT1 (by norm_num)
    have hL_exp : L * Real.exp (-(δ ^ 2) / (16 * L ^ 2)) ≤ C_ep2 * T ^ (-((1 : ℝ) / 80)) := by
      have hsq : (T ^ ((3 : ℝ) / 40)) ^ 2 ≤ δ ^ 2 / L ^ 2 := by
        have hL2 : L ^ 2 ≤ T ^ ((1 : ℝ) / 10) := by
          calc L ^ 2 ≤ (T ^ ((1 : ℝ) / 20)) ^ 2 := pow_le_pow_left₀ hL_pos.le hL_hiT 2
            _ = T ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
        have hδ2 : δ ^ 2 = T ^ ((1 : ℝ) / 4) := by
          dsimp only [δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
        have hu2 : (T ^ ((3 : ℝ) / 40)) ^ 2 = T ^ ((3 : ℝ) / 20) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
        rw [hu2, hδ2, le_div_iff₀ (pow_pos hL_pos 2)]
        calc T ^ ((3 : ℝ) / 20) * L ^ 2 ≤ T ^ ((3 : ℝ) / 20) * T ^ ((1 : ℝ) / 10) :=
              mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hT_pos.le _)
          _ = T ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hT_pos]; norm_num
      have hE := hep2 (T ^ ((3 : ℝ) / 40)) (Real.rpow_nonneg hT_pos.le _)
      rw [pow_one] at hE
      have hexp_mono : Real.exp (-(δ ^ 2) / (16 * L ^ 2)) ≤ Real.exp (-((T ^ ((3 : ℝ) / 40)) ^ 2) / 16) := by
        refine Real.exp_le_exp.mpr ?_
        have hEq : -(δ ^ 2) / (16 * L ^ 2) = -(δ ^ 2 / L ^ 2) / 16 := by ring
        rw [hEq]; exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by norm_num)
      have hprod : Real.exp (-(δ ^ 2) / (16 * L ^ 2)) ≤ C_ep2 * T ^ (-((3 : ℝ) / 40)) := by
        have h2 := (mul_le_mul_of_nonneg_left hexp_mono (Real.rpow_nonneg hT_pos.le _)).trans hE
        have hm := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hT_pos.le (-((3 : ℝ) / 40)))
        have hc : T ^ (-((3 : ℝ) / 40)) * (T ^ ((3 : ℝ) / 40) * Real.exp (-(δ ^ 2) / (16 * L ^ 2))) =
            Real.exp (-(δ ^ 2) / (16 * L ^ 2)) := by
          rw [← mul_assoc, ← Real.rpow_add hT_pos, neg_add_cancel, Real.rpow_zero, one_mul]
        rw [hc] at hm
        exact hm.trans_eq (mul_comm _ _)
      calc L * Real.exp (-(δ ^ 2) / (16 * L ^ 2))
          ≤ T ^ ((1 : ℝ) / 20) * (C_ep2 * T ^ (-((3 : ℝ) / 40))) :=
            mul_le_mul hL_hiT hprod (Real.exp_pos _).le (Real.rpow_nonneg hT_pos.le _)
        _ = C_ep2 * (T ^ ((1 : ℝ) / 20) * T ^ (-((3 : ℝ) / 40))) := by ring
        _ = C_ep2 * T ^ (-((1 : ℝ) / 40)) := by rw [← Real.rpow_add hT_pos]; norm_num
        _ ≤ C_ep2 * T ^ (-((1 : ℝ) / 80)) := mul_le_mul_of_nonneg_left (rpow_le_of_one_le hT1 (by norm_num)) hCep2_pos.le
    have hsum_box : δ * W ^ (d - 1) * L + W ^ d * L * Real.exp (-(δ ^ 2) / (16 * L ^ 2)) ≤
        W ^ d * ((1 + C_ep2) * T ^ (-((1 : ℝ) / 80))) := by
      rw [hpart1, mul_assoc (W ^ d)]
      calc W ^ d * (δ * L / W) + W ^ d * (L * Real.exp (-(δ ^ 2) / (16 * L ^ 2)))
          ≤ W ^ d * T ^ (-((1 : ℝ) / 80)) + W ^ d * (C_ep2 * T ^ (-((1 : ℝ) / 80))) := by
            exact add_le_add (mul_le_mul_of_nonneg_left hδL_W (pow_nonneg hW_pos.le d))
              (mul_le_mul_of_nonneg_left hL_exp (pow_nonneg hW_pos.le d))
        _ = W ^ d * ((1 + C_ep2) * T ^ (-((1 : ℝ) / 80))) := by ring
    have hT_exp : T ^ d * T ^ (-((1 : ℝ) / 80)) = T ^ ((d : ℝ) - 1 / 80) := by
      rw [← Real.rpow_natCast T d, ← Real.rpow_add hT_pos]; ring_nf
    calc _ ≤ C_grid * B_rad * (2 * (K_g : ℝ)) ^ d * (δ * W ^ (d - 1) * L + W ^ d * L * Real.exp (-(δ ^ 2) / (16 * L ^ 2))) := h1
      _ ≤ C_grid * B_rad * (2 * (K_g : ℝ)) ^ d * (W ^ d * ((1 + C_ep2) * T ^ (-((1 : ℝ) / 80)))) :=
          mul_le_mul_of_nonneg_left hsum_box (by positivity)
      _ = C_grid * (d : ℝ) * B * ((2 * (K_g : ℝ)) ^ d * W ^ d) * ((1 + C_ep2) * T ^ (-((1 : ℝ) / 80))) := by
          dsimp only [B_rad]; ring
      _ ≤ C_grid * (d : ℝ) * B * ((8 * (d : ℝ)) ^ d * T ^ d) * ((1 + C_ep2) * T ^ (-((1 : ℝ) / 80))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2Kg_W_pow (by positivity)) (by positivity)
      _ = (C_grid * (d : ℝ) * (8 * (d : ℝ)) ^ d * (1 + C_ep2)) * B * (T ^ d * T ^ (-((1 : ℝ) / 80))) := by ring
      _ = (C_grid * (d : ℝ) * (8 * (d : ℝ)) ^ d * (1 + C_ep2)) * B * T ^ ((d : ℝ) - 1 / 80) := by rw [hT_exp]
  -- Terms 4 & 5: Per-box linearization + stress uniformity summed over `k ∈ gridFinset d K_g`
  obtain ⟨q_W, hqW_le, hqW_bd⟩ := hstr k_L hW1 hWsq_R hL_lo hL_hi
  have hbox_comb : ∀ k ∈ gridFinset d K_g,
      |bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
          (gridBox d W k) (K_chart_short d hd U R L w) +
        (((d : ℝ) - 1) / (d : ℝ)) * q_W * W ^ d * EqualAreaDiv.eucDiv d w (boxCenter d (latCorner d W k) W)| ≤
      (C_lin * (W / T) * L + C_M * (d : ℝ) * C18 * W ^ (-((1 : ℝ) / 40))) * B * W ^ d := fun k hk => by
    let z0_k := latCorner d W k
    let zc_k := boxCenter d z0_k W
    let u0_k := R⁻¹ • zc_k
    have hzc_le : ‖zc_k‖ ≤ 4 * (d : ℝ) ^ 2 * T := by
      have h1 := norm_boxCenter_gridBox_le d hW_pos hk
      have h2 := mul_le_mul_of_nonneg_left hKgW_le hd_pos.le
      dsimp only [T_rad] at h2; linarith only [h1, h2]
    have hzc_cstr : ‖zc_k‖ ≤ c_str * R := by
      have hm := mul_le_mul_of_nonneg_left hc1 (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ) ^ 2)
      have hEq : 4 * (d : ℝ) ^ 2 * ((c_str / (4 * (d : ℝ) ^ 2)) * R) = c_str * R := by field_simp [hd_pos.ne']
      linarith only [hzc_le, hm, hEq]
    have hu0_18 : ‖u0_k‖ ≤ 1 / 8 := by
      dsimp only [u0_k]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
      calc R⁻¹ * ‖zc_k‖ ≤ R⁻¹ * (R / 16) := mul_le_mul_of_nonneg_left (hzc_le.trans h4d2_T_R64) (inv_nonneg.mpr hR_pos.le)
        _ = 1 / 16 := by field_simp [hR_pos.ne']
        _ ≤ 1 / 8 := by norm_num
    have hA16 : ‖chartDist d hd u0_k - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 16 := by
      have h1 := hdist u0_k hu0_18
      have h2 : ‖u0_k‖ ≤ 1 / (16 * C_dist) := by
        dsimp only [u0_k]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
        have hm := mul_le_mul_of_nonneg_left hc3 (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ) ^ 2)
        have hEq : 4 * (d : ℝ) ^ 2 * ((1 / (64 * (d : ℝ) ^ 2 * C_dist)) * R) = R / (16 * C_dist) := by
          field_simp [hd_pos.ne', hCdist_pos.ne']; ring
        have h3 : ‖zc_k‖ ≤ R / (16 * C_dist) := by linarith only [hzc_le, hm, hEq]
        calc R⁻¹ * ‖zc_k‖ ≤ R⁻¹ * (R / (16 * C_dist)) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hR_pos.le)
          _ = 1 / (16 * C_dist) := by field_simp [hR_pos.ne', hCdist_pos.ne']
      calc _ ≤ C_dist * ‖u0_k‖ := h1
        _ ≤ C_dist * (1 / (16 * C_dist)) := mul_le_mul_of_nonneg_left h2 hCdist_pos.le
        _ = 1 / 16 := by field_simp [hCdist_pos.ne']
    obtain ⟨M_D, hM_tr, hM_norm, hlin_k⟩ :=
      hlin z0_k hW1 hL1 hWT_rad hTrad_16 h2dW_8 hBrad_pos.le hu0_18 hA16 hw hw0_rad hw1_rad hw2_rad
    have hstr_k := stress_uniformity_scaled hd U k_L (mul_pos hCM_pos hBrad_pos)
      z0_k M_D hM_norm (fun M_op' hM' => hqW_bd z0_k M_op' hzc_cstr hM')
    rw [hM_tr] at hstr_k
    have hlin_k' : |bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
          (boxSet d z0_k W) (K_chart_short d hd U R L w) -
        H_box_deriv d L (chartDist d hd u0_k) (M_D.comp (chartDist d hd u0_k))
          (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (boxSet d z0_k W)| ≤
        (C_lin * (W / T) * L) * B * W ^ d := by
      refine hlin_k.trans_eq ?_
      dsimp only [B_rad, T_rad]; field_simp [hd_pos.ne', hT_pos.ne']; ring
    have hstr_k' : |H_box_deriv d L (chartDist d hd u0_k) (M_D.comp (chartDist d hd u0_k))
          (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (boxSet d z0_k W) +
        (((d : ℝ) - 1) / (d : ℝ)) * q_W * W ^ d * EqualAreaDiv.eucDiv d w zc_k| ≤
        (C_M * (d : ℝ) * C18 * W ^ (-((1 : ℝ) / 40))) * B * W ^ d := by
      refine hstr_k.trans_eq ?_
      have hpow : W ^ ((d : ℝ) - 1 / 40) = W ^ d * W ^ (-((1 : ℝ) / 40)) := by
        rw [show (d : ℝ) - 1 / 40 = (d : ℝ) + -((1 : ℝ) / 40) by ring, Real.rpow_add hW_pos, Real.rpow_natCast]
      rw [hpow]; dsimp only [B_rad]; ring
    have htri := abs_add_le
      (bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
          (boxSet d z0_k W) (K_chart_short d hd U R L w) -
        H_box_deriv d L (chartDist d hd u0_k) (M_D.comp (chartDist d hd u0_k))
          (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (boxSet d z0_k W))
      (H_box_deriv d L (chartDist d hd u0_k) (M_D.comp (chartDist d hd u0_k))
          (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (boxSet d z0_k W) +
        (((d : ℝ) - 1) / (d : ℝ)) * q_W * W ^ d * EqualAreaDiv.eucDiv d w zc_k)
    have hcancel : (bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
          (boxSet d z0_k W) (K_chart_short d hd U R L w) -
        H_box_deriv d L (chartDist d hd u0_k) (M_D.comp (chartDist d hd u0_k))
          (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (boxSet d z0_k W)) +
        (H_box_deriv d L (chartDist d hd u0_k) (M_D.comp (chartDist d hd u0_k))
          (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) (boxSet d z0_k W) +
        (((d : ℝ) - 1) / (d : ℝ)) * q_W * W ^ d * EqualAreaDiv.eucDiv d w zc_k) =
        bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
          (gridBox d W k) (K_chart_short d hd U R L w) +
        (((d : ℝ) - 1) / (d : ℝ)) * q_W * W ^ d * EqualAreaDiv.eucDiv d w zc_k := by
      dsimp only [gridBox, z0_k]; ring
    rw [hcancel] at htri
    linarith only [htri, hlin_k', hstr_k']
  have hErr45 : |(∑ k ∈ gridFinset d K_g,
        bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
          (gridBox d W k) (K_chart_short d hd U R L w)) +
      (((d : ℝ) - 1) / (d : ℝ)) * q_W * ∑ k ∈ gridFinset d K_g, W ^ d * EqualAreaDiv.eucDiv d w (boxCenter d (latCorner d W k) W)| ≤
      ((C_lin * (8 * (d : ℝ)) ^ d + C_M * (d : ℝ) * C18 * (8 * (d : ℝ)) ^ d)) * B * T ^ ((d : ℝ) - 1 / 80) := by
    have hsum_eq : (∑ k ∈ gridFinset d K_g,
          bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
            (gridBox d W k) (K_chart_short d hd U R L w)) +
        (((d : ℝ) - 1) / (d : ℝ)) * q_W * ∑ k ∈ gridFinset d K_g, W ^ d * EqualAreaDiv.eucDiv d w (boxCenter d (latCorner d W k) W) =
        ∑ k ∈ gridFinset d K_g, (bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
            (gridBox d W k) (K_chart_short d hd U R L w) +
          (((d : ℝ) - 1) / (d : ℝ)) * q_W * W ^ d * EqualAreaDiv.eucDiv d w (boxCenter d (latCorner d W k) W)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum_eq]
    have hWL_T : (W / T) * L ≤ T ^ (-((1 : ℝ) / 80)) := by
      have hW_div_T : T ^ ((1 : ℝ) / 2) / T = T ^ (-((1 : ℝ) / 2)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one T, ← Real.rpow_add hT_pos]; norm_num
      calc (W / T) * L ≤ (T ^ ((1 : ℝ) / 2) / T) * T ^ ((1 : ℝ) / 20) :=
            mul_le_mul_of_nonneg_left hL_hiT (div_nonneg hW_pos.le hT_pos.le)
        _ = T ^ (-((9 : ℝ) / 20)) := by
            rw [hW_div_T, ← Real.rpow_add hT_pos]; norm_num
        _ ≤ T ^ (-((1 : ℝ) / 80)) := rpow_le_of_one_le hT1 (by norm_num)
    have hW40_T : W ^ (-((1 : ℝ) / 40)) = T ^ (-((1 : ℝ) / 80)) := by
      dsimp only [W]; rw [← Real.rpow_mul hT_pos.le]; norm_num
    have hT_exp : T ^ d * T ^ (-((1 : ℝ) / 80)) = T ^ ((d : ℝ) - 1 / 80) := by
      rw [← Real.rpow_natCast T d, ← Real.rpow_add hT_pos]; ring_nf
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _k ∈ gridFinset d K_g, ((C_lin * (W / T) * L + C_M * (d : ℝ) * C18 * W ^ (-((1 : ℝ) / 40))) * B * W ^ d) :=
          Finset.sum_le_sum hbox_comb
      _ = ((gridFinset d K_g).card : ℝ) * ((C_lin * ((W / T) * L) + C_M * (d : ℝ) * C18 * W ^ (-((1 : ℝ) / 40))) * B * W ^ d) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = (C_lin * ((W / T) * L) + C_M * (d : ℝ) * C18 * W ^ (-((1 : ℝ) / 40))) * B * ((2 * (K_g : ℝ)) ^ d * W ^ d) := by
          rw [gridFinset_card, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]; ring
      _ ≤ (C_lin * T ^ (-((1 : ℝ) / 80)) + C_M * (d : ℝ) * C18 * T ^ (-((1 : ℝ) / 80))) * B * ((8 * (d : ℝ)) ^ d * T ^ d) := by
          rw [hW40_T]
          have hsum_coeff : C_lin * ((W / T) * L) + C_M * (d : ℝ) * C18 * T ^ (-((1 : ℝ) / 80)) ≤
              C_lin * T ^ (-((1 : ℝ) / 80)) + C_M * (d : ℝ) * C18 * T ^ (-((1 : ℝ) / 80)) := by
            exact add_le_add (mul_le_mul_of_nonneg_left hWL_T hClin_pos.le) le_rfl
          exact mul_le_mul (mul_le_mul_of_nonneg_right hsum_coeff hB_pos.le)
            h2Kg_W_pow (by positivity) (by positivity)
      _ = (C_lin * (8 * (d : ℝ)) ^ d + C_M * (d : ℝ) * C18 * (8 * (d : ℝ)) ^ d) * B * (T ^ d * T ^ (-((1 : ℝ) / 80))) := by ring
      _ = (C_lin * (8 * (d : ℝ)) ^ d + C_M * (d : ℝ) * C18 * (8 * (d : ℝ)) ^ d) * B * T ^ ((d : ℝ) - 1 / 80) := by rw [hT_exp]
  -- Term 6: Riemann sum bound `≤ C_q * d^2 * (8 d)^d * B * T^(d - 1/80)`
  have hErr6 : |(((d : ℝ) - 1) / (d : ℝ)) * q_W *
      ∑ k ∈ gridFinset d K_g, W ^ d * EqualAreaDiv.eucDiv d w (boxCenter d (latCorner d W k) W)| ≤
      (C_q * (d : ℝ) ^ 2 * (8 * (d : ℝ)) ^ d) * B * T ^ ((d : ℝ) - 1 / 80) := by
    have hr := riemann_sum_eucDiv_bound hd hT_pos hW_pos hB_pos.le K_g hT_Kg hw hw_supp hw2
    have hdd1 : |((d : ℝ) - 1) / (d : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (by linarith only [hd2]) hd_pos.le), div_le_one hd_pos]; linarith only
    have hW_T : W / T ≤ T ^ (-((1 : ℝ) / 80)) := by
      dsimp only [W]
      rw [div_eq_mul_inv, ← Real.rpow_neg_one T, ← Real.rpow_add hT_pos]
      exact rpow_le_of_one_le hT1 (by norm_num)
    have hT_exp : T ^ d * T ^ (-((1 : ℝ) / 80)) = T ^ ((d : ℝ) - 1 / 80) := by
      rw [← Real.rpow_natCast T d, ← Real.rpow_add hT_pos]; ring_nf
    rw [abs_mul, abs_mul]
    calc |((d : ℝ) - 1) / (d : ℝ)| * |q_W| * |∑ k ∈ gridFinset d K_g, W ^ d * EqualAreaDiv.eucDiv d w (boxCenter d (latCorner d W k) W)|
        ≤ (1 * C_q) * ((d : ℝ) ^ 2 * (2 * (K_g : ℝ) * W) ^ d * B * (W / T)) :=
          mul_le_mul (mul_le_mul hdd1 hqW_le (abs_nonneg _) zero_le_one) hr (abs_nonneg _) (by positivity)
      _ ≤ C_q * ((d : ℝ) ^ 2 * ((8 * (d : ℝ)) ^ d * T ^ d) * B * T ^ (-((1 : ℝ) / 80))) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2KgW_pow (sq_nonneg _)) hB_pos.le)
              hW_T (div_nonneg hW_pos.le hT_pos.le) (by positivity)) hCq_pos.le
      _ = (C_q * (d : ℝ) ^ 2 * (8 * (d : ℝ)) ^ d) * B * (T ^ d * T ^ (-((1 : ℝ) / 80))) := by ring
      _ = (C_q * (d : ℝ) ^ 2 * (8 * (d : ℝ)) ^ d) * B * T ^ ((d : ℝ) - 1 / 80) := by rw [hT_exp]
  -- Combine all 6 error terms via telescope + divide by `2 * ρ_sph d > 0`!
  have h2ρ_pos : 0 < 2 * ρ_sph d := mul_pos zero_lt_two (ρ_sph_pos d)
  have htot : |2 * ρ_sph d * ∫ u : Ed d, (R ^ (-((d : ℝ) - 1)) *
      (U_full d N x (eaUnitSphere d hd U (R⁻¹ • u)).1 - (N : ℝ))) *
      EqualAreaDiv.eucDiv d w u ∂volume| ≤
      (2 * C_tail * (d : ℝ) ^ (d + 1) + C_ext * (d : ℝ) ^ (d + 1) * C_ep1 +
        C_grid * (d : ℝ) * (8 * (d : ℝ)) ^ d * (1 + C_ep2) + C_lin * (8 * (d : ℝ)) ^ d +
        C_M * (d : ℝ) * C18 * (8 * (d : ℝ)) ^ d + C_q * (d : ℝ) ^ 2 * (8 * (d : ℝ)) ^ d) *
        B * T ^ ((d : ℝ) - 1 / 80) := by
    rw [← hfv, hsp]
    let a1 := B_sph_smooth d N x (eaMicroPush d hd U R w) (fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) L))
    let a2 := B_sph d N x (eaMicroPush d hd U R w) (shortKDeriv ((d : ℝ) - 1) L) -
      bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
        (gridUnion d W K_g) (K_chart_short d hd U R L w)
    let a3 := bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
        (gridUnion d W K_g) (K_chart_short d hd U R L w) -
      ∑ k ∈ gridFinset d K_g, bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
        (gridBox d W k) (K_chart_short d hd U R L w)
    let a45 := (∑ k ∈ gridFinset d K_g, bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
        (gridBox d W k) (K_chart_short d hd U R L w)) +
      (((d : ℝ) - 1) / (d : ℝ)) * q_W * ∑ k ∈ gridFinset d K_g, W ^ d * EqualAreaDiv.eucDiv d w (boxCenter d (latCorner d W k) W)
    let a6 := (((d : ℝ) - 1) / (d : ℝ)) * q_W *
      ∑ k ∈ gridFinset d K_g, W ^ d * EqualAreaDiv.eucDiv d w (boxCenter d (latCorner d W k) W)
    have htel : B_sph d N x (eaMicroPush d hd U R w) (shortKDeriv ((d : ℝ) - 1) L) + a1 = a1 + a2 + a3 + a45 - a6 := by
      dsimp only [a1, a2, a3, a45, a6]; ring
    rw [htel]
    have ht1 := abs_sub (a1 + a2 + a3 + a45) a6
    have ht2 := abs_add_le (a1 + a2 + a3) a45
    have ht3 := abs_add_le (a1 + a2) a3
    have ht4 := abs_add_le a1 a2
    linarith only [ht1, ht2, ht3, ht4, hErr1, hErr2, hErr3, hErr45, hErr6]
  rw [abs_mul, abs_of_pos h2ρ_pos] at htot
  have hmul := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr h2ρ_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ h2ρ_pos.ne', one_mul] at hmul
  exact hmul.trans_eq (by ring)

/-- Main divergence-average theorem (Eq. (20)): `TwoWindowCompHyp d hd → DivAvgHyp d hd`. -/
theorem potential_div_avg_of_two_window (d : ℕ) (hd : 2 ≤ d) (h17 : TwoWindowCompHyp d hd) :
    DivAvgHyp d hd := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  obtain ⟨c_str, C_q, C18, N0_str, hcstr_pos, hcstr_le, hCq_pos, hC18_pos, hN0_str, hstr⟩ :=
    stress_uniformity d hd h17
  obtain ⟨C_tail, hCtail_pos, htail⟩ := B_sph_tail_bound d hd
  obtain ⟨C_ext, hCext_pos, hext⟩ := B_sph_short_pullback_grid d hd
  obtain ⟨C_grid, hCgrid_pos, hgrid⟩ := bivSignedOffDiag_grid_diag_approx d hd
  obtain ⟨C_M, C_lin, hCM_pos, hClin_pos, hlin⟩ :=
    box_linearization_bound d hd (div_pos (c_sep_pos hd) zero_lt_two) (ρ_sph_pos d)
  obtain ⟨C_sm, hCsm_pos, hsm⟩ := div_avg_small_T d hd
  obtain ⟨C_dist, hCdist_pos, hdist⟩ := norm_chartDist_sub_id d hd
  obtain ⟨C_ep1, hCep1_pos, hep1⟩ := rpow_mul_exp_neg_sq_le (c := 16) (by norm_num) (4 * d + 1)
  obtain ⟨C_ep2, hCep2_pos, hep2⟩ := rpow_mul_exp_neg_sq_le (c := 16) (by norm_num) 1
  let c_div : ℝ := min (c_str / (4 * (d : ℝ) ^ 2)) (min (1 / (64 * (d : ℝ) ^ 2)) (1 / (64 * (d : ℝ) ^ 2 * C_dist)))
  let C_big : ℝ := (2 * ρ_sph d)⁻¹ * (2 * C_tail * (d : ℝ) ^ (d + 1) + C_ext * (d : ℝ) ^ (d + 1) * C_ep1 +
    C_grid * (d : ℝ) * (8 * (d : ℝ)) ^ d * (1 + C_ep2) + C_lin * (8 * (d : ℝ)) ^ d +
    C_M * (d : ℝ) * C18 * (8 * (d : ℝ)) ^ d + C_q * (d : ℝ) ^ 2 * (8 * (d : ℝ)) ^ d)
  let C_small : ℝ := C_sm * ((2 : ℝ) ^ (20 : ℕ)) ^ ((1 : ℝ) / 80)
  let C20 : ℝ := max C_big C_small
  have hcdiv_pos : 0 < c_div := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hcdiv_le : c_div ≤ 1 / 16 := by
    have h1 : c_div ≤ 1 / (64 * (d : ℝ) ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 1 / (64 * (d : ℝ) ^ 2) ≤ 1 / 16 := by
      apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
      have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (by linarith only [hd2])
      linarith only [hd1]
    exact h1.trans h2
  have h2ρ_pos : 0 < 2 * ρ_sph d := mul_pos zero_lt_two (ρ_sph_pos d)
  have hCbig_pos : 0 < C_big := by
    dsimp only [C_big]
    exact mul_pos (inv_pos.mpr h2ρ_pos) (by positivity)
  have hC20_pos : 0 < C20 := lt_of_lt_of_le hCbig_pos (le_max_left _ _)
  refine ⟨c_div, C20, N0_str, hcdiv_pos, hcdiv_le, hC20_pos, hN0_str,
    fun {N} hN {x} hx U {T B} hT1 hTR hB {w} hw hw_supp hw_bd => ?_⟩
  have hN2 : 2 ≤ N := le_trans hN0_str hN
  have hT_pos : 0 < T := by linarith only [hT1]
  obtain ⟨hw0, hw1, hw2⟩ := deriv_bounds_of_iterated hT_pos hw_bd
  -- Degenerate case `B = 0` (`w = 0`, hence `eucDiv d w = 0`)
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have hw_zero : w = 0 := funext fun u => norm_le_zero_iff.mp (by simpa using hw0 u)
    have hdiv_zero : ∀ u : Ed d, EqualAreaDiv.eucDiv d w u = 0 := fun u => by
      rw [hw_zero]; unfold EqualAreaDiv.eucDiv; simp
    simp only [hdiv_zero, mul_zero, integral_zero, abs_zero, zero_mul, le_refl]
  -- Case split: `T < 2 ^ 20` (small `T`) vs `2 ^ 20 ≤ T` (large `T`)
  by_cases hT_big : (2 : ℝ) ^ (20 : ℕ) ≤ T
  · have h1 := div_avg_large_T hd hN2 hx U hcstr_pos hCq_pos hC18_pos hCtail_pos hCext_pos hCgrid_pos
      hCM_pos hClin_pos hCdist_pos hCep1_pos hCep2_pos
      (fun {W'} k_L' hW1' hW2' hlo' hhi' => hstr hN hx U k_L' hW1' hW2' hlo' hhi')
      (fun {T' L' B'} h1 h2 h3 h4 {w'} h5 h6 h7 h8 h9 => htail hN2 hx U h1 h2 h3 h4 h5 h6 h7 h8 h9)
      (fun {T' W' L' B'} {K_g'} h1 h2 h3 h4 h5 h6 {w'} h7 h8 h9 h10 => hext hN2 hx U h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
      (fun {T' W' L' δ' B'} {K_g'} h1 h2 h3 h4 h5 h6 h7 h8 {w'} h9 h10 h11 => hgrid hN2 hx U h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
      (fun z0' {W' L' T' B'} h1 h2 h3 h4 h5 h6 h7 h8 {w'} h9 h10 h11 h12 =>
        hlin U (R_scale_ge_one (by omega)) (chartCard d hd U N x) (chartPts d hd U N x)
          (chartPts_separation hd hN2 U hx) z0' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
      hdist hep1 hep2 hT_big hTR hB_pos hw hw_supp hw0 hw1 hw2
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hB) (Real.rpow_nonneg hT_pos.le _))
  · push Not at hT_big
    have hdT_16 : (d : ℝ) * T ≤ R_scale d N / 16 := by
      have hc2 : T ≤ (1 / (64 * (d : ℝ) ^ 2)) * R_scale d N :=
        hTR.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (R_scale_pos (by omega)).le)
      have hm := mul_le_mul_of_nonneg_left hc2 hd_pos.le
      have hEq : (d : ℝ) * ((1 / (64 * (d : ℝ) ^ 2)) * R_scale d N) = R_scale d N / (64 * (d : ℝ)) := by
        field_simp [hd_pos.ne']
      have h16 : (16 : ℝ) ≤ 64 * (d : ℝ) := by linarith only [hd2]
      exact (by linarith only [hm, hEq] : (d : ℝ) * T ≤ R_scale d N / (64 * (d : ℝ))).trans
        (div_le_div_of_nonneg_left (R_scale_pos (by omega)).le (by norm_num) h16)
    have hsm_bd := hsm hN2 hx U hT1 hdT_16 hB hw hw_supp hw1
    have hT_pow : T ^ d ≤ ((2 : ℝ) ^ (20 : ℕ)) ^ ((1 : ℝ) / 80) * T ^ ((d : ℝ) - 1 / 80) := by
      have hsplit : T ^ d = T ^ ((1 : ℝ) / 80) * T ^ ((d : ℝ) - 1 / 80) := by
        rw [← Real.rpow_add hT_pos, show (1 : ℝ) / 80 + ((d : ℝ) - 1 / 80) = (d : ℝ) by ring, Real.rpow_natCast]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hT_pos.le hT_big.le (by norm_num)) (Real.rpow_nonneg hT_pos.le _)
    calc _ ≤ C_sm * B * T ^ d := hsm_bd
      _ ≤ C_sm * B * (((2 : ℝ) ^ (20 : ℕ)) ^ ((1 : ℝ) / 80) * T ^ ((d : ℝ) - 1 / 80)) :=
          mul_le_mul_of_nonneg_left hT_pow (by positivity)
      _ = C_small * B * T ^ ((d : ℝ) - 1 / 80) := by dsimp only [C_small]; ring
      _ ≤ C20 * B * T ^ ((d : ℝ) - 1 / 80) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hB) (Real.rpow_nonneg hT_pos.le _)

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvg
