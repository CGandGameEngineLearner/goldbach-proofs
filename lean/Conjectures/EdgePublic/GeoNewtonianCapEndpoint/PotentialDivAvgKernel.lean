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
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgBase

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
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgBase

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgKernel

/-! ### Elementary Harmonic-Square and Sphere Gaussian Bounds -/

/-- Elementary telescoping bound `∑_{k=1}^{M-1} 1 / k^2 ≤ 2`. -/
private lemma sum_inv_sq_Ico_le_two (M : ℕ) :
    ∑ k ∈ Finset.Ico 1 M, ((k : ℝ) ^ 2)⁻¹ ≤ 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rcases m with _ | _ | n
    · simp
    · simp
    · have hle : ∑ k ∈ Finset.Ico 1 (n + 3), ((k : ℝ) ^ 2)⁻¹ ≤ 2 - ((n + 2 : ℝ))⁻¹ := by
        clear ih
        induction n with
        | zero =>
          have hset : Finset.Ico 1 3 = {1, 2} := by decide
          rw [hset, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
          norm_num
        | succ r ihr =>
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 3)]
          have hstep : ((r + 3 : ℝ) ^ 2)⁻¹ ≤ ((r + 2 : ℝ))⁻¹ - ((r + 3 : ℝ))⁻¹ := by
            have hp2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
            have hp3 : (0 : ℝ) < (r : ℝ) + 3 := by positivity
            have hdiff : ((r : ℝ) + 2)⁻¹ - ((r : ℝ) + 3)⁻¹ = (((r : ℝ) + 2) * ((r : ℝ) + 3))⁻¹ := by
              field_simp [hp2.ne', hp3.ne']; ring
            rw [hdiff]
            exact inv_anti₀ (mul_pos hp2 hp3) (by nlinarith only [hp2, hp3])
          have hr3 : ((r + 3 : ℕ) : ℝ) = (r : ℝ) + 3 := by push_cast; ring
          have hr1 : ((r + 1 : ℕ) : ℝ) + 2 = (r : ℝ) + 3 := by push_cast; ring
          rw [hr3, hr1]
          linarith only [ihr, hstep]
      have hpos : (0 : ℝ) ≤ ((n + 2 : ℝ))⁻¹ := by positivity
      linarith only [hle, hpos]

/-- Discrete Gaussian sum over minimizer points on `S^d`: `∑_j exp(-(R * ‖x_j - z‖)^2 / (4 L^2)) ≤ C_gs * L^d`. -/
lemma sphere_gauss_sum_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_gs > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (z : Sphere d) {L : ℝ}, 1 ≤ L →
        ∑ j : Fin N, Real.exp (-(R_scale d N * ‖(x j).1 - z.1‖) ^ 2 / (4 * L ^ 2)) ≤ C_gs * L ^ d := by
  obtain ⟨C_pack, hCpack_pos, hpack⟩ := cap_point_count_le hd
  obtain ⟨C_epd, hCepd_pos, hCepd⟩ := rpow_mul_exp_neg_sq_le (c := 4) (by norm_num) (d + 2)
  let C_gs : ℝ := 2 * C_pack + 4 * C_pack * (2 : ℝ) ^ d * C_epd
  refine ⟨C_gs, by positivity, fun {N} hN {x} hx z {L} hL1 => ?_⟩
  let R : ℝ := R_scale d N
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have hL_pos : 0 < L := by linarith only [hL1]
  have hRh : ∀ r : ℝ, r / hScale d N = R * r := fun r => by
    dsimp only [R, R_scale]; rw [div_eq_mul_inv, mul_comm]
  let M_max : ℕ := Nat.ceil (2 * R / L) + 1
  let A : ℕ → Finset (Fin N) := fun k =>
    Finset.univ.filter fun j : Fin N =>
      (k : ℝ) * (L / R) ≤ ‖(x j).1 - z.1‖ ∧ ‖(x j).1 - z.1‖ < ((k : ℝ) + 1) * (L / R)
  have hdisj : Set.PairwiseDisjoint (Finset.range M_max : Set ℕ) A := by
    intro k1 _ k2 _ hne
    show Disjoint (A k1) (A k2)
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := (Finset.mem_filter.mp hj2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : ((k1 : ℝ) + 1) ≤ (k2 : ℝ) := by exact_mod_cast hlt
      have hmul : ((k1 : ℝ) + 1) * (L / R) ≤ (k2 : ℝ) * (L / R) :=
        mul_le_mul_of_nonneg_right hk (div_nonneg hL_pos.le hR_pos.le)
      linarith only [h1.2, h2.1, hmul]
    · have hk : ((k2 : ℝ) + 1) ≤ (k1 : ℝ) := by exact_mod_cast hgt
      have hmul : ((k2 : ℝ) + 1) * (L / R) ≤ (k1 : ℝ) * (L / R) :=
        mul_le_mul_of_nonneg_right hk (div_nonneg hL_pos.le hR_pos.le)
      linarith only [h2.2, h1.1, hmul]
  have hcov : (Finset.univ : Finset (Fin N)) = (Finset.range M_max).biUnion A := by
    ext j; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, true_iff]
    let u : ℝ := R * ‖(x j).1 - z.1‖ / L
    have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg hR_pos.le (norm_nonneg _)) hL_pos.le
    have hdist2 : ‖(x j).1 - z.1‖ ≤ 2 := by
      have h := norm_sub_le (x j).1 z.1
      rw [norm_sphere_val (x j), norm_sphere_val z] at h; linarith only [h]
    have hu_le : u ≤ 2 * R / L := by
      dsimp only [u]; exact div_le_div_of_nonneg_right
        (calc R * ‖(x j).1 - z.1‖ ≤ R * 2 := mul_le_mul_of_nonneg_left hdist2 hR_pos.le
          _ = 2 * R := mul_comm _ _) hL_pos.le
    refine ⟨Nat.floor u, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_, ?_⟩⟩
    · have hfl : (Nat.floor u : ℝ) ≤ (Nat.ceil (2 * R / L) : ℝ) :=
        (Nat.floor_le hu_nn).trans (hu_le.trans (Nat.le_ceil _))
      have hnat : Nat.floor u ≤ Nat.ceil (2 * R / L) := by exact_mod_cast hfl
      dsimp only [M_max]; omega
    · have h1 := Nat.floor_le hu_nn
      have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg hL_pos.le hR_pos.le)
      have hEq : u * (L / R) = ‖(x j).1 - z.1‖ := by dsimp only [u]; field_simp [hL_pos.ne', hR_pos.ne']
      rwa [hEq] at h2
    · have h1 := Nat.lt_floor_add_one u
      have h2 := mul_lt_mul_of_pos_right h1 (div_pos hL_pos hR_pos)
      have hEq : u * (L / R) = ‖(x j).1 - z.1‖ := by dsimp only [u]; field_simp [hL_pos.ne', hR_pos.ne']
      rwa [hEq] at h2
  rw [hcov, Finset.sum_biUnion hdisj]
  have hM_pos : 1 ≤ M_max := by dsimp only [M_max]; omega
  rw [show Finset.range M_max = insert 0 (Finset.Ico 1 M_max) from by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega]
  rw [Finset.sum_insert (by simp)]
  have h0_bd : ∑ j ∈ A 0, Real.exp (-(R * ‖(x j).1 - z.1‖) ^ 2 / (4 * L ^ 2)) ≤ 2 * C_pack * L ^ d := by
    have hsub : A 0 ⊆ Finset.univ.filter fun j : Fin N => ‖(x j).1 - z.1‖ ≤ L / R := fun j hj => by
      have h := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      simpa using h.2.le
    have hcard : ((A 0).card : ℝ) ≤ 2 * C_pack * L ^ d := by
      have hc1 : ((A 0).card : ℝ) ≤ ((Finset.univ.filter fun j : Fin N => ‖(x j).1 - z.1‖ ≤ L / R).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hc2 := hpack hN hx z (div_pos hL_pos hR_pos)
      rw [hRh, mul_div_cancel₀ _ hR_pos.ne'] at hc2
      have h1_le_Ld : (1 : ℝ) ≤ L ^ d := one_le_pow₀ hL1
      exact (hc1.trans hc2).trans (by nlinarith only [hCpack_pos, h1_le_Ld])
    calc ∑ j ∈ A 0, Real.exp (-(R * ‖(x j).1 - z.1‖) ^ 2 / (4 * L ^ 2))
        ≤ ∑ _j ∈ A 0, (1 : ℝ) := Finset.sum_le_sum fun j _ =>
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      _ = ((A 0).card : ℝ) := by simp
      _ ≤ 2 * C_pack * L ^ d := hcard
  have hk_bd : ∀ k ∈ Finset.Ico 1 M_max,
      ∑ j ∈ A k, Real.exp (-(R * ‖(x j).1 - z.1‖) ^ 2 / (4 * L ^ 2)) ≤
        (2 * C_pack * (2 : ℝ) ^ d * C_epd * L ^ d) * ((k : ℝ) ^ 2)⁻¹ := fun k hk => by
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hsub : A k ⊆ Finset.univ.filter fun j : Fin N => ‖(x j).1 - z.1‖ ≤ ((k : ℝ) + 1) * (L / R) := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.2.le⟩
    have hcard : ((A k).card : ℝ) ≤ 2 * C_pack * (2 : ℝ) ^ d * (k : ℝ) ^ d * L ^ d := by
      have hc1 : ((A k).card : ℝ) ≤ ((Finset.univ.filter fun j : Fin N => ‖(x j).1 - z.1‖ ≤ ((k : ℝ) + 1) * (L / R)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hc2 := hpack hN hx z (r := ((k : ℝ) + 1) * (L / R)) (mul_pos (by positivity) (div_pos hL_pos hR_pos))
      rw [hRh, show R * (((k : ℝ) + 1) * (L / R)) = ((k : ℝ) + 1) * L by field_simp [hR_pos.ne']] at hc2
      have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith only [this]
      have hpow : (((k : ℝ) + 1) * L) ^ d ≤ (2 : ℝ) ^ d * (k : ℝ) ^ d * L ^ d := by
        calc (((k : ℝ) + 1) * L) ^ d ≤ ((2 * (k : ℝ)) * L) ^ d :=
              pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hk1_le hL_pos.le) d
          _ = (2 : ℝ) ^ d * (k : ℝ) ^ d * L ^ d := by rw [mul_pow, mul_pow]
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ d * (k : ℝ) ^ d * L ^ d := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ (k : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hk1)
        have h3 : (1 : ℝ) ≤ L ^ d := one_le_pow₀ hL1
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
      exact (hc1.trans hc2).trans (by
        calc C_pack * (1 + (((k : ℝ) + 1) * L) ^ d)
            ≤ C_pack * ((2 : ℝ) ^ d * (k : ℝ) ^ d * L ^ d + (2 : ℝ) ^ d * (k : ℝ) ^ d * L ^ d) :=
              mul_le_mul_of_nonneg_left (add_le_add h1_le hpow) hCpack_pos.le
          _ = 2 * C_pack * (2 : ℝ) ^ d * (k : ℝ) ^ d * L ^ d := by ring)
    have hexp : ∀ j ∈ A k, Real.exp (-(R * ‖(x j).1 - z.1‖) ^ 2 / (4 * L ^ 2)) ≤ Real.exp (-((k : ℝ) ^ 2) / 4) := fun j hj => by
      have hge := (Finset.mem_filter.mp hj).2.1
      have hge2 : (k : ℝ) * L ≤ R * ‖(x j).1 - z.1‖ := by
        have hm := mul_le_mul_of_nonneg_left hge hR_pos.le
        rwa [show R * ((k : ℝ) * (L / R)) = (k : ℝ) * L by field_simp [hR_pos.ne']] at hm
      have hsq : ((k : ℝ) * L) ^ 2 ≤ (R * ‖(x j).1 - z.1‖) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hk_pos.le hL_pos.le) hge2 2
      refine Real.exp_le_exp.mpr ?_
      have hEq : -((k : ℝ) ^ 2) / 4 = -(((k : ℝ) * L) ^ 2) / (4 * L ^ 2) := by
        rw [mul_pow]; field_simp [hL_pos.ne']
      rw [hEq]
      exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
    have hkd_exp : (k : ℝ) ^ d * Real.exp (-((k : ℝ) ^ 2) / 4) ≤ C_epd * ((k : ℝ) ^ 2)⁻¹ := by
      have h1 := hCepd (k : ℝ) hk_pos.le
      rw [pow_add] at h1
      have hmul := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (sq_nonneg (k : ℝ)))
      have hcancel : (k : ℝ) ^ d * (k : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ 2) / 4) * ((k : ℝ) ^ 2)⁻¹ =
          (k : ℝ) ^ d * Real.exp (-((k : ℝ) ^ 2) / 4) := by field_simp [hk_pos.ne']
      rwa [hcancel] at hmul
    calc ∑ j ∈ A k, Real.exp (-(R * ‖(x j).1 - z.1‖) ^ 2 / (4 * L ^ 2))
        ≤ ∑ _j ∈ A k, Real.exp (-((k : ℝ) ^ 2) / 4) := Finset.sum_le_sum hexp
      _ = ((A k).card : ℝ) * Real.exp (-((k : ℝ) ^ 2) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * C_pack * (2 : ℝ) ^ d * (k : ℝ) ^ d * L ^ d) * Real.exp (-((k : ℝ) ^ 2) / 4) :=
          mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ = (2 * C_pack * (2 : ℝ) ^ d * L ^ d) * ((k : ℝ) ^ d * Real.exp (-((k : ℝ) ^ 2) / 4)) := by ring
      _ ≤ (2 * C_pack * (2 : ℝ) ^ d * L ^ d) * (C_epd * ((k : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hkd_exp (by positivity)
      _ = (2 * C_pack * (2 : ℝ) ^ d * C_epd * L ^ d) * ((k : ℝ) ^ 2)⁻¹ := by ring
  have htail : ∑ k ∈ Finset.Ico 1 M_max, ∑ j ∈ A k, Real.exp (-(R * ‖(x j).1 - z.1‖) ^ 2 / (4 * L ^ 2)) ≤
      4 * C_pack * (2 : ℝ) ^ d * C_epd * L ^ d := by
    calc _ ≤ ∑ k ∈ Finset.Ico 1 M_max, (2 * C_pack * (2 : ℝ) ^ d * C_epd * L ^ d) * ((k : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum hk_bd
      _ = (2 * C_pack * (2 : ℝ) ^ d * C_epd * L ^ d) * ∑ k ∈ Finset.Ico 1 M_max, ((k : ℝ) ^ 2)⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * C_pack * (2 : ℝ) ^ d * C_epd * L ^ d) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le_two M_max) (by positivity)
      _ = 4 * C_pack * (2 : ℝ) ^ d * C_epd * L ^ d := by ring
  calc _ ≤ 2 * C_pack * L ^ d + 4 * C_pack * (2 : ℝ) ^ d * C_epd * L ^ d := add_le_add h0_bd htail
    _ = C_gs * L ^ d := by dsimp only [C_gs]; ring

/-- Continuous Gaussian integral over `S^d`: `N * ∫ exp(-(R * ‖η - z‖)^2 / (4 L^2)) dσ ≤ C_gi * L^d`. -/
lemma sphere_gauss_int_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_gi > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ (z : Sphere d) {L : ℝ}, 1 ≤ L →
      (N : ℝ) * ∫ η : Sphere d, Real.exp (-(R_scale d N * ‖η.1 - z.1‖) ^ 2 / (4 * L ^ 2)) ∂(σ d) ≤
        C_gi * L ^ d := by
  obtain ⟨C1, hC1_pos, hC1⟩ := rpow_mul_exp_neg_sq_le (c := 4) (by norm_num) (d - 1)
  obtain ⟨C2, hC2_pos, hC2⟩ := rpow_mul_exp_neg_sq_le (c := 4) (by norm_num) (d + 1)
  have hcap_pos : 0 < capA d 2 := capA_two_pos hd
  let C_gi : ℝ := (capA d 2)⁻¹ * (C1 + C2) * (Real.pi / 2)
  refine ⟨C_gi, by positivity, fun {N} hN z {L} hL1 => ?_⟩
  let R : ℝ := R_scale d N
  have hR_pos : 0 < R := R_scale_pos hN
  have hL_pos : 0 < L := by linarith only [hL1]
  let f : Sphere d → ℝ := fun η => Real.exp (-(R * ‖η.1 - z.1‖) ^ 2 / (4 * L ^ 2))
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp (((((continuous_subtype_val.sub continuous_const).norm.const_mul R).pow 2).neg).div_const _)
  have hf_eq : ∫ η : Sphere d, f η ∂(σ d) = (∫⁻ η : Sphere d, ENNReal.ofReal (f η) ∂(σ d)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le) hf_cont.aestronglyMeasurable
  let h : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-(R * t) ^ 2 / (4 * L ^ 2)))
  have hh_meas : Measurable h :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (((((continuous_id.const_mul R).pow 2).neg).div_const _))).measurable
  have hzon := lintegral_zonal_dist hd z h hh_meas
  let g_dom : ℝ → ℝ := fun t => (C1 + C2) * (L / R) ^ (d - 1) * (1 + (R * t / L) ^ 2)⁻¹
  have hg_cont : Continuous g_dom :=
    continuous_const.mul ((continuous_const.add (((continuous_id.const_mul R).div_const L).pow 2)).inv₀
      (fun t => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))))
  have hpt_le : ∀ t ∈ Ioo (0 : ℝ) 2,
      h t * ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) ≤
        ENNReal.ofReal (g_dom t) := fun t ht => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht0 : 0 ≤ t := ht.1.le
    have h1_sub_nn : 0 ≤ 1 - t ^ 2 / 4 := by nlinarith only [ht.1, ht.2]
    have h1_sub_le : 1 - t ^ 2 / 4 ≤ 1 := by nlinarith only [ht.1]
    have hpow_le1 : (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤ 1 := by
      have hexp_nn : (0 : ℝ) ≤ ((d : ℝ) - 2) / 2 := by
        have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith only [hd2]
      exact Real.rpow_le_one h1_sub_nn h1_sub_le hexp_nn
    let u : ℝ := R * t / L
    have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg hR_pos.le ht0) hL_pos.le
    have hprod_le : (1 + u ^ 2) * (u ^ (d - 1) * Real.exp (-(u ^ 2) / 4)) ≤ C1 + C2 := by
      have ha := hC1 u hu_nn
      have hb := hC2 u hu_nn
      have hexp_u : u ^ (d + 1) = u ^ 2 * u ^ (d - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hexp_u] at hb
      calc (1 + u ^ 2) * (u ^ (d - 1) * Real.exp (-(u ^ 2) / 4))
          = u ^ (d - 1) * Real.exp (-(u ^ 2) / 4) + u ^ 2 * u ^ (d - 1) * Real.exp (-(u ^ 2) / 4) := by ring
        _ ≤ C1 + C2 := add_le_add ha hb
    have hu_bd : u ^ (d - 1) * Real.exp (-(u ^ 2) / 4) ≤ (C1 + C2) * (1 + u ^ 2)⁻¹ :=
      (le_mul_inv_iff₀ (by positivity : 0 < 1 + u ^ 2)).mpr (by linarith only [hprod_le])
    have ht_eq : t = (L / R) * u := by dsimp only [u]; field_simp [hL_pos.ne', hR_pos.ne']
    have hexp_eq : -(R * t) ^ 2 / (4 * L ^ 2) = -(u ^ 2) / 4 := by
      dsimp only [u]; rw [div_pow]; field_simp [hL_pos.ne']
    calc Real.exp (-(R * t) ^ 2 / (4 * L ^ 2)) * (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2))
        ≤ Real.exp (-(R * t) ^ 2 / (4 * L ^ 2)) * (t ^ (d - 1) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le1 (pow_nonneg ht0 _)) (Real.exp_pos _).le
      _ = (L / R) ^ (d - 1) * (u ^ (d - 1) * Real.exp (-(u ^ 2) / 4)) := by
          rw [mul_one, hexp_eq, ht_eq, mul_pow]; ring
      _ ≤ (L / R) ^ (d - 1) * ((C1 + C2) * (1 + u ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hu_bd (pow_nonneg (div_nonneg hL_pos.le hR_pos.le) _)
      _ = g_dom t := by dsimp only [g_dom, u]; ring
  have hftc : ∫ t in (0 : ℝ)..2, (1 + (R * t / L) ^ 2)⁻¹ = (L / R) * Real.arctan (2 * R / L) := by
    let F : ℝ → ℝ := fun t => (L / R) * Real.arctan (R * t / L)
    have hF : ∀ t ∈ uIcc (0 : ℝ) 2, HasDerivAt F ((1 + (R * t / L) ^ 2)⁻¹) t := fun t _ => by
      have hlin : HasDerivAt (fun s : ℝ => R * s / L) (R / L) t := by
        simpa [mul_div_assoc] using ((hasDerivAt_id t).const_mul R).div_const L
      have hat := (Real.hasDerivAt_arctan (R * t / L)).comp t hlin
      have hsc := hat.const_mul (L / R)
      refine hsc.congr_deriv ?_
      field_simp [hL_pos.ne', hR_pos.ne']
    have hci : IntervalIntegrable (fun t : ℝ => (1 + (R * t / L) ^ 2)⁻¹) volume 0 2 :=
      ((continuous_const.add (((continuous_id.const_mul R).div_const L).pow 2)).inv₀
        (fun t => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))).intervalIntegrable 0 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci]
    dsimp only [F]; simp only [mul_zero, zero_div, Real.arctan_zero, sub_zero, mul_comm R 2]
  have hg_int : IntegrableOn g_dom (Ioo 0 2) volume :=
    (hg_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hlint_le : ∫⁻ t in Ioo (0 : ℝ) 2,
        h t * ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) ≤
      ENNReal.ofReal ((C1 + C2) * (L / R) ^ (d - 1) * ((L / R) * (Real.pi / 2))) := by
    calc _ ≤ ∫⁻ t in Ioo (0 : ℝ) 2, ENNReal.ofReal (g_dom t) :=
          setLIntegral_mono' measurableSet_Ioo hpt_le
      _ = ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 2, g_dom t) :=
          (ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun _ =>
            mul_nonneg (mul_nonneg (by linarith only [hC1_pos, hC2_pos]) (pow_nonneg (div_nonneg hL_pos.le hR_pos.le) _))
              (inv_nonneg.mpr (add_nonneg zero_le_one (sq_nonneg _))))).symm
      _ = ENNReal.ofReal (∫ t in (0 : ℝ)..2, g_dom t) := by
          rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), integral_Ioc_eq_integral_Ioo]
      _ = ENNReal.ofReal ((C1 + C2) * (L / R) ^ (d - 1) * ((L / R) * Real.arctan (2 * R / L))) := by
          dsimp only [g_dom]; rw [intervalIntegral.integral_const_mul, hftc]
      _ ≤ ENNReal.ofReal ((C1 + C2) * (L / R) ^ (d - 1) * ((L / R) * (Real.pi / 2))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two _).le (div_nonneg hL_pos.le hR_pos.le)) (by positivity))
  have hf_le : ∫ η : Sphere d, f η ∂(σ d) ≤
      (capA d 2)⁻¹ * ((C1 + C2) * (L / R) ^ (d - 1) * ((L / R) * (Real.pi / 2))) := by
    rw [hf_eq, show (∫⁻ η : Sphere d, ENNReal.ofReal (f η) ∂(σ d)) =
      (ENNReal.ofReal (capA d 2))⁻¹ *
        ∫⁻ t in Ioo (0 : ℝ) 2, h t * ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) from hzon]
    have hprod_le : (ENNReal.ofReal (capA d 2))⁻¹ *
          ∫⁻ t in Ioo (0 : ℝ) 2, h t * ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) ≤
        ENNReal.ofReal ((capA d 2)⁻¹ * ((C1 + C2) * (L / R) ^ (d - 1) * ((L / R) * (Real.pi / 2)))) := by
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hcap_pos.le), ENNReal.ofReal_inv_of_pos hcap_pos]
      exact mul_le_mul_of_nonneg_left hlint_le (zero_le : (0 : ℝ≥0∞) ≤ _)
    have hne : ENNReal.ofReal ((capA d 2)⁻¹ * ((C1 + C2) * (L / R) ^ (d - 1) * ((L / R) * (Real.pi / 2)))) ≠ ⊤ :=
      ENNReal.ofReal_ne_top
    exact (ENNReal.toReal_mono hne hprod_le).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hRd : R ^ d = (N : ℝ) := R_scale_pow_d (by omega) hN
  have hpow_d : (L / R) ^ (d - 1) * (L / R) = L ^ d / (N : ℝ) := by
    rw [← pow_succ, show d - 1 + 1 = d by omega, div_pow, hRd]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  calc (N : ℝ) * ∫ η : Sphere d, f η ∂(σ d)
      ≤ (N : ℝ) * ((capA d 2)⁻¹ * ((C1 + C2) * (L / R) ^ (d - 1) * ((L / R) * (Real.pi / 2)))) :=
        mul_le_mul_of_nonneg_left hf_le hN_pos.le
    _ = (N : ℝ) * ((capA d 2)⁻¹ * (C1 + C2) * (Real.pi / 2) * ((L / R) ^ (d - 1) * (L / R))) := by ring
    _ = (N : ℝ) * (C_gi * (L ^ d / (N : ℝ))) := by rw [hpow_d]
    _ = C_gi * L ^ d := by field_simp [hN_pos.ne']

/-! ### Chart Kernel Pointwise Decay, Measurability, and Flat Lattice Bounds -/

/-- Measurability of `shortKDeriv s L` for `s > 0`, `L > 0`. -/
lemma shortKDeriv_measurable {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    Measurable (shortKDeriv s L) := by
  have hcont_pos : ContinuousOn (shortKDeriv s L) (Ioi 0) :=
    fun r hr => (hasDerivAt_shortKDeriv hs hL hr).continuousAt.continuousWithinAt
  have hodd : ∀ r : ℝ, shortKDeriv s L (-r) = -shortKDeriv s L r := fun r => by
    unfold shortKDeriv; simp only [neg_sq]; ring
  have hcont_neg : ContinuousOn (shortKDeriv s L) (Iio 0) := by
    have h1 : ContinuousOn (fun r : ℝ => -shortKDeriv s L (-r)) (Iio 0) :=
      (hcont_pos.comp continuousOn_neg (fun r hr => show (0 : ℝ) < -r from neg_pos.mpr hr)).neg
    exact h1.congr fun r _ => by dsimp only; rw [hodd, neg_neg]
  have hzero : shortKDeriv s L 0 = 0 := by unfold shortKDeriv; simp
  have hdecomp : shortKDeriv s L = (Ioi (0 : ℝ)).indicator (shortKDeriv s L) + (Iio (0 : ℝ)).indicator (shortKDeriv s L) := by
    ext r; simp only [Pi.add_apply]
    rcases lt_trichotomy r 0 with hlt | rfl | hgt
    · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using not_lt.mpr hlt.le), Set.indicator_of_mem hlt, zero_add]
    · rw [Set.indicator_of_notMem (by simp), Set.indicator_of_notMem (by simp), add_zero, hzero]
    · rw [Set.indicator_of_mem hgt, Set.indicator_of_notMem (by simpa [Set.mem_Iio] using not_lt.mpr hgt.le), add_zero]
  have hind_meas : ∀ {U_o : Set ℝ}, IsOpen U_o → ContinuousOn (shortKDeriv s L) U_o →
      Measurable (U_o.indicator (shortKDeriv s L)) := fun {U_o} hU hC => by
    refine measurable_of_isOpen fun A hA => ?_
    by_cases h0 : (0 : ℝ) ∈ A
    · have hpre : U_o.indicator (shortKDeriv s L) ⁻¹' A = (U_o ∩ shortKDeriv s L ⁻¹' A) ∪ U_oᶜ := by
        ext r; by_cases hr : r ∈ U_o <;> simp [hr, h0]
      rw [hpre]; exact (hC.isOpen_inter_preimage hU hA).measurableSet.union hU.measurableSet.compl
    · have hpre : U_o.indicator (shortKDeriv s L) ⁻¹' A = U_o ∩ shortKDeriv s L ⁻¹' A := by
        ext r; by_cases hr : r ∈ U_o <;> simp [hr, h0]
      rw [hpre]; exact (hC.isOpen_inter_preimage hU hA).measurableSet
  rw [hdecomp]
  exact (hind_meas isOpen_Ioi hcont_pos).add (hind_meas isOpen_Iio hcont_neg)

/-- Pointwise decay bound for `K_chart_short` on `Metric.closedBall 0 (R / 2)`. -/
lemma K_chart_short_abs_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_K > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R T L B : ℝ}, 1 ≤ R → 0 < T → T ≤ R / 16 → 0 < L → 0 ≤ B →
      ∀ {w : Ed d → Ed d}, ContDiff ℝ (⊤ : ℕ∞) w →
        (∀ u : Ed d, ‖w u‖ ≤ B * T) →
        (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B) →
        ∀ {u v : Ed d}, ‖u‖ ≤ R / 2 → ‖v‖ ≤ R / 2 → u ≠ v →
          |K_chart_short d hd U R L w u v| ≤
            C_K * B * ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [hd2]
  obtain ⟨C_sd1, hCsd1_pos, hCsd1⟩ := shortK_deriv_gauss_bound ((d : ℝ) - 1) hs_pos
  obtain ⟨C1, hC1_pos, hC1⟩ := eaUnit_iteratedFDeriv_bound d hd 1
  obtain ⟨C2, hC2_pos, hC2⟩ := eaUnit_iteratedFDeriv_bound d hd 2
  let C_K : ℝ := 2 * C_sd1 * (2 : ℝ) ^ (d - 1) * (C1 + C2)
  refine ⟨C_K, by positivity, fun U {R T L B} hR1 hT_pos hTR hL_pos hB {w} hw hw0 hw1 {u v} hu hv huv => ?_⟩
  have hR_pos : 0 < R := by linarith only [hR1]
  have hu_cb : R⁻¹ • u ∈ Metric.closedBall (0 : Ed d) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
    calc R⁻¹ * ‖u‖ ≤ R⁻¹ * (R / 2) := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hR_pos.le)
      _ = 1 / 2 := by field_simp [hR_pos.ne']
  have hv_cb : R⁻¹ • v ∈ Metric.closedBall (0 : Ed d) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
    calc R⁻¹ * ‖v‖ ≤ R⁻¹ * (R / 2) := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hR_pos.le)
      _ = 1 / 2 := by field_simp [hR_pos.ne']
  have h1_u : ‖fderiv ℝ (eaUnit d hd U) (R⁻¹ • u)‖ ≤ C1 := by
    have h := hC1 U (R⁻¹ • u) hu_cb; rwa [norm_iteratedFDeriv_one] at h
  have h2_bd : ∀ q ∈ Metric.closedBall (0 : Ed d) (1 / 2), ‖fderiv ℝ (fderiv ℝ (eaUnit d hd U)) q‖ ≤ C2 := fun q hq => by
    have h := hC2 U q hq
    have heq : ‖iteratedFDeriv ℝ 2 (eaUnit d hd U) q‖ = ‖fderiv ℝ (fderiv ℝ (eaUnit d hd U)) q‖ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    rwa [heq] at h
  have hf1_lip : ‖fderiv ℝ (eaUnit d hd U) (R⁻¹ • u) - fderiv ℝ (eaUnit d hd U) (R⁻¹ • v)‖ ≤ C2 * R⁻¹ * ‖u - v‖ := by
    have hcd2 : ContDiffOn ℝ 2 (eaUnit d hd U) (Metric.ball 0 (3 / 4)) :=
      (eaUnit_contDiffOn d hd U).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hcb_ball : Metric.closedBall (0 : Ed d) (1 / 2) ⊆ Metric.ball (0 : Ed d) (3 / 4) :=
      Metric.closedBall_subset_ball (by norm_num)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun q hq => ((hcd2.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).differentiableOn one_ne_zero q
        (hcb_ball hq)).differentiableAt (Metric.isOpen_ball.mem_nhds (hcb_ball hq)))
      h2_bd (convex_closedBall (0 : Ed d) (1 / 2)) hv_cb hu_cb
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)] at hmvt
    linarith only [hmvt]
  have hw_lip : ‖w u - w v‖ ≤ B * ‖u - v‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun q _ => (hw.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).differentiable one_ne_zero q)
      (fun q _ => hw1 q) convex_univ (mem_univ v) (mem_univ u)
  have hpush_lip : ‖fderiv ℝ (eaMicro d hd U R) u (w u) - fderiv ℝ (eaMicro d hd U R) v (w v)‖ ≤
      (C1 + C2) * B * ‖u - v‖ := by
    rw [fderiv_eaMicro_eq_eaUnit d hd U hR_pos (by linarith only [hu, hR_pos]),
      fderiv_eaMicro_eq_eaUnit d hd U hR_pos (by linarith only [hv, hR_pos])]
    have hsplit : fderiv ℝ (eaUnit d hd U) (R⁻¹ • u) (w u) - fderiv ℝ (eaUnit d hd U) (R⁻¹ • v) (w v) =
        fderiv ℝ (eaUnit d hd U) (R⁻¹ • u) (w u - w v) +
        (fderiv ℝ (eaUnit d hd U) (R⁻¹ • u) - fderiv ℝ (eaUnit d hd U) (R⁻¹ • v)) (w v) := by
      simp only [map_sub, sub_apply]; abel
    rw [hsplit]
    have ht1 : ‖fderiv ℝ (eaUnit d hd U) (R⁻¹ • u) (w u - w v)‖ ≤ C1 * B * ‖u - v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul h1_u hw_lip (norm_nonneg _) hC1_pos.le).trans_eq (by ring))
    have ht2 : ‖(fderiv ℝ (eaUnit d hd U) (R⁻¹ • u) - fderiv ℝ (eaUnit d hd U) (R⁻¹ • v)) (w v)‖ ≤ C2 * B * ‖u - v‖ := by
      have hTR1 : T / R ≤ 1 := (div_le_one hR_pos).mpr (by linarith only [hTR, hR_pos])
      calc _ ≤ ‖fderiv ℝ (eaUnit d hd U) (R⁻¹ • u) - fderiv ℝ (eaUnit d hd U) (R⁻¹ • v)‖ * ‖w v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C2 * R⁻¹ * ‖u - v‖) * (B * T) := mul_le_mul hf1_lip (hw0 v) (norm_nonneg _) (by positivity)
        _ = (C2 * B * ‖u - v‖) * (T / R) := by ring
        _ ≤ (C2 * B * ‖u - v‖) * 1 := mul_le_mul_of_nonneg_left hTR1 (by positivity)
        _ = C2 * B * ‖u - v‖ := mul_one _
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have hbi := eaMicro_bilipschitz d hd U hR_pos hu hv
  have huv_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  set r : ℝ := ‖eaMicro d hd U R u - eaMicro d hd U R v‖
  have hr_ge : (1 / 2) * ‖u - v‖ ≤ r := hbi.1
  have hr_pos : 0 < r := by linarith only [hr_ge, huv_pos]
  have hsd_eq : shortKDeriv ((d : ℝ) - 1) L r = deriv (shortK ((d : ℝ) - 1) L) r :=
    ((hasDerivAt_shortK hs_pos hL_pos hr_pos).deriv).symm
  have hsd_r : |shortKDeriv ((d : ℝ) - 1) L r| ≤ C_sd1 * r ^ (-((d : ℝ) - 1)) * Real.exp (-(r ^ 2) / (2 * L ^ 2)) * r⁻¹ := by
    have h1 := hCsd1 L hL_pos r hr_pos
    rw [← hsd_eq, abs_mul, abs_of_pos hr_pos] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hr_pos.le)
    have hcancel : r * |shortKDeriv ((d : ℝ) - 1) L r| * r⁻¹ = |shortKDeriv ((d : ℝ) - 1) L r| := by field_simp [hr_pos.ne']
    rwa [hcancel] at h2
  have hr_pow : r ^ (-((d : ℝ) - 1)) ≤ (2 : ℝ) ^ (d - 1) * ‖u - v‖ ^ (-((d : ℝ) - 1)) := by
    have h1 : r ^ (-((d : ℝ) - 1)) ≤ ((1 / 2) * ‖u - v‖) ^ (-((d : ℝ) - 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hr_ge (by linarith only [hs_pos])
    have h2 : ((1 / 2 : ℝ) * ‖u - v‖) ^ (-((d : ℝ) - 1)) = (2 : ℝ) ^ (d - 1) * ‖u - v‖ ^ (-((d : ℝ) - 1)) := by
      rw [Real.mul_rpow (by norm_num) huv_pos.le]
      have hhalf : (1 / 2 : ℝ) ^ (-((d : ℝ) - 1)) = (2 : ℝ) ^ (d - 1) := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg,
          show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
      rw [hhalf]
    exact h1.trans_eq h2
  have hr_exp : Real.exp (-(r ^ 2) / (2 * L ^ 2)) ≤ Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : ((1 / 2 : ℝ) * ‖u - v‖) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hr_ge 2
    have hEq : -(‖u - v‖ ^ 2) / (8 * L ^ 2) = -(((1 / 2 : ℝ) * ‖u - v‖) ^ 2) / (2 * L ^ 2) := by ring
    rw [hEq]; exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
  have hsd_tot : |shortKDeriv ((d : ℝ) - 1) L r / r| * (r * ((C1 + C2) * B * ‖u - v‖)) ≤
      C_K * B * ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by
    rw [abs_div, abs_of_pos hr_pos]
    have hcancel : |shortKDeriv ((d : ℝ) - 1) L r| / r * (r * ((C1 + C2) * B * ‖u - v‖)) =
        |shortKDeriv ((d : ℝ) - 1) L r| * ((C1 + C2) * B * ‖u - v‖) := by field_simp [hr_pos.ne']
    rw [hcancel]
    have h1 : |shortKDeriv ((d : ℝ) - 1) L r| * ((C1 + C2) * B * ‖u - v‖) ≤
        (C_sd1 * r ^ (-((d : ℝ) - 1)) * Real.exp (-(r ^ 2) / (2 * L ^ 2)) * r⁻¹) * ((C1 + C2) * B * ‖u - v‖) :=
      mul_le_mul_of_nonneg_right hsd_r (by positivity)
    have h2 : r⁻¹ * ‖u - v‖ ≤ 2 := by
      have hm := mul_le_mul_of_nonneg_left hr_ge (inv_nonneg.mpr hr_pos.le)
      rw [inv_mul_cancel₀ hr_pos.ne'] at hm
      have hEq : r⁻¹ * ((1 / 2) * ‖u - v‖) = (1 / 2) * (r⁻¹ * ‖u - v‖) := by ring
      linarith only [hm, hEq]
    calc _ ≤ (C_sd1 * r ^ (-((d : ℝ) - 1)) * Real.exp (-(r ^ 2) / (2 * L ^ 2)) * r⁻¹) * ((C1 + C2) * B * ‖u - v‖) := h1
      _ = (C_sd1 * (C1 + C2) * B) * (r ^ (-((d : ℝ) - 1)) * Real.exp (-(r ^ 2) / (2 * L ^ 2))) * (r⁻¹ * ‖u - v‖) := by ring
      _ ≤ (C_sd1 * (C1 + C2) * B) * (((2 : ℝ) ^ (d - 1) * ‖u - v‖ ^ (-((d : ℝ) - 1))) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2))) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hr_pow hr_exp (Real.exp_pos _).le (by positivity)) (by positivity))
            h2 (by positivity) (by positivity)
      _ = C_K * B * ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by dsimp only [C_K]; ring
  unfold K_chart_short
  simp only [huv, ite_false, abs_mul]
  have hin : |inner ℝ (eaMicro d hd U R u - eaMicro d hd U R v)
      (fderiv ℝ (eaMicro d hd U R) u (w u) - fderiv ℝ (eaMicro d hd U R) v (w v))| ≤
      r * ((C1 + C2) * B * ‖u - v‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hpush_lip hr_pos.le)
  exact (mul_le_mul_of_nonneg_left hin (abs_nonneg _)).trans hsd_tot

/-- Measurability and integrability of `K_chart_short` on any measurable subset of `closedBall 0 (R / 2)`
of finite measure. -/
lemma K_chart_short_integrable {d : ℕ} (hd : 2 ≤ d)
    (U : E d ≃ₗᵢ[ℝ] E d) {R T L B : ℝ} (hR1 : 1 ≤ R) (hT_pos : 0 < T) (hTR : T ≤ R / 16)
    (hL_pos : 0 < L) (hB : 0 ≤ B)
    {w : Ed d → Ed d} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw0 : ∀ u : Ed d, ‖w u‖ ≤ B * T) (hw1 : ∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B)
    {S : Set (Ed d)} (hSm : MeasurableSet S) (hS_sub : S ⊆ Metric.closedBall 0 (R / 2))
    (hS_fin : volume S ≠ ⊤) :
    (∀ x ∈ S, IntegrableOn (K_chart_short d hd U R L w x) S volume) ∧
    (∀ y ∈ S, IntegrableOn (fun x => K_chart_short d hd U R L w x y) S volume) ∧
    IntegrableOn (fun x => ∫ y in S, K_chart_short d hd U R L w x y ∂volume) S volume := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [hd2]
  have hR_pos : 0 < R := by linarith only [hR1]
  obtain ⟨C_K, hCK_pos, hCK⟩ := K_chart_short_abs_bound d hd
  obtain ⟨C_int, hCint_pos, hCint⟩ := integrable_and_integral_rpow_neg_gauss d hd (c_g := 8) (by norm_num)
  obtain ⟨hh_int, hh_le⟩ := hCint hL_pos
  have hsd_meas : Measurable (shortKDeriv ((d : ℝ) - 1) L) := shortKDeriv_measurable hs_pos hL_pos
  have hS_ball : S ⊆ Metric.ball 0 (3 / 4 * R) := fun z hz => by
    have hz2 : ‖z‖ ≤ R / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hS_sub hz
    rw [Metric.mem_ball, dist_zero_right]; linarith only [hz2, hR_pos]
  have hcont_eaM : ContinuousOn (eaMicro d hd U R) S :=
    (eaMicro_contDiffOn d hd U hR_pos).continuousOn.mono hS_ball
  have hcont_push : ContinuousOn (fun z => fderiv ℝ (eaMicro d hd U R) z (w z)) S := by
    have hcd1 : ContinuousOn (fderiv ℝ (eaUnit d hd U)) (Metric.ball 0 (3 / 4)) :=
      ((eaUnit_contDiffOn d hd U).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).continuousOn_fderiv_of_isOpen
        Metric.isOpen_ball (by norm_num)
    have hmaps : MapsTo (fun z : Ed d => R⁻¹ • z) S (Metric.ball 0 (3 / 4)) := fun z hz => by
      have hlt : ‖z‖ < 3 / 4 * R := by simpa [Metric.mem_ball, dist_zero_right] using hS_ball hz
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
      calc R⁻¹ * ‖z‖ < R⁻¹ * (3 / 4 * R) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hR_pos)
        _ = 3 / 4 := by field_simp [hR_pos.ne']
    exact ((hcd1.comp (continuous_const_smul R⁻¹).continuousOn hmaps).clm_apply hw.continuous.continuousOn).congr
      fun z hz => by rw [fderiv_eaMicro_eq_eaUnit d hd U hR_pos (by simpa [Metric.mem_ball, dist_zero_right] using hS_ball hz)]; rfl
  have hbd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      |K_chart_short d hd U R L w x y| ≤ C_K * B * ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) :=
    fun x hx y hy hxy => hCK U hR1 hT_pos hTR hL_pos hB hw hw0 hw1
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hS_sub hx)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hS_sub hy) hxy
  have hmy : ∀ x ∈ S, AEStronglyMeasurable (K_chart_short d hd U R L w x) (volume.restrict S) := fun x _ => by
    have hn : AEMeasurable (fun y => ‖eaMicro d hd U R x - eaMicro d hd U R y‖) (volume.restrict S) :=
      (continuousOn_const.sub hcont_eaM).norm.aemeasurable hSm
    have hq := (hsd_meas.comp_aemeasurable hn).div hn
    have hin : AEMeasurable (fun y => inner ℝ (eaMicro d hd U R x - eaMicro d hd U R y)
        (fderiv ℝ (eaMicro d hd U R) x (w x) - fderiv ℝ (eaMicro d hd U R) y (w y))) (volume.restrict S) :=
      (ContinuousOn.inner (𝕜 := ℝ) (continuousOn_const.sub hcont_eaM) (continuousOn_const.sub hcont_push)).aemeasurable hSm
    refine (hq.mul hin).aestronglyMeasurable.congr ?_
    have hae : ∀ᵐ y ∂(volume.restrict S), y ≠ x := by
      rw [ae_iff]; push Not; exact volume_restrict_singleton_zero (by omega) S x
    filter_upwards [hae] with y hyx
    unfold K_chart_short; simp only [hyx.symm, ite_false]; rfl
  have hiy : ∀ x ∈ S, IntegrableOn (K_chart_short d hd U R L w x) S volume := fun x hx => by
    have hdom : Integrable (fun y : Ed d => (C_K * B) * (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)))) volume :=
      ((hh_int.comp_sub_right x).congr (Eventually.of_forall fun y => by rw [norm_sub_rev])).const_mul (C_K * B)
    refine hdom.integrableOn.mono' (hmy x hx) ?_
    have hae : ∀ᵐ y ∂(volume.restrict S), y ≠ x := by
      rw [ae_iff]; push Not; exact volume_restrict_singleton_zero (by omega) S x
    filter_upwards [ae_restrict_mem hSm, hae] with y hy hyx
    rw [Real.norm_eq_abs, ← mul_assoc]; exact hbd x hx y hy hyx.symm
  have hix : ∀ y ∈ S, IntegrableOn (fun x => K_chart_short d hd U R L w x y) S volume := fun y hy =>
    (hiy y hy).congr_fun (fun x _ => K_chart_short_symm d hd U R L w y x) hSm
  have hdiag_null : ∀ᵐ p : Ed d × Ed d ∂((volume.restrict S).prod (volume.restrict S)), p.1 ≠ p.2 := by
    have hmeas_ne : MeasurableSet {p : Ed d × Ed d | p.1 ≠ p.2} :=
      (isClosed_diagonal (X := Ed d)).isOpen_compl.measurableSet
    rw [Measure.ae_prod_iff_ae_ae hmeas_ne]
    refine Eventually.of_forall fun x => ?_
    rw [ae_iff]; push Not
    have heq : {y : Ed d | x = y} = ({x} : Set (Ed d)) := by ext y; simp [eq_comm]
    rw [heq]; exact volume_restrict_singleton_zero (by omega) S x
  have hm_prod : AEStronglyMeasurable (Function.uncurry (K_chart_short d hd U R L w))
      ((volume.restrict S).prod (volume.restrict S)) := by
    have hSS : MeasurableSet (S ×ˢ S) := hSm.prod hSm
    have hprod_eq : (volume.restrict S).prod (volume.restrict S) = (volume.prod volume).restrict (S ×ˢ S) :=
      Measure.prod_restrict S S
    have hraw : AEStronglyMeasurable (fun p : Ed d × Ed d =>
        (shortKDeriv ((d : ℝ) - 1) L ‖eaMicro d hd U R p.1 - eaMicro d hd U R p.2‖ /
          ‖eaMicro d hd U R p.1 - eaMicro d hd U R p.2‖) *
        inner ℝ (eaMicro d hd U R p.1 - eaMicro d hd U R p.2)
          (fderiv ℝ (eaMicro d hd U R) p.1 (w p.1) - fderiv ℝ (eaMicro d hd U R) p.2 (w p.2)))
        ((volume.restrict S).prod (volume.restrict S)) := by
      rw [hprod_eq]
      have h1 : ContinuousOn (fun p : Ed d × Ed d => eaMicro d hd U R p.1) (S ×ˢ S) :=
        hcont_eaM.comp continuousOn_fst (fun p hp => hp.1)
      have h2 : ContinuousOn (fun p : Ed d × Ed d => eaMicro d hd U R p.2) (S ×ˢ S) :=
        hcont_eaM.comp continuousOn_snd (fun p hp => hp.2)
      have h3 : ContinuousOn (fun p : Ed d × Ed d => fderiv ℝ (eaMicro d hd U R) p.1 (w p.1)) (S ×ˢ S) :=
        hcont_push.comp continuousOn_fst (fun p hp => hp.1)
      have h4 : ContinuousOn (fun p : Ed d × Ed d => fderiv ℝ (eaMicro d hd U R) p.2 (w p.2)) (S ×ˢ S) :=
        hcont_push.comp continuousOn_snd (fun p hp => hp.2)
      have hn : AEMeasurable (fun p : Ed d × Ed d => ‖eaMicro d hd U R p.1 - eaMicro d hd U R p.2‖)
          ((volume.prod volume).restrict (S ×ˢ S)) := (h1.sub h2).norm.aemeasurable hSS
      have hq := (hsd_meas.comp_aemeasurable hn).div hn
      have hin : AEMeasurable (fun p : Ed d × Ed d =>
          inner ℝ (eaMicro d hd U R p.1 - eaMicro d hd U R p.2)
            (fderiv ℝ (eaMicro d hd U R) p.1 (w p.1) - fderiv ℝ (eaMicro d hd U R) p.2 (w p.2)))
          ((volume.prod volume).restrict (S ×ˢ S)) :=
        (ContinuousOn.inner (𝕜 := ℝ) (h1.sub h2) (h3.sub h4)).aemeasurable hSS
      exact (hq.mul hin).aestronglyMeasurable
    refine hraw.congr ?_
    filter_upwards [hdiag_null] with p hp
    dsimp only [Function.uncurry, K_chart_short]; simp only [hp, ite_false]
  have hdom_prod : Integrable (fun p : Ed d × Ed d =>
      (C_K * B) * (‖p.1 - p.2‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖p.1 - p.2‖ ^ 2) / (8 * L ^ 2))))
      ((volume.restrict S).prod (volume.restrict S)) := by
    have hmeas_p : AEStronglyMeasurable (fun p : Ed d × Ed d =>
        (C_K * B) * (‖p.1 - p.2‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖p.1 - p.2‖ ^ 2) / (8 * L ^ 2))))
        ((volume.restrict S).prod (volume.restrict S)) := by
      have hn : Measurable (fun p : Ed d × Ed d => ‖p.1 - p.2‖) := (continuous_fst.sub continuous_snd).norm.measurable
      exact (((hn.pow_const _).mul ((((hn.pow_const 2).neg).div_const _).exp)).const_mul (C_K * B)).aestronglyMeasurable
    refine (integrable_prod_iff hmeas_p).mpr ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · exact (((hh_int.comp_sub_right x).congr (Eventually.of_forall fun y => by rw [norm_sub_rev])).const_mul (C_K * B)).integrableOn
    · refine (integrableOn_const (C := (C_K * B) * (C_int * L)) hS_fin).mono'
        hmeas_p.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem hSm] with x _
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hnorm_eq : ∀ y : Ed d, ‖(C_K * B) * (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)))‖ =
          (C_K * B) * (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))) := fun y =>
        Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le))
      simp_rw [hnorm_eq]
      have hle1 : ∫ y in S, (C_K * B) * (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))) ∂volume ≤
          ∫ y : Ed d, (C_K * B) * (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))) ∂volume :=
        setIntegral_le_integral (((hh_int.comp_sub_right x).congr (Eventually.of_forall fun y => by rw [norm_sub_rev])).const_mul (C_K * B))
          (Eventually.of_forall fun _ => by positivity)
      refine hle1.trans ?_
      rw [integral_const_mul]
      have hshift : ∫ y : Ed d, ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) ∂volume =
          ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (8 * L ^ 2)) ∂volume := by
        have h1 := integral_sub_right_eq_self (μ := (volume : Measure (Ed d)))
          (fun v : Ed d => ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (8 * L ^ 2))) x
        simpa only [norm_sub_rev] using h1
      rw [hshift]; exact mul_le_mul_of_nonneg_left hh_le (by positivity)
  have hout : IntegrableOn (fun x => ∫ y in S, K_chart_short d hd U R L w x y ∂volume) S volume := by
    have hg_prod : Integrable (Function.uncurry (K_chart_short d hd U R L w))
        ((volume.restrict S).prod (volume.restrict S)) := by
      refine hdom_prod.mono' hm_prod ?_
      have hmem_prod : ∀ᵐ p : Ed d × Ed d ∂((volume.restrict S).prod (volume.restrict S)), p.1 ∈ S ∧ p.2 ∈ S := by
        rw [Measure.prod_restrict S S]; exact ae_restrict_mem (hSm.prod hSm)
      filter_upwards [hmem_prod, hdiag_null] with p hp hne
      rw [Real.norm_eq_abs, ← mul_assoc]; exact hbd p.1 hp.1 p.2 hp.2 hne
    exact hg_prod.integral_prod_left
  exact ⟨hiy, hix, hout⟩

/-- Discrete separated-point sum of `‖pts p - pts q‖^(-(d-1)) * exp(-‖pts p - pts q‖^2 / (c_g L^2)) ≤ C_disc * L`. -/
lemma sep_disc_sum_rpow_gauss_le (d : ℕ) (hd : 2 ≤ d)
    {c_sep c_g : ℝ} (hc_sep : 0 < c_sep) (hc_g : 0 < c_g) :
    ∃ C_disc > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (p : Fin M) {L : ℝ}, 1 ≤ L →
        ∑ q ∈ Finset.univ.erase p,
          ‖pts p - pts q‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖pts p - pts q‖ ^ 2) / (c_g * L ^ 2)) ≤
          C_disc * L := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [hd2]
  obtain ⟨C_ep3, hCep3_pos, hCep3⟩ := rpow_mul_exp_neg_sq_le hc_g 3
  let C_in : ℝ := (5 : ℝ) ^ d * c_sep ^ (-((d : ℝ) - 1)) * (4 * (c_sep⁻¹ + 1))
  let C_out : ℝ := 2 * ((4 + c_sep) / c_sep) ^ d * C_ep3
  let C_disc : ℝ := C_in + C_out
  refine ⟨C_disc, by positivity, fun M pts hsep p {L} hL1 => ?_⟩
  have hL_pos : 0 < L := by linarith only [hL1]
  let S_in : Finset (Fin M) := (Finset.univ.erase p).filter fun q => ‖pts p - pts q‖ < L
  let S_out : Finset (Fin M) := (Finset.univ.erase p).filter fun q => L ≤ ‖pts p - pts q‖
  have hpart : Finset.univ.erase p = S_in ∪ S_out := by
    ext q; simp only [S_in, S_out, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq; rcases lt_or_ge ‖pts p - pts q‖ L with h | h; exact Or.inl ⟨hq, h⟩; exact Or.inr ⟨hq, h⟩
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hdisj_io : Disjoint S_in S_out := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
    linarith only [a, b]
  rw [hpart, Finset.sum_union hdisj_io]
  -- Bound inner sum `S_in` by dyadic shells `2^m * c_sep ≤ r < 2^(m+1) * c_sep`
  have hin_bd : ∑ q ∈ S_in, ‖pts p - pts q‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖pts p - pts q‖ ^ 2) / (c_g * L ^ 2)) ≤ C_in * L := by
    let M_in : ℕ := Nat.clog 2 (Nat.ceil (L / c_sep)) + 1
    let B_in : ℕ → Finset (Fin M) := fun m =>
      S_in.filter fun q => (2 : ℝ) ^ m * c_sep ≤ ‖pts p - pts q‖ ∧ ‖pts p - pts q‖ < (2 : ℝ) ^ (m + 1) * c_sep
    have hdisj_in : Set.PairwiseDisjoint (Finset.range M_in : Set ℕ) B_in := by
      intro m1 _ m2 _ hne
      show Disjoint (B_in m1) (B_in m2)
      rw [Finset.disjoint_left]; intro q h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : (2 : ℝ) ^ (m1 + 1) ≤ (2 : ℝ) ^ m2 := pow_le_pow_right₀ (by norm_num) hlt
        have hm := mul_le_mul_of_nonneg_right hp hc_sep.le; linarith only [a.2, b.1, hm]
      · have hp : (2 : ℝ) ^ (m2 + 1) ≤ (2 : ℝ) ^ m1 := pow_le_pow_right₀ (by norm_num) hgt
        have hm := mul_le_mul_of_nonneg_right hp hc_sep.le; linarith only [b.2, a.1, hm]
    have hcov_in : S_in = (Finset.range M_in).biUnion B_in := by
      ext q; simp only [Finset.mem_biUnion, Finset.mem_range, B_in, Finset.mem_filter]
      constructor
      · intro hq
        have hqp : p ≠ q := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1.symm
        have hge : c_sep ≤ ‖pts p - pts q‖ := hsep p q hqp
        have hltL : ‖pts p - pts q‖ < L := (Finset.mem_filter.mp hq).2
        let ratio : ℝ := ‖pts p - pts q‖ / c_sep
        have hrat1 : 1 ≤ ratio := (one_le_div hc_sep).mpr hge
        have hrat_lt : ratio < L / c_sep := div_lt_div_of_pos_right hltL hc_sep
        let n0 : ℕ := Nat.floor ratio
        have hn0_pos : 1 ≤ n0 := Nat.one_le_iff_ne_zero.mpr (by
          intro h0; have hlt1 : ratio < 1 := by
            have := Nat.lt_floor_add_one ratio; dsimp only [n0] at h0; rw [h0] at this; norm_num at this; exact this
          linarith only [hrat1, hlt1])
        let m : ℕ := Nat.log 2 n0
        have hm_le : (2 : ℝ) ^ m ≤ ratio :=
          (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n0 ≠ 0) : (2 : ℝ) ^ m ≤ (n0 : ℝ)).trans (Nat.floor_le (by linarith only [hrat1]))
        have hm_gt : ratio < (2 : ℝ) ^ (m + 1) := by
          have h1 : n0 + 1 ≤ 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n0
          exact (Nat.lt_floor_add_one ratio).trans_le (by exact_mod_cast h1)
        have hm_lt : m < M_in := by
          have h2m : 2 ^ m ≤ Nat.ceil (L / c_sep) := by
            have h1 : (2 : ℝ) ^ m ≤ (Nat.ceil (L / c_sep) : ℝ) := hm_le.trans (hrat_lt.le.trans (Nat.le_ceil _))
            exact_mod_cast h1
          have hclog : m ≤ Nat.clog 2 (Nat.ceil (L / c_sep)) := by
            by_contra hgt; push Not at hgt
            have h1 : Nat.ceil (L / c_sep) ≤ 2 ^ Nat.clog 2 (Nat.ceil (L / c_sep)) := Nat.le_pow_clog (by norm_num) _
            have h2 : 2 ^ (Nat.clog 2 (Nat.ceil (L / c_sep)) + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hgt
            have h3 : 2 ^ Nat.clog 2 (Nat.ceil (L / c_sep)) < 2 ^ (Nat.clog 2 (Nat.ceil (L / c_sep)) + 1) := by
              rw [pow_succ]; have : 0 < 2 ^ Nat.clog 2 (Nat.ceil (L / c_sep)) := pow_pos (by norm_num) _; omega
            omega
          dsimp only [M_in]; omega
        refine ⟨m, hm_lt, hq, ?_, ?_⟩
        · exact (le_div_iff₀ hc_sep).mp hm_le
        · exact (div_lt_iff₀ hc_sep).mp hm_gt
      · rintro ⟨_, _, hq, _, _⟩; exact hq
    rw [hcov_in, Finset.sum_biUnion hdisj_in]
    have hm_bd : ∀ m ∈ Finset.range M_in,
        ∑ q ∈ B_in m, ‖pts p - pts q‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖pts p - pts q‖ ^ 2) / (c_g * L ^ 2)) ≤
          ((5 : ℝ) ^ d * c_sep ^ (-((d : ℝ) - 1))) * (2 : ℝ) ^ m := fun m _ => by
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
      have hsub : B_in m ⊆ Finset.univ.filter fun q : Fin M => ‖pts q - pts p‖ ≤ (2 : ℝ) ^ (m + 1) * c_sep := fun q hq => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩
        rw [norm_sub_rev]; exact (Finset.mem_filter.mp hq).2.2.le
      have hcard : ((B_in m).card : ℝ) ≤ (5 : ℝ) ^ d * ((2 : ℝ) ^ m) ^ d := by
        have hc1 : ((B_in m).card : ℝ) ≤ ((Finset.univ.filter fun q : Fin M => ‖pts q - pts p‖ ≤ (2 : ℝ) ^ (m + 1) * c_sep).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hc2 := separated_ball_card_le hc_sep hsep (pts p) (r := (2 : ℝ) ^ (m + 1) * c_sep)
          (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (m + 1)) hc_sep)
        have hfrac : (2 * ((2 : ℝ) ^ (m + 1) * c_sep) + c_sep) / c_sep ≤ 5 * (2 : ℝ) ^ m := by
          rw [div_le_iff₀ hc_sep]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          have h2 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ, mul_comm]
          rw [h2]
          have hm1 : c_sep ≤ (2 : ℝ) ^ m * c_sep := le_mul_of_one_le_left hc_sep.le h1
          linarith only [hm1]
        exact (hc1.trans hc2).trans ((pow_le_pow_left₀ (by positivity) hfrac d).trans_eq (mul_pow _ _ _))
      have hterm : ∀ q ∈ B_in m,
          ‖pts p - pts q‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖pts p - pts q‖ ^ 2) / (c_g * L ^ 2)) ≤
            ((2 : ℝ) ^ m * c_sep) ^ (-((d : ℝ) - 1)) := fun q hq => by
        have hge := (Finset.mem_filter.mp hq).2.1
        have hpow := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1)) (mul_pos h2m_pos hc_sep) hge (by linarith only [hs_pos])
        have hexp : Real.exp (-(‖pts p - pts q‖ ^ 2) / (c_g * L ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        exact (mul_le_mul hpow hexp (Real.exp_pos _).le (Real.rpow_nonneg (mul_pos h2m_pos hc_sep).le _)).trans_eq (mul_one _)
      have hpow_alg : ((2 : ℝ) ^ m) ^ d * ((2 : ℝ) ^ m * c_sep) ^ (-((d : ℝ) - 1)) = c_sep ^ (-((d : ℝ) - 1)) * (2 : ℝ) ^ m := by
        rw [Real.mul_rpow h2m_pos.le hc_sep.le,
          show ((2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) = (((2 : ℝ) ^ m) ^ (d - 1))⁻¹ by
            rw [Real.rpow_neg h2m_pos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one],
              Real.rpow_natCast],
          show ((2 : ℝ) ^ m) ^ d = ((2 : ℝ) ^ m) ^ (d - 1) * (2 : ℝ) ^ m by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]]
        field_simp [(pow_pos h2m_pos (d - 1)).ne']
      calc ∑ q ∈ B_in m, ‖pts p - pts q‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖pts p - pts q‖ ^ 2) / (c_g * L ^ 2))
          ≤ ∑ _q ∈ B_in m, ((2 : ℝ) ^ m * c_sep) ^ (-((d : ℝ) - 1)) := Finset.sum_le_sum hterm
        _ = ((B_in m).card : ℝ) * ((2 : ℝ) ^ m * c_sep) ^ (-((d : ℝ) - 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((5 : ℝ) ^ d * ((2 : ℝ) ^ m) ^ d) * ((2 : ℝ) ^ m * c_sep) ^ (-((d : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (mul_pos h2m_pos hc_sep).le _)
        _ = (5 : ℝ) ^ d * (((2 : ℝ) ^ m) ^ d * ((2 : ℝ) ^ m * c_sep) ^ (-((d : ℝ) - 1))) := by ring
        _ = ((5 : ℝ) ^ d * c_sep ^ (-((d : ℝ) - 1))) * (2 : ℝ) ^ m := by rw [hpow_alg]; ring
    have hgeom : ∑ m ∈ Finset.range M_in, (2 : ℝ) ^ m ≤ 4 * (c_sep⁻¹ + 1) * L := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      have hdiv : ((2 : ℝ) ^ M_in - 1) / (2 - 1) = (2 : ℝ) ^ M_in - 1 := by ring
      rw [hdiv]
      have h2_clog : (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (L / c_sep)) ≤ 2 * (L / c_sep + 1) := by
        let n := Nat.ceil (L / c_sep)
        have hn_lt : (n : ℝ) < L / c_sep + 1 := Nat.ceil_lt_add_one (div_nonneg hL_pos.le hc_sep.le)
        by_cases h0 : Nat.clog 2 n = 0
        · rw [h0, pow_zero]
          have hnn : 0 ≤ L / c_sep := div_nonneg hL_pos.le hc_sep.le
          linarith only [hnn]
        · have hgt1 : 1 < n := by
            by_contra hle; push Not at hle; apply h0
            have : n = 0 ∨ n = 1 := by omega
            rcases this with hn0 | hn1
            · simp [hn0]
            · simp [hn1]
          have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 hgt1
          have hpow : (2 : ℝ) ^ Nat.clog 2 n = 2 * (2 : ℝ) ^ (Nat.clog 2 n - 1) := by
            conv_lhs => rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega, pow_succ, mul_comm]
          have hlt_r : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by exact_mod_cast hlt
          rw [hpow]; linarith only [hlt_r, hn_lt]
      have hM_eq : (2 : ℝ) ^ M_in = 2 * (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (L / c_sep)) := by
        dsimp only [M_in]; rw [pow_succ, mul_comm]
      have h4 : 4 * (L / c_sep + 1) ≤ 4 * (c_sep⁻¹ + 1) * L := by
        rw [div_eq_mul_inv]; linarith only [hL1]
      linarith only [h2_clog, hM_eq, h4]
    calc _ ≤ ∑ m ∈ Finset.range M_in, ((5 : ℝ) ^ d * c_sep ^ (-((d : ℝ) - 1))) * (2 : ℝ) ^ m := Finset.sum_le_sum hm_bd
      _ = ((5 : ℝ) ^ d * c_sep ^ (-((d : ℝ) - 1))) * ∑ m ∈ Finset.range M_in, (2 : ℝ) ^ m := by rw [← Finset.mul_sum]
      _ ≤ ((5 : ℝ) ^ d * c_sep ^ (-((d : ℝ) - 1))) * (4 * (c_sep⁻¹ + 1) * L) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = C_in * L := by dsimp only [C_in]; ring
  -- Bound outer sum `S_out` by integer shells `k * L ≤ r < (k + 1) * L` (`k ≥ 1`)
  have hout_bd : ∑ q ∈ S_out, ‖pts p - pts q‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖pts p - pts q‖ ^ 2) / (c_g * L ^ 2)) ≤ C_out * L := by
    by_cases hEmpty : S_out = ∅
    · rw [hEmpty, Finset.sum_empty]; positivity
    have hNonempty : S_out.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    let R_max : ℝ := S_out.sup' hNonempty fun q => ‖pts p - pts q‖
    let K_max : ℕ := Nat.ceil (R_max / L) + 2
    let B_out : ℕ → Finset (Fin M) := fun k =>
      S_out.filter fun q => (k : ℝ) * L ≤ ‖pts p - pts q‖ ∧ ‖pts p - pts q‖ < ((k : ℝ) + 1) * L
    have hdisj_out : Set.PairwiseDisjoint (Finset.Ico 1 K_max : Set ℕ) B_out := by
      intro k1 _ k2 _ hne
      show Disjoint (B_out k1) (B_out k2)
      rw [Finset.disjoint_left]; intro q h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hk : (k1 : ℝ) + 1 ≤ (k2 : ℝ) := by exact_mod_cast hlt
        have hm := mul_le_mul_of_nonneg_right hk hL_pos.le; linarith only [a.2, b.1, hm]
      · have hk : (k2 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast hgt
        have hm := mul_le_mul_of_nonneg_right hk hL_pos.le; linarith only [b.2, a.1, hm]
    have hcov_out : S_out = (Finset.Ico 1 K_max).biUnion B_out := by
      ext q; simp only [Finset.mem_biUnion, Finset.mem_Ico, B_out, Finset.mem_filter]
      constructor
      · intro hq
        have hgeL : L ≤ ‖pts p - pts q‖ := (Finset.mem_filter.mp hq).2
        have hleR : ‖pts p - pts q‖ ≤ R_max := Finset.le_sup' (f := fun r => ‖pts p - pts r‖) hq
        let u : ℝ := ‖pts p - pts q‖ / L
        have hu1 : 1 ≤ u := (one_le_div hL_pos).mpr hgeL
        have huR : u ≤ R_max / L := div_le_div_of_nonneg_right hleR hL_pos.le
        let k : ℕ := Nat.floor u
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
          intro h0; have := Nat.lt_floor_add_one u; dsimp only [k] at h0; rw [h0] at this; norm_num at this; linarith only [hu1, this])
        have hk_lt : k < K_max := by
          have h1 : (k : ℝ) ≤ (Nat.ceil (R_max / L) : ℝ) :=
            (Nat.floor_le (by linarith only [hu1])).trans (huR.trans (Nat.le_ceil _))
          have hnat : k ≤ Nat.ceil (R_max / L) := by exact_mod_cast h1
          dsimp only [K_max]; omega
        refine ⟨k, ⟨hk1, hk_lt⟩, hq, ?_, ?_⟩
        · exact (le_div_iff₀ hL_pos).mp (Nat.floor_le (by linarith only [hu1]))
        · exact (div_lt_iff₀ hL_pos).mp (Nat.lt_floor_add_one u)
      · rintro ⟨_, _, hq, _, _⟩; exact hq
    rw [hcov_out, Finset.sum_biUnion hdisj_out]
    have hk_bd : ∀ k ∈ Finset.Ico 1 K_max,
        ∑ q ∈ B_out k, ‖pts p - pts q‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖pts p - pts q‖ ^ 2) / (c_g * L ^ 2)) ≤
          (((4 + c_sep) / c_sep) ^ d * C_ep3 * L) * ((k : ℝ) ^ 2)⁻¹ := fun k hk => by
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hsub : B_out k ⊆ Finset.univ.filter fun q : Fin M => ‖pts q - pts p‖ ≤ ((k : ℝ) + 1) * L := fun q hq => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩
        rw [norm_sub_rev]; exact (Finset.mem_filter.mp hq).2.2.le
      have hcard : ((B_out k).card : ℝ) ≤ ((4 + c_sep) / c_sep) ^ d * ((k : ℝ) * L) ^ d := by
        have hc1 : ((B_out k).card : ℝ) ≤ ((Finset.univ.filter fun q : Fin M => ‖pts q - pts p‖ ≤ ((k : ℝ) + 1) * L).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hc2 := separated_ball_card_le hc_sep hsep (pts p) (r := ((k : ℝ) + 1) * L) (mul_pos (by positivity) hL_pos)
        have hfrac : (2 * (((k : ℝ) + 1) * L) + c_sep) / c_sep ≤ ((4 + c_sep) / c_sep) * ((k : ℝ) * L) := by
          have hkL1 : 1 ≤ (k : ℝ) * L := one_le_mul_of_one_le_of_one_le hk1_r hL1
          have hnum : 2 * (((k : ℝ) + 1) * L) + c_sep ≤ (4 + c_sep) * ((k : ℝ) * L) := by
            have ha : 2 * L ≤ 2 * ((k : ℝ) * L) := by nlinarith only [hk1_r, hL_pos]
            have hb : c_sep ≤ c_sep * ((k : ℝ) * L) := le_mul_of_one_le_right hc_sep.le hkL1
            linarith only [ha, hb]
          rw [← mul_div_right_comm]; exact div_le_div_of_nonneg_right hnum hc_sep.le
        exact (hc1.trans hc2).trans ((pow_le_pow_left₀ (by positivity) hfrac d).trans_eq (mul_pow _ _ _))
      have hterm : ∀ q ∈ B_out k,
          ‖pts p - pts q‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖pts p - pts q‖ ^ 2) / (c_g * L ^ 2)) ≤
            ((k : ℝ) * L) ^ (-((d : ℝ) - 1)) * Real.exp (-((k : ℝ) ^ 2) / c_g) := fun q hq => by
        have hge := (Finset.mem_filter.mp hq).2.1
        have hpow := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1)) (mul_pos hk_pos hL_pos) hge (by linarith only [hs_pos])
        have hexp : Real.exp (-(‖pts p - pts q‖ ^ 2) / (c_g * L ^ 2)) ≤ Real.exp (-((k : ℝ) ^ 2) / c_g) := by
          refine Real.exp_le_exp.mpr ?_
          have hsq : ((k : ℝ) * L) ^ 2 ≤ ‖pts p - pts q‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hk_pos.le hL_pos.le) hge 2
          have hEq : -((k : ℝ) ^ 2) / c_g = -(((k : ℝ) * L) ^ 2) / (c_g * L ^ 2) := by
            rw [mul_pow]; field_simp [hL_pos.ne', hc_g.ne']
          rw [hEq]; exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
        exact mul_le_mul hpow hexp (Real.exp_pos _).le (Real.rpow_nonneg (mul_pos hk_pos hL_pos).le _)
      have hpow_alg : ((k : ℝ) * L) ^ d * ((k : ℝ) * L) ^ (-((d : ℝ) - 1)) = (k : ℝ) * L := by
        have hkL_pos : 0 < (k : ℝ) * L := mul_pos hk_pos hL_pos
        rw [Real.rpow_neg hkL_pos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one],
          Real.rpow_natCast, show ((k : ℝ) * L) ^ d = ((k : ℝ) * L) ^ (d - 1) * ((k : ℝ) * L) by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]]
        field_simp [(pow_pos hkL_pos (d - 1)).ne']
      have hk_exp : (k : ℝ) * Real.exp (-((k : ℝ) ^ 2) / c_g) ≤ C_ep3 * ((k : ℝ) ^ 2)⁻¹ := by
        have h1 := hCep3 (k : ℝ) hk_pos.le
        have h3 : (k : ℝ) ^ 3 = (k : ℝ) * (k : ℝ) ^ 2 := by ring
        rw [h3] at h1
        have hm := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (sq_nonneg (k : ℝ)))
        have hc : (k : ℝ) * (k : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ 2) / c_g) * ((k : ℝ) ^ 2)⁻¹ =
            (k : ℝ) * Real.exp (-((k : ℝ) ^ 2) / c_g) := by field_simp [hk_pos.ne']
        rwa [hc] at hm
      calc ∑ q ∈ B_out k, ‖pts p - pts q‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖pts p - pts q‖ ^ 2) / (c_g * L ^ 2))
          ≤ ∑ _q ∈ B_out k, (((k : ℝ) * L) ^ (-((d : ℝ) - 1)) * Real.exp (-((k : ℝ) ^ 2) / c_g)) := Finset.sum_le_sum hterm
        _ = ((B_out k).card : ℝ) * (((k : ℝ) * L) ^ (-((d : ℝ) - 1)) * Real.exp (-((k : ℝ) ^ 2) / c_g)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((4 + c_sep) / c_sep) ^ d * ((k : ℝ) * L) ^ d) * (((k : ℝ) * L) ^ (-((d : ℝ) - 1)) * Real.exp (-((k : ℝ) ^ 2) / c_g)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = ((4 + c_sep) / c_sep) ^ d * (((k : ℝ) * L) ^ d * ((k : ℝ) * L) ^ (-((d : ℝ) - 1))) * Real.exp (-((k : ℝ) ^ 2) / c_g) := by ring
        _ = ((4 + c_sep) / c_sep) ^ d * L * ((k : ℝ) * Real.exp (-((k : ℝ) ^ 2) / c_g)) := by rw [hpow_alg]; ring
        _ ≤ ((4 + c_sep) / c_sep) ^ d * L * (C_ep3 * ((k : ℝ) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hk_exp (by positivity)
        _ = (((4 + c_sep) / c_sep) ^ d * C_ep3 * L) * ((k : ℝ) ^ 2)⁻¹ := by ring
    calc _ ≤ ∑ k ∈ Finset.Ico 1 K_max, (((4 + c_sep) / c_sep) ^ d * C_ep3 * L) * ((k : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hk_bd
      _ = (((4 + c_sep) / c_sep) ^ d * C_ep3 * L) * ∑ k ∈ Finset.Ico 1 K_max, ((k : ℝ) ^ 2)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ (((4 + c_sep) / c_sep) ^ d * C_ep3 * L) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le_two K_max) (by positivity)
      _ = C_out * L := by dsimp only [C_out]; ring
  calc _ ≤ C_in * L + C_out * L := add_le_add hin_bd hout_bd
    _ = C_disc * L := by dsimp only [C_disc]; ring

/-- Cardinality of `c_sep`-separated points in any axis-aligned coordinate slab `∏ j, [a j, a j + s j]`
with `1 ≤ s j` is bounded by `((2 / min (c_sep / (2 d)) 1) ^ d) * ∏ j, s j`. -/
lemma slab_sep_card_le {d M : ℕ} (hd : 1 ≤ d) {pts : Fin M → Ed d} {c_sep : ℝ}
    (hc_pos : 0 < c_sep)
    (hsep : ∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖)
    (a s : Fin d → ℝ) (hs : ∀ j : Fin d, 1 ≤ s j) :
    ((Finset.univ.filter fun p : Fin M => ∀ j : Fin d, a j ≤ (pts p).ofLp j ∧ (pts p).ofLp j ≤ a j + s j).card : ℝ) ≤
      (2 / min (c_sep / (2 * (d : ℝ))) 1) ^ d * ∏ j : Fin d, s j := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let r0 : ℝ := min (c_sep / (4 * (d : ℝ))) (1 / 2)
  have hr0_pos : 0 < r0 := lt_min (div_pos hc_pos (mul_pos (by norm_num) hd_pos)) (by norm_num)
  have hr0_half : 2 * r0 ≤ 1 := by
    have h := min_le_right (c_sep / (4 * (d : ℝ))) (1 / 2 : ℝ); linarith only [h]
  have hr0_sep : 2 * (d : ℝ) * r0 ≤ c_sep / 2 := by
    have h := min_le_left (c_sep / (4 * (d : ℝ))) (1 / 2 : ℝ)
    have hm := mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two hd_pos.le)
    have hEq : 2 * (d : ℝ) * (c_sep / (4 * (d : ℝ))) = c_sep / 2 := by field_simp [hd_pos.ne']; ring
    linarith only [hm, hEq]
  let S_fin : Finset (Fin M) := Finset.univ.filter fun p : Fin M => ∀ j : Fin d, a j ≤ (pts p).ofLp j ∧ (pts p).ofLp j ≤ a j + s j
  let C_p : Fin M → Set (Ed d) := fun p =>
    boxSet d (WithLp.toLp 2 fun j : Fin d => (pts p).ofLp j - r0) (2 * r0)
  let B_thick : Set (Ed d) :=
    {u : Ed d | ∀ j : Fin d, a j - r0 ≤ u.ofLp j ∧ u.ofLp j < a j + s j + r0}
  have hC_meas : ∀ p : Fin M, MeasurableSet (C_p p) := fun p => measurableSet_boxSet d _ _
  have hC_disj : Set.PairwiseDisjoint (S_fin : Set (Fin M)) C_p := by
    intro p _ q _ hpq
    show Disjoint (C_p p) (C_p q)
    rw [Set.disjoint_left]
    intro u hup huq
    have hdist : ∀ j : Fin d, |(pts p).ofLp j - (pts q).ofLp j| ≤ 2 * r0 := fun j => by
      have hpj := hup j; have hqj := huq j
      dsimp only [WithLp.toLp_ofLp] at hpj hqj
      rw [abs_le]; constructor <;> linarith only [hpj.1, hpj.2, hqj.1, hqj.2]
    have hsq : ‖pts p - pts q‖ ^ 2 ≤ (d : ℝ) * (2 * r0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin d, ‖(pts p - pts q).ofLp j‖ ^ 2
          ≤ ∑ _j : Fin d, (2 * r0) ^ 2 := Finset.sum_le_sum fun j _ => by
            have hsub : ‖(pts p - pts q).ofLp j‖ = |(pts p).ofLp j - (pts q).ofLp j| := by
              rw [Real.norm_eq_abs]; rfl
            rw [hsub]; exact pow_le_pow_left₀ (abs_nonneg _) (hdist j) 2
        _ = (d : ℝ) * (2 * r0) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hsq2 : ‖pts p - pts q‖ ^ 2 ≤ (2 * (d : ℝ) * r0) ^ 2 := by
      have h1 : (d : ℝ) * (2 * r0) ^ 2 ≤ (d : ℝ) ^ 2 * (2 * r0) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hd1 (by decide : (2 : ℕ) ≠ 0)) (sq_nonneg _)
      exact hsq.trans (h1.trans_eq (by ring))
    have hle : ‖pts p - pts q‖ ≤ 2 * (d : ℝ) * r0 := by
      have h := Real.sqrt_le_sqrt hsq2
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h
    have hge := hsep p q hpq
    linarith only [hle, hge, hr0_sep, hc_pos]
  have hC_sub : (⋃ p ∈ S_fin, C_p p) ⊆ B_thick := by
    intro u hu
    rcases Set.mem_iUnion₂.mp hu with ⟨p, hp, hup⟩
    have hpS := (Finset.mem_filter.mp hp).2
    intro j
    have hpj := hup j; have hSj := hpS j
    dsimp only [WithLp.toLp_ofLp] at hpj
    constructor <;> linarith only [hpj.1, hpj.2, hSj.1, hSj.2]
  have hvol_B : volume B_thick = ENNReal.ofReal (∏ j : Fin d, (s j + 2 * r0)) := by
    have hmp := PiLp.volume_preserving_ofLp (Fin d)
    let Q_b : Set (Fin d → ℝ) := Set.univ.pi fun j : Fin d => Ico (a j - r0) (a j + s j + r0)
    have hQm : MeasurableSet Q_b := MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hpre : (WithLp.ofLp : Ed d → (Fin d → ℝ)) ⁻¹' Q_b = B_thick := by ext u; simp [Q_b, B_thick]
    rw [← hpre, hmp.measure_preimage hQm.nullMeasurableSet, volume_pi_pi]
    have hprod : ∏ j : Fin d, volume (Ico (a j - r0) (a j + s j + r0)) =
        ∏ j : Fin d, ENNReal.ofReal (s j + 2 * r0) :=
      Finset.prod_congr rfl fun j _ => by rw [Real.volume_Ico]; congr 1; ring
    rw [hprod, ← ENNReal.ofReal_prod_of_nonneg (fun j _ => by have := hs j; linarith only [this, hr0_pos])]
  have hvol_C : ∀ p : Fin M, volume (C_p p) = ENNReal.ofReal ((2 * r0) ^ d) := fun p =>
    volume_boxSet_ennreal d _ (by linarith only [hr0_pos])
  have hmeas_le : volume (⋃ p ∈ S_fin, C_p p) ≤ volume B_thick := measure_mono hC_sub
  rw [measure_biUnion_finset hC_disj (fun p _ => hC_meas p), hvol_B] at hmeas_le
  simp_rw [hvol_C, Finset.sum_const, nsmul_eq_mul] at hmeas_le
  have hreal : (S_fin.card : ℝ) * (2 * r0) ^ d ≤ ∏ j : Fin d, (s j + 2 * r0) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ => by have := hs j; linarith only [this, hr0_pos])] at h1
    exact h1
  have hprod_le : ∏ j : Fin d, (s j + 2 * r0) ≤ (2 : ℝ) ^ d * ∏ j : Fin d, s j := by
    calc ∏ j : Fin d, (s j + 2 * r0) ≤ ∏ j : Fin d, (2 * s j) :=
          Finset.prod_le_prod₀ (fun j _ => by have := hs j; linarith only [this, hr0_pos])
            (fun j _ => by have := hs j; linarith only [this, hr0_half])
      _ = (∏ _j : Fin d, (2 : ℝ)) * ∏ j : Fin d, s j := Finset.prod_mul_distrib
      _ = (2 : ℝ) ^ d * ∏ j : Fin d, s j := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2r0_eq : 2 * r0 = min (c_sep / (2 * (d : ℝ))) 1 := by
    dsimp only [r0]; rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; · field_simp [hd_pos.ne']; ring
    · norm_num
  have h2r0_pos : 0 < (2 * r0) ^ d := pow_pos (by linarith only [hr0_pos]) d
  have hfin : (S_fin.card : ℝ) ≤ ((2 : ℝ) ^ d / (2 * r0) ^ d) * ∏ j : Fin d, s j := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2r0_pos]
    exact hreal.trans hprod_le
  rwa [← div_pow, h2r0_eq] at hfin

/-! ### Pullback of `B_sph` to the Flat Grid Union `Q_big` -/


end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgKernel
