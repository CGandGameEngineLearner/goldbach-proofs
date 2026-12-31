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
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgKernel

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff Classical
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgBase
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgKernel

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgGrid


/-- Support and geometric separation of `eaMicroPush` relative to the sphere image `Q_sph` of `gridUnion d W K_g`. -/
private lemma pullback_sep_ge_half_W {d : ℕ} (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {R T W : ℝ} {K_g : ℕ} (hW2 : 2 ≤ W) (hWT : W ≤ T) (hTW : T + W ≤ (K_g : ℝ) * W)
    (hKgR : 4 * (d : ℝ) * ((K_g : ℝ) * W) ≤ R / 4)
    {w : Ed d → Ed d} (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0) :
    let Q_big := gridUnion d W K_g
    let Q_sph : Set (Sphere d) := (Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' Q_big))
    let z0 := restrictSphere U (e0 d)
    Q_big ⊆ Metric.ball (0 : Ed d) (R / 4) ∧
    (∀ ζ : Sphere d, eaMicroPush d hd U R w ζ ≠ 0 → ζ ∈ Q_sph ∧ ‖ζ.1 - z0.1‖ ≤ 2 * T / R) ∧
    (∀ ζ η : Sphere d, eaMicroPush d hd U R w ζ ≠ 0 → η ∈ Q_sphᶜ → W / 2 ≤ R * ‖ζ.1 - η.1‖) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hW_pos : 0 < W := by linarith only [hW2]
  have hT_pos : 0 < T := by linarith only [hW2, hWT]
  have hKgW_pos : 0 < (K_g : ℝ) * W := by linarith only [hT_pos, hW_pos, hTW]
  have hR_pos : 0 < R := by
    have h1 : 0 < 4 * (d : ℝ) * ((K_g : ℝ) * W) := mul_pos (mul_pos (by norm_num) hd_pos) hKgW_pos
    linarith only [h1, hKgR]
  have hQ_sub : gridUnion d W K_g ⊆ Metric.ball (0 : Ed d) (R / 4) := fun u hu => by
    have hmem := (mem_gridUnion_iff d W K_g u).mp hu
    have hsq : ‖u‖ ^ 2 ≤ (d : ℝ) * ((K_g : ℝ) * W) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖u.ofLp i‖ ^ 2 ≤ ∑ _i : Fin d, ((K_g : ℝ) * W) ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨(hmem i).1, (hmem i).2.le⟩) 2
        _ = (d : ℝ) * ((K_g : ℝ) * W) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by linarith only [hd2]
    have hsq2 : ‖u‖ ^ 2 ≤ ((d : ℝ) * ((K_g : ℝ) * W)) ^ 2 := by
      rw [mul_pow]; exact hsq.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hd1 (by decide : (2 : ℕ) ≠ 0)) (sq_nonneg _))
    have hnorm : ‖u‖ ≤ (d : ℝ) * ((K_g : ℝ) * W) := by
      have h := Real.sqrt_le_sqrt hsq2
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hd_pos.le hKgW_pos.le)] at h
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : 0 < (d : ℝ) * ((K_g : ℝ) * W) := mul_pos hd_pos hKgW_pos
    linarith only [hnorm, hKgR, h1]
  have hTR16 : T ≤ R / 16 := by
    have h8 : 8 * ((K_g : ℝ) * W) ≤ 4 * (d : ℝ) * ((K_g : ℝ) * W) := by
      have hle : (8 : ℝ) ≤ 4 * (d : ℝ) := by linarith only [hd2]
      exact mul_le_mul_of_nonneg_right hle hKgW_pos.le
    linarith only [hTW, hW_pos, h8, hKgR, hR_pos]
  have hsupp_data : ∀ ζ : Sphere d, eaMicroPush d hd U R w ζ ≠ 0 →
      ∃ u : Ed d, ‖u‖ < T ∧ ζ = eaUnitSphere d hd U (R⁻¹ • u) := fun ζ hne => by
    by_contra hno
    apply hne
    refine eaMicroPush_eq_zero_of_not_mem d hd U hR_pos hT_pos hTR16 hw_supp ?_
    rintro ⟨u, hu, rfl⟩
    exact hno ⟨u, by simpa [Metric.mem_ball, dist_zero_right] using hu, rfl⟩
  let Q_big := gridUnion d W K_g
  let Q_sph : Set (Sphere d) := (Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' Q_big))
  let z0 := restrictSphere U (e0 d)
  refine ⟨hQ_sub, fun ζ hne => ?_, fun ζ η hne hη => ?_⟩
  · obtain ⟨u, huT, rfl⟩ := hsupp_data ζ hne
    have huR4 : ‖R⁻¹ • u‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
      calc R⁻¹ * ‖u‖ ≤ R⁻¹ * T := mul_le_mul_of_nonneg_left huT.le (inv_nonneg.mpr hR_pos.le)
        _ ≤ R⁻¹ * (R / 16) := mul_le_mul_of_nonneg_left hTR16 (inv_nonneg.mpr hR_pos.le)
        _ = 1 / 16 := by field_simp [hR_pos.ne']
        _ ≤ 1 / 2 := by norm_num
    have huQ : u ∈ Q_big := (mem_gridUnion_iff d W K_g u).mpr fun i => by
      have hi : |u.ofLp i| < T := by
        have h := PiLp.norm_apply_le u i; rw [Real.norm_eq_abs] at h; exact h.trans_lt huT
      have habs := abs_lt.mp hi
      constructor <;> linarith only [habs.1, habs.2, hTW, hW_pos]
    have hval : (eaUnitSphere d hd U (R⁻¹ • u)).1 = eaUnit d hd U (R⁻¹ • u) :=
      eaUnitSphere_val_of_le d hd U huR4
    refine ⟨?_, ?_⟩
    · change (eaUnitSphere d hd U (R⁻¹ • u)).1 ∈ eaUnit d hd U '' ((fun v : Ed d => R⁻¹ • v) '' Q_big)
      rw [hval]; exact ⟨R⁻¹ • u, ⟨u, huQ, rfl⟩, rfl⟩
    · rw [hval]
      have hbi := (eaChart0_bilipschitz d hd (R⁻¹ • u) (by simpa [Metric.mem_closedBall, dist_zero_right] using huR4)
        (0 : Ed d) (Metric.mem_closedBall_self (by norm_num))).2
      rw [sub_zero, eaChart0_zero] at hbi
      have heq : ‖eaUnit d hd U (R⁻¹ • u) - z0.1‖ = ‖eaChart0 d hd (R⁻¹ • u) - (e0 d).1‖ := by
        change ‖U (eaChart0 d hd (R⁻¹ • u)) - U (e0 d).1‖ = _; rw [← map_sub, U.norm_map]
      rw [heq]
      calc ‖eaChart0 d hd (R⁻¹ • u) - (e0 d).1‖ ≤ 2 * ‖R⁻¹ • u‖ := hbi
        _ = 2 * (R⁻¹ * ‖u‖) := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
        _ ≤ 2 * (R⁻¹ * T) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huT.le (inv_nonneg.mpr hR_pos.le)) zero_le_two
        _ = 2 * T / R := by ring
  · obtain ⟨u, huT, rfl⟩ := hsupp_data ζ hne
    have huR16 : ‖R⁻¹ • u‖ ≤ 1 / 16 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
      calc R⁻¹ * ‖u‖ ≤ R⁻¹ * (R / 16) := mul_le_mul_of_nonneg_left (huT.le.trans hTR16) (inv_nonneg.mpr hR_pos.le)
        _ = 1 / 16 := by field_simp [hR_pos.ne']
    have hval : (eaUnitSphere d hd U (R⁻¹ • u)).1 = eaUnit d hd U (R⁻¹ • u) :=
      eaUnitSphere_val_of_le d hd U (by linarith only [huR16])
    rw [hval]
    by_cases hclose : ‖U.symm η.1 - (e0 d).1‖ ≤ 1 / 4
    · have hinv := eaChart0_eaChart0Inv d hd (by rw [U.symm.norm_map, norm_sphere_val η]) hclose
      let q : Ed d := eaChart0Inv d hd (U.symm η.1)
      have hq_le : ‖q‖ ≤ 1 / 2 := hinv.2
      have hη_eq : η.1 = eaUnit d hd U q := by
        change η.1 = U (eaChart0 d hd q); rw [hinv.1, U.apply_symm_apply]
      have hbi := (eaChart0_bilipschitz d hd (R⁻¹ • u)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using (by linarith only [huR16] : ‖R⁻¹ • u‖ ≤ 1 / 2))
        q (by simpa [Metric.mem_closedBall, dist_zero_right] using hq_le)).1
      have hdist_eq : ‖eaUnit d hd U (R⁻¹ • u) - η.1‖ = ‖eaChart0 d hd (R⁻¹ • u) - eaChart0 d hd q‖ := by
        rw [hη_eq]; change ‖U (eaChart0 d hd (R⁻¹ • u)) - U (eaChart0 d hd q)‖ = _; rw [← map_sub, U.norm_map]
      rw [hdist_eq]
      let v : Ed d := R • q
      have hv_notQ : v ∉ Q_big := by
        intro hvQ; apply hη
        change η.1 ∈ eaUnit d hd U '' ((fun y : Ed d => R⁻¹ • y) '' Q_big)
        rw [hη_eq]; refine ⟨q, ⟨v, hvQ, ?_⟩, rfl⟩
        dsimp only [v]; exact inv_smul_smul₀ hR_pos.ne' q
      have hcoord : ∃ i : Fin d, (K_g : ℝ) * W ≤ |v.ofLp i| := by
        by_contra hall; push Not at hall; apply hv_notQ
        refine (mem_gridUnion_iff d W K_g v).mpr fun i => ?_
        have habs := abs_lt.mp (hall i); exact ⟨habs.1.le, habs.2⟩
      obtain ⟨i, hi⟩ := hcoord
      have hui : |u.ofLp i| < T := by
        have h := PiLp.norm_apply_le u i; rw [Real.norm_eq_abs] at h; exact h.trans_lt huT
      have hdiff_i : W ≤ |u.ofLp i - v.ofLp i| := by
        have htri : |v.ofLp i| ≤ |u.ofLp i - v.ofLp i| + |u.ofLp i| := by
          have := abs_sub_abs_le_abs_sub (v.ofLp i) (u.ofLp i)
          rw [abs_sub_comm] at this; linarith only [this]
        linarith only [htri, hi, hui, hTW]
      have hdiff_uv : W ≤ ‖u - v‖ := by
        have h := PiLp.norm_apply_le (u - v) i
        have hsub : ‖(u - v).ofLp i‖ = |u.ofLp i - v.ofLp i| := by rw [Real.norm_eq_abs]; rfl
        rw [hsub] at h; linarith only [h, hdiff_i]
      have hscale : ‖u - v‖ = R * ‖R⁻¹ • u - q‖ := by
        have hEq : u - v = R • (R⁻¹ • u - q) := by rw [smul_sub, smul_inv_smul₀ hR_pos.ne']
        rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
      have hmul := mul_le_mul_of_nonneg_left hbi hR_pos.le
      rw [← mul_assoc, mul_comm R (1 / 2), mul_assoc, ← hscale] at hmul
      linarith only [hmul, hdiff_uv]
    · push Not at hclose
      have hζ0 : ‖U.symm (eaUnit d hd U (R⁻¹ • u)) - (e0 d).1‖ ≤ 1 / 8 := by
        change ‖U.symm (U (eaChart0 d hd (R⁻¹ • u))) - (e0 d).1‖ ≤ 1 / 8
        rw [U.symm_apply_apply]
        have hbi := (eaChart0_bilipschitz d hd (R⁻¹ • u)
          (by simpa [Metric.mem_closedBall, dist_zero_right] using (by linarith only [huR16] : ‖R⁻¹ • u‖ ≤ 1 / 2))
          (0 : Ed d) (Metric.mem_closedBall_self (by norm_num))).2
        rw [sub_zero, eaChart0_zero] at hbi
        change ‖eaChart0 d hd (R⁻¹ • u) - (e0 d).1‖ ≤ 2 * ‖R⁻¹ • u‖ at hbi
        linarith only [hbi, huR16]
      have htri : ‖U.symm η.1 - (e0 d).1‖ ≤ ‖U.symm (eaUnit d hd U (R⁻¹ • u)) - U.symm η.1‖ +
          ‖U.symm (eaUnit d hd U (R⁻¹ • u)) - (e0 d).1‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (U.symm η.1) (U.symm (eaUnit d hd U (R⁻¹ • u))) (e0 d).1
        rw [norm_sub_rev (U.symm η.1) (U.symm (eaUnit d hd U (R⁻¹ • u)))] at this; exact this
      have hge18 : 1 / 8 ≤ ‖eaUnit d hd U (R⁻¹ • u) - η.1‖ := by
        rw [← U.symm.norm_map, map_sub]; linarith only [htri, hclose, hζ0]
      have hW_R16 : W ≤ R / 16 := hWT.trans hTR16
      have hmul := mul_le_mul_of_nonneg_left hge18 hR_pos.le
      linarith only [hmul, hW_R16, hR_pos]

/-- Exact pullback identity: the `Q_sph`-restricted sphere bivariate form equals `bivSignedOffDiag Q_big K_chart_short`. -/
private lemma pullback_Q_sph_eq {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → Sphere d} (_hx : IsNewtonMinimizer d N x)
    (U : E d ≃ₗᵢ[ℝ] E d) {L : ℝ} (_hL_pos : 0 < L)
    {w : Ed d → Ed d}
    {Q_big : Set (Ed d)} (hQm : MeasurableSet Q_big) (hQ_sub : Q_big ⊆ Metric.ball (0 : Ed d) (R_scale d N / 4))
    (hK_meas : ∀ ζ : Sphere d, AEStronglyMeasurable
      (fun η : Sphere d => if ζ = η then 0 else
        (shortKDeriv ((d : ℝ) - 1) L (R_scale d N * ‖ζ.1 - η.1‖) / (R_scale d N * ‖ζ.1 - η.1‖)) *
          inner ℝ (R_scale d N • (ζ.1 - η.1)) (eaMicroPush d hd U (R_scale d N) w ζ - eaMicroPush d hd U (R_scale d N) w η))
      ((σ d).restrict ((Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' ((fun u : Ed d => (R_scale d N)⁻¹ • u) '' Q_big)))))
    (hK_out_meas : AEStronglyMeasurable
      (fun ζ : Sphere d => ∫ η in ((Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' ((fun u : Ed d => (R_scale d N)⁻¹ • u) '' Q_big))),
        (if ζ = η then 0 else
          (shortKDeriv ((d : ℝ) - 1) L (R_scale d N * ‖ζ.1 - η.1‖) / (R_scale d N * ‖ζ.1 - η.1‖)) *
            inner ℝ (R_scale d N • (ζ.1 - η.1)) (eaMicroPush d hd U (R_scale d N) w ζ - eaMicroPush d hd U (R_scale d N) w η)) ∂(σ d))
      ((σ d).restrict ((Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' ((fun u : Ed d => (R_scale d N)⁻¹ • u) '' Q_big))))) :
    let R := R_scale d N
    let v := eaMicroPush d hd U R w
    let K_s : Sphere d → Sphere d → ℝ := fun ζ η =>
      if ζ = η then 0 else
        (shortKDeriv ((d : ℝ) - 1) L (R * ‖ζ.1 - η.1‖) / (R * ‖ζ.1 - η.1‖)) *
          inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)
    let Q_sph : Set (Sphere d) := (Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' Q_big))
    ((∑ i ∈ Finset.univ.filter (fun j => x j ∈ Q_sph), ∑ j ∈ Finset.univ.filter (fun j => x j ∈ Q_sph), K_s (x i) (x j)) -
      (N : ℝ) * (∑ i ∈ Finset.univ.filter (fun j => x j ∈ Q_sph), ∫ η in Q_sph, K_s (x i) η ∂(σ d)) -
      (N : ℝ) * (∑ j ∈ Finset.univ.filter (fun j => x j ∈ Q_sph), ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d)) +
      (N : ℝ) ^ 2 * ∫ ζ in Q_sph, ∫ η in Q_sph, K_s ζ η ∂(σ d) ∂(σ d)) =
    bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) Q_big (K_chart_short d hd U R L w) := by
  let R : ℝ := R_scale d N
  have hR_pos : 0 < R := R_scale_pos (by omega)
  let v := eaMicroPush d hd U R w
  let K_s : Sphere d → Sphere d → ℝ := fun ζ η =>
    if ζ = η then 0 else
      (shortKDeriv ((d : ℝ) - 1) L (R * ‖ζ.1 - η.1‖) / (R * ‖ζ.1 - η.1‖)) *
        inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)
  let v_E : E d → E d := fun y =>
    if 0 < (U.symm y).ofLp 0 ∧ ‖eaChart0Inv d hd (U.symm y)‖ < 1 / 2 then
      fderiv ℝ (eaMicro d hd U R) (R • eaChart0Inv d hd (U.symm y)) (w (R • eaChart0Inv d hd (U.symm y)))
    else 0
  let K_E : E d → E d → ℝ := fun y z =>
    if y = z then 0 else
      (shortKDeriv ((d : ℝ) - 1) L (R * ‖y - z‖) / (R * ‖y - z‖)) *
        inner ℝ (R • (y - z)) (v_E y - v_E z)
  have hKE_eq : ∀ ζ η : Sphere d, K_E ζ.1 η.1 = K_s ζ η := fun ζ η => by
    dsimp only [K_E, K_s, v_E, v, eaMicroPush]
    have hiff : ζ.1 = η.1 ↔ ζ = η := ⟨Subtype.ext, congrArg Subtype.val⟩
    simp only [hiff]
  have hQ_sub2 : Q_big ⊆ Metric.ball (0 : Ed d) (R / 2) := fun u hu => by
    have hlt : ‖u‖ < R / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hQ_sub hu
    rw [Metric.mem_ball, dist_zero_right]; linarith only [hlt, hR_pos]
  have hKE_chart : ∀ u ∈ Q_big, ∀ y ∈ Q_big,
      K_E (eaUnit d hd U (R⁻¹ • u)) (eaUnit d hd U (R⁻¹ • y)) = K_chart_short d hd U R L w u y := fun u hu y hy => by
    have hu4 : ‖u‖ < R / 4 := by simpa [R, Metric.mem_ball, dist_zero_right] using hQ_sub hu
    have hy4 : ‖y‖ < R / 4 := by simpa [R, Metric.mem_ball, dist_zero_right] using hQ_sub hy
    have hu_le : ‖R⁻¹ • u‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
      calc R⁻¹ * ‖u‖ ≤ R⁻¹ * (R / 4) := mul_le_mul_of_nonneg_left hu4.le (inv_nonneg.mpr hR_pos.le)
        _ = 1 / 4 := by field_simp [hR_pos.ne']
        _ ≤ 1 / 2 := by norm_num
    have hy_le : ‖R⁻¹ • y‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
      calc R⁻¹ * ‖y‖ ≤ R⁻¹ * (R / 4) := mul_le_mul_of_nonneg_left hy4.le (inv_nonneg.mpr hR_pos.le)
        _ = 1 / 4 := by field_simp [hR_pos.ne']
        _ ≤ 1 / 2 := by norm_num
    have hζ_val : (eaUnitSphere d hd U (R⁻¹ • u)).1 = eaUnit d hd U (R⁻¹ • u) := eaUnitSphere_val_of_le d hd U hu_le
    have hη_val : (eaUnitSphere d hd U (R⁻¹ • y)).1 = eaUnit d hd U (R⁻¹ • y) := eaUnitSphere_val_of_le d hd U hy_le
    have hv_u : v_E (eaUnit d hd U (R⁻¹ • u)) = fderiv ℝ (eaMicro d hd U R) u (w u) := by
      rw [← hζ_val]; exact eaMicroPush_eq_fderiv d hd U hR_pos w hu4
    have hv_y : v_E (eaUnit d hd U (R⁻¹ • y)) = fderiv ℝ (eaMicro d hd U R) y (w y) := by
      rw [← hη_val]; exact eaMicroPush_eq_fderiv d hd U hR_pos w hy4
    have hdiff : R • (eaUnit d hd U (R⁻¹ • u) - eaUnit d hd U (R⁻¹ • y)) =
        eaMicro d hd U R u - eaMicro d hd U R y := by rw [smul_sub]; rfl
    have hnorm : R * ‖eaUnit d hd U (R⁻¹ • u) - eaUnit d hd U (R⁻¹ • y)‖ =
        ‖eaMicro d hd U R u - eaMicro d hd U R y‖ := by
      rw [← hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
    have hiff : eaUnit d hd U (R⁻¹ • u) = eaUnit d hd U (R⁻¹ • y) ↔ u = y := by
      constructor
      · intro heq
        have h0 : ‖eaMicro d hd U R u - eaMicro d hd U R y‖ = 0 := by rw [← hnorm, heq, sub_self, norm_zero, mul_zero]
        have hbi := (eaMicro_bilipschitz d hd U hR_pos (u := u) (v := y) (by linarith only [hu4, hR_pos]) (by linarith only [hy4, hR_pos])).1
        have hle0 : ‖u - y‖ ≤ 0 := by linarith only [hbi, h0]
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
      · rintro rfl; rfl
    by_cases huy : u = y
    · subst huy; simp [K_E, K_chart_short]
    · have hne : eaUnit d hd U (R⁻¹ • u) ≠ eaUnit d hd U (R⁻¹ • y) := fun h => huy (hiff.mp h)
      dsimp only [K_E, K_chart_short]; simp only [huy, hne, ite_false]; rw [hv_u, hv_y, hdiff, hnorm]
  let Q_sph : Set (Sphere d) := (Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' Q_big))
  let pts := chartPts d hd U N x
  let M := chartCard d hd U N x
  let F_p : Finset (Fin M) := Finset.univ.filter fun p => pts p ∈ Q_big
  let F_j : Finset (Fin N) := Finset.univ.filter fun j => x j ∈ Q_sph

  -- Term 1: double sum
  have hT1 : (∑ i ∈ F_j, ∑ j ∈ F_j, K_s (x i) (x j)) =
      ∑ p ∈ F_p, ∑ q ∈ F_p, if p = q then 0 else K_chart_short d hd U R L w (pts p) (pts q) := by
    have hstep1 : (∑ p ∈ F_p, ∑ j ∈ F_j, K_E (eaUnit d hd U (R⁻¹ • pts p)) (x j).1) =
        ∑ i ∈ F_j, ∑ j ∈ F_j, K_E (x i).1 (x j).1 :=
      sum_chartPts_eq_sphere hd (by omega) U x hQ_sub (fun y => ∑ j ∈ F_j, K_E y (x j).1)
    rw [show (∑ i ∈ F_j, ∑ j ∈ F_j, K_s (x i) (x j)) = ∑ i ∈ F_j, ∑ j ∈ F_j, K_E (x i).1 (x j).1 from
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hKE_eq (x i) (x j)).symm, ← hstep1]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hstep2 : (∑ q ∈ F_p, K_E (eaUnit d hd U (R⁻¹ • pts p)) (eaUnit d hd U (R⁻¹ • pts q))) =
        ∑ j ∈ F_j, K_E (eaUnit d hd U (R⁻¹ • pts p)) (x j).1 :=
      sum_chartPts_eq_sphere hd (by omega) U x hQ_sub (fun z => K_E (eaUnit d hd U (R⁻¹ • pts p)) z)
    rw [← hstep2]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hKE_chart (pts p) (Finset.mem_filter.mp hp).2 (pts q) (Finset.mem_filter.mp hq).2]
    by_cases hpq : p = q
    · subst hpq; simp [K_chart_short]
    · simp only [hpq, ite_false]
  -- Inner integral identity for any `y ∈ Q_big`
  have hint_y : ∀ u ∈ Q_big,
      ρ_sph d * ∫ y in Q_big, K_chart_short d hd U R L w u y ∂volume =
        (N : ℝ) * ∫ η in Q_sph, K_s (eaUnitSphere d hd U (R⁻¹ • u)) η ∂(σ d) := fun u hu => by
    have hu4 : ‖u‖ < R / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hQ_sub hu
    have hu_le : ‖R⁻¹ • u‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
      calc R⁻¹ * ‖u‖ ≤ R⁻¹ * (R / 4) := mul_le_mul_of_nonneg_left hu4.le (inv_nonneg.mpr hR_pos.le)
        _ = 1 / 4 := by field_simp [hR_pos.ne']
        _ ≤ 1 / 2 := by norm_num
    have hval : (eaUnitSphere d hd U (R⁻¹ • u)).1 = eaUnit d hd U (R⁻¹ • u) := eaUnitSphere_val_of_le d hd U hu_le
    have hmeas_E : AEStronglyMeasurable (fun η : Sphere d => K_E (eaUnit d hd U (R⁻¹ • u)) η.1) ((σ d).restrict Q_sph) := by
      have heq : (fun η : Sphere d => K_E (eaUnit d hd U (R⁻¹ • u)) η.1) =
          fun η : Sphere d => K_s (eaUnitSphere d hd U (R⁻¹ • u)) η := funext fun η => by rw [← hval, hKE_eq]
      rw [heq]; exact hK_meas (eaUnitSphere d hd U (R⁻¹ • u))
    have hpb := integral_eaMicro_eq_sigma d N hd (by omega) U hQm hQ_sub2 hmeas_E
    have hcongr_L : ∫ y in Q_big, K_chart_short d hd U R L w u y ∂volume =
        ∫ y in Q_big, K_E (eaUnit d hd U (R⁻¹ • u)) (eaUnit d hd U (R⁻¹ • y)) ∂volume :=
      setIntegral_congr_fun hQm fun y hy => (hKE_chart u hu y hy).symm
    rw [hcongr_L, hpb]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun η => by dsimp only; rw [← hval, hKE_eq])
  -- Term 2: `- N * ∑_i ∫ η in Q_sph, K_s (x i) η`
  have hT2 : (N : ℝ) * (∑ i ∈ F_j, ∫ η in Q_sph, K_s (x i) η ∂(σ d)) =
      ρ_sph d * (∑ p ∈ F_p, ∫ y in Q_big, K_chart_short d hd U R L w (pts p) y ∂volume) := by
    have hsum : (∑ p ∈ F_p, ∫ η in Q_sph, K_E (eaUnit d hd U (R⁻¹ • pts p)) η.1 ∂(σ d)) =
        ∑ j ∈ F_j, ∫ η in Q_sph, K_E (x j).1 η.1 ∂(σ d) :=
      sum_chartPts_eq_sphere hd (by omega) U x hQ_sub (fun z => ∫ η in Q_sph, K_E z η.1 ∂(σ d))
    have hL : ∑ i ∈ F_j, ∫ η in Q_sph, K_s (x i) η ∂(σ d) =
        ∑ p ∈ F_p, ∫ η in Q_sph, K_E (eaUnit d hd U (R⁻¹ • pts p)) η.1 ∂(σ d) := by
      rw [hsum]; refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun η => (hKE_eq (x i) η).symm)
    rw [hL, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpQ : pts p ∈ Q_big := (Finset.mem_filter.mp hp).2
    have h1 := (hint_y (pts p) hpQ).symm
    have hp4 : ‖pts p‖ < R / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hQ_sub hpQ
    have hval : (eaUnitSphere d hd U (R⁻¹ • pts p)).1 = eaUnit d hd U (R⁻¹ • pts p) := by
      refine eaUnitSphere_val_of_le d hd U ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
      calc R⁻¹ * ‖pts p‖ ≤ R⁻¹ * (R / 4) := mul_le_mul_of_nonneg_left hp4.le (inv_nonneg.mpr hR_pos.le)
        _ = 1 / 4 := by field_simp [hR_pos.ne']
        _ ≤ 1 / 2 := by norm_num
    rw [← h1]; congr 1
    exact integral_congr_ae (Eventually.of_forall fun η => by dsimp only; rw [← hval, hKE_eq])
  -- Term 3: equal to Term 2 by symmetry of `K_s` and `K_chart_short`!
  have hKs_symm : ∀ ζ η : Sphere d, K_s ζ η = K_s η ζ := fun ζ η => by
    dsimp only [K_s]
    by_cases h : ζ = η
    · subst h; simp
    · have h' : η ≠ ζ := Ne.symm h
      simp only [h, h', ite_false, norm_sub_rev η.1 ζ.1]
      have h1 : R • (η.1 - ζ.1) = -(R • (ζ.1 - η.1)) := by rw [← smul_neg, neg_sub]
      have h2 : v η - v ζ = -(v ζ - v η) := (neg_sub _ _).symm
      rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg]
  have hT3 : (N : ℝ) * (∑ j ∈ F_j, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d)) =
      ρ_sph d * (∑ q ∈ F_p, ∫ u in Q_big, K_chart_short d hd U R L w u (pts q) ∂volume) := by
    have hL : ∑ j ∈ F_j, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d) = ∑ j ∈ F_j, ∫ ζ in Q_sph, K_s (x j) ζ ∂(σ d) :=
      Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun ζ => hKs_symm ζ (x j))
    have hR : ∑ q ∈ F_p, ∫ u in Q_big, K_chart_short d hd U R L w u (pts q) ∂volume =
        ∑ q ∈ F_p, ∫ u in Q_big, K_chart_short d hd U R L w (pts q) u ∂volume :=
      Finset.sum_congr rfl fun q _ => integral_congr_ae (Eventually.of_forall fun u => K_chart_short_symm d hd U R L w u (pts q))
    rw [hL, hR, hT2]
  -- Term 4: `N^2 ∫_{Q_sph} ∫_{Q_sph} K_s = ρ^2 ∫_{Q_big} ∫_{Q_big} K_chart_short`
  have hT4 : (N : ℝ) ^ 2 * ∫ ζ in Q_sph, ∫ η in Q_sph, K_s ζ η ∂(σ d) ∂(σ d) =
      (ρ_sph d) ^ 2 * ∫ u in Q_big, ∫ y in Q_big, K_chart_short d hd U R L w u y ∂volume ∂volume := by
    let F_E : E d → ℝ := fun z => ∫ η in Q_sph, K_E z η.1 ∂(σ d)
    have hFE_meas : AEStronglyMeasurable (fun ζ : Sphere d => F_E ζ.1) ((σ d).restrict Q_sph) := by
      have heq : (fun ζ : Sphere d => F_E ζ.1) = fun ζ : Sphere d => ∫ η in Q_sph, K_s ζ η ∂(σ d) :=
        funext fun ζ => integral_congr_ae (Eventually.of_forall fun η => hKE_eq ζ η)
      rw [heq]; exact hK_out_meas
    have hpb_out := integral_eaMicro_eq_sigma d N hd (by omega) U hQm hQ_sub2 hFE_meas
    have hEq_in : ∀ u ∈ Q_big, (N : ℝ) * F_E (eaUnit d hd U (R⁻¹ • u)) =
        ρ_sph d * ∫ y in Q_big, K_chart_short d hd U R L w u y ∂volume := fun u hu => by
      have hu4 : ‖u‖ < R / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hQ_sub hu
      have hval : (eaUnitSphere d hd U (R⁻¹ • u)).1 = eaUnit d hd U (R⁻¹ • u) := by
        refine eaUnitSphere_val_of_le d hd U ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
        calc R⁻¹ * ‖u‖ ≤ R⁻¹ * (R / 4) := mul_le_mul_of_nonneg_left hu4.le (inv_nonneg.mpr hR_pos.le)
          _ = 1 / 4 := by field_simp [hR_pos.ne']
          _ ≤ 1 / 2 := by norm_num
      rw [hint_y u hu]; congr 1
      exact integral_congr_ae (Eventually.of_forall fun η => by dsimp only; rw [← hval, hKE_eq])
    calc (N : ℝ) ^ 2 * ∫ ζ in Q_sph, ∫ η in Q_sph, K_s ζ η ∂(σ d) ∂(σ d)
        = (N : ℝ) * ((N : ℝ) * ∫ ζ in Q_sph, F_E ζ.1 ∂(σ d)) := by
            rw [sq, mul_assoc]; congr 2
            exact integral_congr_ae (Eventually.of_forall fun ζ => integral_congr_ae (Eventually.of_forall fun η => (hKE_eq ζ η).symm))
      _ = (N : ℝ) * (ρ_sph d * ∫ u in Q_big, F_E (eaUnit d hd U (R⁻¹ • u)) ∂volume) := by rw [← hpb_out]
      _ = ρ_sph d * ∫ u in Q_big, ((N : ℝ) * F_E (eaUnit d hd U (R⁻¹ • u))) ∂volume := by
            rw [integral_const_mul]; ring
      _ = ρ_sph d * ∫ u in Q_big, (ρ_sph d * ∫ y in Q_big, K_chart_short d hd U R L w u y ∂volume) ∂volume := by
            congr 1; exact setIntegral_congr_fun hQm hEq_in
      _ = (ρ_sph d) ^ 2 * ∫ u in Q_big, ∫ y in Q_big, K_chart_short d hd U R L w u y ∂volume ∂volume := by
            rw [integral_const_mul]; ring
  dsimp only
  unfold bivSignedOffDiag
  change (∑ i ∈ F_j, ∑ j ∈ F_j, K_s (x i) (x j)) -
      (N : ℝ) * (∑ i ∈ F_j, ∫ η in Q_sph, K_s (x i) η ∂(σ d)) -
      (N : ℝ) * (∑ j ∈ F_j, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d)) +
      (N : ℝ) ^ 2 * ∫ ζ in Q_sph, ∫ η in Q_sph, K_s ζ η ∂(σ d) ∂(σ d) =
    (∑ p ∈ F_p, ∑ q ∈ F_p, if p = q then 0 else K_chart_short d hd U R L w (pts p) (pts q)) -
      ρ_sph d * (∑ p ∈ F_p, ∫ y in Q_big, K_chart_short d hd U R L w (pts p) y ∂volume) -
      ρ_sph d * (∑ q ∈ F_p, ∫ u in Q_big, K_chart_short d hd U R L w u (pts q) ∂volume) +
      (ρ_sph d) ^ 2 * ∫ u in Q_big, ∫ y in Q_big, K_chart_short d hd U R L w u y ∂volume ∂volume
  rw [hT1, hT2, hT3, hT4]

/-- Surface measure bound for a spherical cap `‖ζ - z0‖ ≤ 2 T / R`:
`N * σ({ζ | ‖ζ - z0‖ ≤ 2 T / R}) ≤ (capA d 2)⁻¹ * 2^d * T^d`. -/
private lemma sphere_cap_measure_le {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (z0 : Sphere d) {T : ℝ} (hT_pos : 0 < T) (hTR16 : T ≤ R_scale d N / 16) :
    (N : ℝ) * ((σ d) {ζ : Sphere d | ‖ζ.1 - z0.1‖ ≤ 2 * T / R_scale d N}).toReal ≤
      (capA d 2)⁻¹ * (2 : ℝ) ^ d * T ^ d := by
  let R : ℝ := R_scale d N
  have hR_pos : 0 < R := R_scale_pos hN
  have hcap_pos : 0 < capA d 2 := capA_two_pos hd
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let r : ℝ := 2 * T / R
  have hr_pos : 0 < r := div_pos (mul_pos zero_lt_two hT_pos) hR_pos
  have hr_le2 : r ≤ 2 := by
    dsimp only [r]; rw [div_le_iff₀ hR_pos]; linarith only [hTR16, hR_pos]
  let h_ind : ℝ → ℝ≥0∞ := Set.indicator (Iic r) (fun _ => 1)
  have hh_m : Measurable h_ind := measurable_const.indicator measurableSet_Iic
  have hcap_m : MeasurableSet {ζ : Sphere d | ‖ζ.1 - z0.1‖ ≤ r} :=
    isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const |>.measurableSet
  have hmeas_eq : (σ d) {ζ : Sphere d | ‖ζ.1 - z0.1‖ ≤ r} = ∫⁻ ζ : Sphere d, h_ind ‖ζ.1 - z0.1‖ ∂(σ d) := by
    have hfun : (fun ζ : Sphere d => h_ind ‖ζ.1 - z0.1‖) = Set.indicator {ζ : Sphere d | ‖ζ.1 - z0.1‖ ≤ r} 1 := by
      ext ζ; by_cases h : ‖ζ.1 - z0.1‖ ≤ r <;> simp [h_ind, h]
    rw [hfun, lintegral_indicator_one hcap_m]
  rw [hmeas_eq, lintegral_zonal_dist hd z0 h_ind hh_m]
  have hlint_le : ∫⁻ t in Ioo (0 : ℝ) 2, h_ind t * ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) ≤
      ENNReal.ofReal (r ^ d) := by
    have hmono : ∫⁻ t in Ioo (0 : ℝ) 2, h_ind t * ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) ≤
        ∫⁻ _t in Ioo (0 : ℝ) r, ENNReal.ofReal (r ^ (d - 1)) := by
      have hrewrite : ∫⁻ t in Ioo (0 : ℝ) 2, h_ind t * ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) =
          ∫⁻ t in Ioo (0 : ℝ) 2 ∩ Iic r, ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator (measurableSet_Ioo.inter measurableSet_Iic)]
        refine lintegral_congr fun t => ?_
        by_cases h1 : t ∈ Ioo (0 : ℝ) 2 <;> by_cases h2 : t ∈ Iic r <;> simp [h_ind, h1, h2]
      rw [hrewrite]
      calc _ ≤ ∫⁻ t in Ioo (0 : ℝ) 2 ∩ Iic r, ENNReal.ofReal (r ^ (d - 1)) := by
            refine setLIntegral_mono' (measurableSet_Ioo.inter measurableSet_Iic) fun t ht => ENNReal.ofReal_le_ofReal ?_
            have ht0 : 0 ≤ t := ht.1.1.le
            have h1_nn : 0 ≤ 1 - t ^ 2 / 4 := by nlinarith only [ht.1.1, ht.1.2]
            have h1_le : 1 - t ^ 2 / 4 ≤ 1 := by nlinarith only [ht.1.1]
            have hpow1 : (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤ 1 := Real.rpow_le_one h1_nn h1_le (by linarith only [hd2])
            calc t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)
                ≤ t ^ (d - 1) * 1 := mul_le_mul_of_nonneg_left hpow1 (pow_nonneg ht0 _)
              _ = t ^ (d - 1) := mul_one _
              _ ≤ r ^ (d - 1) := pow_le_pow_left₀ ht0 ht.2 (d - 1)
        _ ≤ ∫⁻ _t in Ioc (0 : ℝ) r, ENNReal.ofReal (r ^ (d - 1)) :=
            lintegral_mono_set fun t ht => ⟨ht.1.1, ht.2⟩
        _ = ∫⁻ _t in Ioo (0 : ℝ) r, ENNReal.ofReal (r ^ (d - 1)) := by
            rw [setLIntegral_const, setLIntegral_const, Real.volume_Ioc, Real.volume_Ioo]
    refine hmono.trans_eq ?_
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _)]
    congr 1; rw [← pow_succ, show d - 1 + 1 = d by omega]
  have hprod : (ENNReal.ofReal (capA d 2))⁻¹ *
        ∫⁻ t in Ioo (0 : ℝ) 2, h_ind t * ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) ≤
      ENNReal.ofReal ((capA d 2)⁻¹ * r ^ d) := by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hcap_pos.le), ENNReal.ofReal_inv_of_pos hcap_pos]
    exact mul_le_mul_of_nonneg_left hlint_le (zero_le : (0 : ℝ≥0∞) ≤ _)
  have htoReal : ((ENNReal.ofReal (capA d 2))⁻¹ *
        ∫⁻ t in Ioo (0 : ℝ) 2, h_ind t * ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2))).toReal ≤
      (capA d 2)⁻¹ * r ^ d :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hRd : R ^ d = (N : ℝ) := R_scale_pow_d (by omega) hN
  calc (N : ℝ) * _ ≤ (N : ℝ) * ((capA d 2)⁻¹ * r ^ d) := mul_le_mul_of_nonneg_left htoReal hN_pos.le
    _ = (N : ℝ) * ((capA d 2)⁻¹ * ((2 : ℝ) ^ d * T ^ d / (N : ℝ))) := by dsimp only [r]; rw [div_pow, mul_pow, hRd]
    _ = (capA d 2)⁻¹ * (2 : ℝ) ^ d * T ^ d := by field_simp [hN_pos.ne']

/-- Measurability, global integrability, pointwise decay, and exterior split identity for the
short-range sphere kernel `K_s` relative to `Q_sph`. -/
private lemma K_s_integrable_and_diff {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x)
    (U : E d ≃ₗᵢ[ℝ] E d) {C_lip C_sd1 T W L B : ℝ} {K_g : ℕ}
    (hClip_pos : 0 < C_lip) (hCsd1_pos : 0 < C_sd1)
    (hlip : ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R T M0 M1 : ℝ} {w : Ed d → Ed d},
      0 < R → 0 < T → T ≤ R / 16 → 0 ≤ M0 → 0 ≤ M1 → ContDiff ℝ 1 w →
      (∀ u : Ed d, T ≤ ‖u‖ → w u = 0) → (∀ u : Ed d, ‖w u‖ ≤ M0) → (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ M1) →
      ∀ ζ η : Sphere d, ‖eaMicroPush d hd U R w ζ - eaMicroPush d hd U R w η‖ ≤ C_lip * (M0 + M1 * R) * ‖ζ.1 - η.1‖)
    (hCsd1 : ∀ L > 0, ∀ r > 0, |r * deriv (shortK ((d : ℝ) - 1) L) r| ≤ C_sd1 * r ^ (-((d : ℝ) - 1)) * Real.exp (-(r ^ 2) / (2 * L ^ 2)))
    (hW2 : 2 ≤ W) (hL1 : 1 ≤ L) (hWT : W ≤ T) (hTW : T + W ≤ (K_g : ℝ) * W)
    (hKgR : 4 * (d : ℝ) * ((K_g : ℝ) * W) ≤ R_scale d N / 4) (hB : 0 ≤ B)
    {w : Ed d → Ed d} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0)
    (hw0 : ∀ u : Ed d, ‖w u‖ ≤ B * T) (hw1 : ∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B) :
    let R := R_scale d N
    let Q_big := gridUnion d W K_g
    let Q_sph : Set (Sphere d) := (Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' Q_big))
    let v := eaMicroPush d hd U R w
    let K_s : Sphere d → Sphere d → ℝ := fun ζ η =>
      if ζ = η then 0 else
        (shortKDeriv ((d : ℝ) - 1) L (R * ‖ζ.1 - η.1‖) / (R * ‖ζ.1 - η.1‖)) *
          inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)
    MeasurableSet Q_sph ∧
    (∀ ζ η : Sphere d, K_s ζ η = K_s η ζ) ∧
    (∀ ζ η : Sphere d, ζ ≠ η →
      |K_s ζ η| ≤ (2 * C_lip * C_sd1) * B * (R * ‖ζ.1 - η.1‖) ^ (-((d : ℝ) - 1)) * Real.exp (-(R * ‖ζ.1 - η.1‖) ^ 2 / (2 * L ^ 2))) ∧
    (∀ ζ : Sphere d, Integrable (K_s ζ) (σ d)) ∧
    (∀ S : Set (Sphere d), MeasurableSet S → Integrable (fun ζ : Sphere d => ∫ η in S, K_s ζ η ∂(σ d)) (σ d)) ∧
    B_sph d N x v (shortKDeriv ((d : ℝ) - 1) L) -
      bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) Q_big (K_chart_short d hd U R L w) =
      2 * ((∑ i ∈ Finset.univ.filter (fun j => x j ∈ Q_sph), ∑ j ∈ Finset.univ.filter (fun j => x j ∈ Q_sphᶜ), K_s (x i) (x j)) -
        (N : ℝ) * (∑ i ∈ Finset.univ.filter (fun j => x j ∈ Q_sph), ∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d)) -
        (N : ℝ) * (∑ j ∈ Finset.univ.filter (fun j => x j ∈ Q_sphᶜ), ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d)) +
        (N : ℝ) ^ 2 * ∫ ζ in Q_sph, ∫ η in Q_sphᶜ, K_s ζ η ∂(σ d) ∂(σ d)) := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [hd2]
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let C_K0 : ℝ := 2 * C_lip * C_sd1
  let R : ℝ := R_scale d N
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have hW_pos : 0 < W := by linarith only [hW2]
  have hL_pos : 0 < L := by linarith only [hL1]
  have hT_pos : 0 < T := by linarith only [hW2, hWT]
  have hKgW_pos : 0 < (K_g : ℝ) * W := by linarith only [hT_pos, hW_pos, hTW]
  have hKgR' : 4 * (d : ℝ) * ((K_g : ℝ) * W) ≤ R / 4 := hKgR
  have hTR16 : T ≤ R / 16 := by
    have h8 : 8 * ((K_g : ℝ) * W) ≤ 4 * (d : ℝ) * ((K_g : ℝ) * W) :=
      mul_le_mul_of_nonneg_right (by linarith only [hd2]) hKgW_pos.le
    linarith only [hTW, hW_pos, h8, hKgR', hR_pos]
  let Q_big := gridUnion d W K_g
  let Q_sph : Set (Sphere d) := (Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' Q_big))
  let v := eaMicroPush d hd U R w
  let K_s : Sphere d → Sphere d → ℝ := fun ζ η =>
    if ζ = η then 0 else
      (shortKDeriv ((d : ℝ) - 1) L (R * ‖ζ.1 - η.1‖) / (R * ‖ζ.1 - η.1‖)) *
        inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)
  obtain ⟨hQ_sub, hv_supp_Q, _⟩ := pullback_sep_ge_half_W hd U hW2 hWT hTW hKgR hw_supp
  have hQm : MeasurableSet Q_big := measurableSet_boxSet d _ _
  have hQsph_m : MeasurableSet Q_sph := by
    let S' : Set (Ed d) := (fun u : Ed d => R⁻¹ • u) '' Q_big
    have hS'_eq : S' = (fun y : Ed d => R • y) ⁻¹' Q_big := by
      ext y; simp only [S', mem_image, mem_preimage]
      exact ⟨fun ⟨u, hu, heq⟩ => by rw [← heq, smul_inv_smul₀ hR_pos.ne']; exact hu,
             fun hy => ⟨R • y, hy, inv_smul_smul₀ hR_pos.ne' y⟩⟩
    have hS'_m : MeasurableSet S' := by rw [hS'_eq]; exact hQm.preimage (continuous_const_smul R).measurable
    have hS'_sub : S' ⊆ Metric.ball (0 : Ed d) (1 / 2) := by
      rintro _ ⟨u, hu, rfl⟩
      have hu4 : ‖u‖ < R / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hQ_sub hu
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
      calc R⁻¹ * ‖u‖ < R⁻¹ * (R / 4) := mul_lt_mul_of_pos_left hu4 (inv_pos.mpr hR_pos)
        _ = 1 / 4 := by field_simp [hR_pos.ne']
        _ < 1 / 2 := by norm_num
    have hA0_m : MeasurableSet ((Subtype.val : Sphere d → E d) ⁻¹' (eaChart0 d hd '' S')) :=
      eaChart0_sphere_preimage_measurableSet d hd hS'_m hS'_sub
    have hA_eq : Q_sph = (restrictSphere U).symm ⁻¹'
        ((Subtype.val : Sphere d → E d) ⁻¹' (eaChart0 d hd '' S')) := by
      ext y; change y.1 ∈ eaUnit d hd U '' S' ↔ U.symm y.1 ∈ eaChart0 d hd '' S'
      simp only [eaUnit, mem_image]
      exact ⟨fun ⟨q, hq, heq⟩ => ⟨q, hq, by rw [← heq, U.symm_apply_apply]⟩,
             fun ⟨q, hq, heq⟩ => ⟨q, hq, by rw [heq, U.apply_symm_apply]⟩⟩
    rw [hA_eq]; exact hA0_m.preimage (restrictSphere U).symm.continuous.measurable
  -- Global Lipschitz + pointwise bound on `K_s` everywhere on `Sphere d × Sphere d`
  have hv_lip : ∀ ζ η : Sphere d, ‖v ζ - v η‖ ≤ 2 * C_lip * B * (R * ‖ζ.1 - η.1‖) := fun ζ η => by
    have h1 := hlip U hR_pos hT_pos hTR16 (mul_nonneg hB hT_pos.le) hB
      (hw.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))) hw_supp hw0 hw1 ζ η
    have hTR1 : T ≤ R := by linarith only [hTR16, hR_pos]
    have hsum : B * T + B * R ≤ 2 * B * R := by
      have hm := mul_le_mul_of_nonneg_left hTR1 hB; linarith only [hm]
    exact h1.trans (calc C_lip * (B * T + B * R) * ‖ζ.1 - η.1‖
        ≤ C_lip * (2 * B * R) * ‖ζ.1 - η.1‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hClip_pos.le) (norm_nonneg _)
      _ = 2 * C_lip * B * (R * ‖ζ.1 - η.1‖) := by ring)
  have hv_cont : Continuous v := by
    rw [Metric.continuous_iff]
    intro ζ ε hε
    let L_v : ℝ := 2 * C_lip * B * R + 1
    have hLv_pos : 0 < L_v := by positivity
    refine ⟨ε / L_v, div_pos hε hLv_pos, fun η hη => ?_⟩
    rw [dist_eq_norm]
    have hdist : ‖ζ.1 - η.1‖ < ε / L_v := by simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hη
    calc ‖v η - v ζ‖ = ‖v ζ - v η‖ := norm_sub_rev _ _
      _ ≤ 2 * C_lip * B * (R * ‖ζ.1 - η.1‖) := hv_lip ζ η
      _ ≤ L_v * ‖ζ.1 - η.1‖ := by
          have h1 : 2 * C_lip * B * R ≤ L_v := by dsimp only [L_v]; linarith only
          calc 2 * C_lip * B * (R * ‖ζ.1 - η.1‖) = (2 * C_lip * B * R) * ‖ζ.1 - η.1‖ := by ring
            _ ≤ L_v * ‖ζ.1 - η.1‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < L_v * (ε / L_v) := mul_lt_mul_of_pos_left hdist hLv_pos
      _ = ε := mul_div_cancel₀ _ hLv_pos.ne'
  have hKs_symm : ∀ ζ η : Sphere d, K_s ζ η = K_s η ζ := fun ζ η => by
    dsimp only [K_s]
    by_cases h : ζ = η
    · subst h; simp
    · have h' : η ≠ ζ := Ne.symm h
      simp only [h, h', ite_false, norm_sub_rev η.1 ζ.1]
      have h1 : R • (η.1 - ζ.1) = -(R • (ζ.1 - η.1)) := by rw [← smul_neg, neg_sub]
      have h2 : v η - v ζ = -(v ζ - v η) := (neg_sub _ _).symm
      rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg]
  have hKs_pt : ∀ ζ η : Sphere d, ζ ≠ η →
      |K_s ζ η| ≤ C_K0 * B * (R * ‖ζ.1 - η.1‖) ^ (-((d : ℝ) - 1)) * Real.exp (-(R * ‖ζ.1 - η.1‖) ^ 2 / (2 * L ^ 2)) := fun ζ η hne => by
    dsimp only [K_s]; simp only [hne, ite_false, abs_mul]
    set r : ℝ := R * ‖ζ.1 - η.1‖
    have hr_pos : 0 < r := mul_pos hR_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne (Subtype.ext h))))
    have hsd_eq : shortKDeriv ((d : ℝ) - 1) L r = deriv (shortK ((d : ℝ) - 1) L) r :=
      ((hasDerivAt_shortK hs_pos hL_pos hr_pos).deriv).symm
    have hsd_bd : |shortKDeriv ((d : ℝ) - 1) L r| ≤ C_sd1 * r ^ (-((d : ℝ) - 1)) * Real.exp (-(r ^ 2) / (2 * L ^ 2)) * r⁻¹ := by
      have h1 := hCsd1 L hL_pos r hr_pos
      rw [← hsd_eq, abs_mul, abs_of_pos hr_pos] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hr_pos.le)
      have hc : r * |shortKDeriv ((d : ℝ) - 1) L r| * r⁻¹ = |shortKDeriv ((d : ℝ) - 1) L r| := by field_simp [hr_pos.ne']
      rwa [hc] at h2
    have hnorm_R : ‖R • (ζ.1 - η.1)‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
    have hin : |inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)| ≤ r * (2 * C_lip * B * r) :=
      (abs_real_inner_le_norm _ _).trans (by rw [hnorm_R]; exact mul_le_mul_of_nonneg_left (hv_lip ζ η) hr_pos.le)
    rw [abs_div, abs_of_pos hr_pos]
    calc |shortKDeriv ((d : ℝ) - 1) L r| / r * |inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)|
        ≤ |shortKDeriv ((d : ℝ) - 1) L r| / r * (r * (2 * C_lip * B * r)) := mul_le_mul_of_nonneg_left hin (by positivity)
      _ = |shortKDeriv ((d : ℝ) - 1) L r| * (2 * C_lip * B * r) := by field_simp [hr_pos.ne']
      _ ≤ (C_sd1 * r ^ (-((d : ℝ) - 1)) * Real.exp (-(r ^ 2) / (2 * L ^ 2)) * r⁻¹) * (2 * C_lip * B * r) :=
          mul_le_mul_of_nonneg_right hsd_bd (by positivity)
      _ = (2 * C_lip * C_sd1) * B * r ^ (-((d : ℝ) - 1)) * Real.exp (-(r ^ 2) / (2 * L ^ 2)) * (r⁻¹ * r) := by ring
      _ = C_K0 * B * r ^ (-((d : ℝ) - 1)) * Real.exp (-(r ^ 2) / (2 * L ^ 2)) := by rw [inv_mul_cancel₀ hr_pos.ne', mul_one]
  -- Measurability and global integrability of `K_s` on `Sphere d`
  have hsd_meas : Measurable (shortKDeriv ((d : ℝ) - 1) L) := shortKDeriv_measurable hs_pos hL_pos
  have hKs_meas_prod : Measurable (Function.uncurry K_s) := by
    have hdiag : MeasurableSet {p : Sphere d × Sphere d | p.1 = p.2} := isClosed_diagonal.measurableSet
    have hraw : Measurable (fun p : Sphere d × Sphere d =>
        (shortKDeriv ((d : ℝ) - 1) L (R * ‖p.1.1 - p.2.1‖) / (R * ‖p.1.1 - p.2.1‖)) *
          inner ℝ (R • (p.1.1 - p.2.1)) (v p.1 - v p.2)) := by
      have hn : Measurable (fun p : Sphere d × Sphere d => R * ‖p.1.1 - p.2.1‖) :=
        (((continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)).norm.const_mul R).measurable
      have hq := (hsd_meas.comp hn).div hn
      have hin : Measurable (fun p : Sphere d × Sphere d => inner ℝ (R • (p.1.1 - p.2.1)) (v p.1 - v p.2)) :=
        (Continuous.inner (𝕜 := ℝ)
          (((continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)).const_smul R)
          ((hv_cont.comp continuous_fst).sub (hv_cont.comp continuous_snd))).measurable
      exact hq.mul hin
    exact Measurable.ite hdiag measurable_const hraw
  have hKs_int_eta : ∀ ζ : Sphere d, Integrable (K_s ζ) (σ d) ∧
      ∫ η : Sphere d, |K_s ζ η| ∂(σ d) ≤ C_K0 * B * (capA d 2)⁻¹ * R ^ (-((d : ℝ) - 1)) * 2 := fun ζ => by
    have hmeas : AEStronglyMeasurable (K_s ζ) (σ d) :=
      (hKs_meas_prod.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hcap_pos : 0 < capA d 2 := capA_two_pos hd
    let M_bnd : ℝ := C_K0 * B * R ^ (-((d : ℝ) - 1))
    let h_rad : ℝ → ℝ≥0∞ := fun t => if t = 0 then 0 else ENNReal.ofReal (M_bnd * t ^ (-((d : ℝ) - 1)))
    have h_rad_m : Measurable h_rad :=
      Measurable.ite (measurableSet_singleton 0) measurable_const
        (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const (-((d : ℝ) - 1)))))
    have hle_dom : ∀ η : Sphere d, ENNReal.ofReal ‖K_s ζ η‖ ≤ h_rad ‖η.1 - ζ.1‖ := fun η => by
      by_cases h : ζ = η
      · subst h; simp [K_s]
      · have hne0 : ‖η.1 - ζ.1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq => h (Subtype.ext heq.symm))
        dsimp only [h_rad]; simp only [hne0, ite_false]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_eq_abs, norm_sub_rev]
        have h1 := hKs_pt ζ η h
        have hexp : Real.exp (-(R * ‖ζ.1 - η.1‖) ^ 2 / (2 * L ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        have hrp : (R * ‖ζ.1 - η.1‖) ^ (-((d : ℝ) - 1)) = R ^ (-((d : ℝ) - 1)) * ‖ζ.1 - η.1‖ ^ (-((d : ℝ) - 1)) :=
          Real.mul_rpow hR_pos.le (norm_nonneg _)
        calc |K_s ζ η| ≤ C_K0 * B * (R * ‖ζ.1 - η.1‖) ^ (-((d : ℝ) - 1)) * 1 :=
              h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
          _ = M_bnd * ‖ζ.1 - η.1‖ ^ (-((d : ℝ) - 1)) := by rw [mul_one, hrp]; dsimp only [M_bnd]; ring
    have hlint : ∫⁻ η : Sphere d, ENNReal.ofReal ‖K_s ζ η‖ ∂(σ d) ≤
        ENNReal.ofReal (C_K0 * B * (capA d 2)⁻¹ * R ^ (-((d : ℝ) - 1)) * 2) := by
      calc ∫⁻ η : Sphere d, ENNReal.ofReal ‖K_s ζ η‖ ∂(σ d)
          ≤ ∫⁻ η : Sphere d, h_rad ‖η.1 - ζ.1‖ ∂(σ d) := lintegral_mono hle_dom
        _ = (ENNReal.ofReal (capA d 2))⁻¹ *
              ∫⁻ t in Ioo (0 : ℝ) 2, h_rad t * ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) :=
            lintegral_zonal_dist hd ζ h_rad h_rad_m
        _ ≤ (ENNReal.ofReal (capA d 2))⁻¹ * ∫⁻ _t in Ioo (0 : ℝ) 2, ENNReal.ofReal M_bnd := by
            refine mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_) (zero_le : (0 : ℝ≥0∞) ≤ _)
            have ht_pos : 0 < t := ht.1
            dsimp only [h_rad]; simp only [ht_pos.ne', ite_false]
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1_nn : 0 ≤ 1 - t ^ 2 / 4 := by nlinarith only [ht.1, ht.2]
            have h1_le : 1 - t ^ 2 / 4 ≤ 1 := by nlinarith only [ht.1]
            have hpow_le : (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤ 1 :=
              Real.rpow_le_one h1_nn h1_le (by linarith only [hd2])
            have hcancel : t ^ (-((d : ℝ) - 1)) * t ^ (d - 1) = 1 := by
              rw [Real.rpow_neg ht_pos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one],
                Real.rpow_natCast, inv_mul_cancel₀ (pow_pos ht_pos _).ne']
            calc M_bnd * t ^ (-((d : ℝ) - 1)) * (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2))
                = M_bnd * (t ^ (-((d : ℝ) - 1)) * t ^ (d - 1)) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) := by ring
              _ = M_bnd * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) := by rw [hcancel, mul_one]
              _ ≤ M_bnd * 1 := mul_le_mul_of_nonneg_left hpow_le (by positivity)
              _ = M_bnd := mul_one _
        _ = (ENNReal.ofReal (capA d 2))⁻¹ * (ENNReal.ofReal M_bnd * volume (Ioo (0 : ℝ) 2)) := by
            rw [setLIntegral_const]
        _ = ENNReal.ofReal (C_K0 * B * (capA d 2)⁻¹ * R ^ (-((d : ℝ) - 1)) * 2) := by
            rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_inv_of_pos hcap_pos,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (inv_nonneg.mpr hcap_pos.le)]
            congr 1; dsimp only [M_bnd]; ring
    have hfin : ∫⁻ η : Sphere d, ‖K_s ζ η‖ₑ ∂(σ d) < ⊤ := by
      have h1 : ∀ η : Sphere d, ‖K_s ζ η‖ₑ = ENNReal.ofReal ‖K_s ζ η‖ := fun η => (ofReal_norm (K_s ζ η)).symm
      simp_rw [h1]
      exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
    have hint : Integrable (K_s ζ) (σ d) := ⟨hmeas, hfin⟩
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _) hint.abs.aestronglyMeasurable]
    have h2 : ∀ η : Sphere d, ENNReal.ofReal |K_s ζ η| = ENNReal.ofReal ‖K_s ζ η‖ := fun _ => rfl
    simp_rw [h2]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hKs_int_out : ∀ S : Set (Sphere d), MeasurableSet S →
      Integrable (fun ζ : Sphere d => ∫ η in S, K_s ζ η ∂(σ d)) (σ d) := fun S hSm => by
    have hmeas_out : AEStronglyMeasurable (fun ζ : Sphere d => ∫ η in S, K_s ζ η ∂(σ d)) (σ d) :=
      hKs_meas_prod.aestronglyMeasurable.integral_prod_right'
    refine (integrable_const (C_K0 * B * (capA d 2)⁻¹ * R ^ (-((d : ℝ) - 1)) * 2)).mono' hmeas_out (Eventually.of_forall fun ζ => ?_)
    calc ‖∫ η in S, K_s ζ η ∂(σ d)‖ ≤ ∫ η in S, ‖K_s ζ η‖ ∂(σ d) := norm_integral_le_integral_norm _
      _ ≤ ∫ η : Sphere d, |K_s ζ η| ∂(σ d) :=
          setIntegral_le_integral (hKs_int_eta ζ).1.abs (Eventually.of_forall fun _ => abs_nonneg _)
      _ ≤ C_K0 * B * (capA d 2)⁻¹ * R ^ (-((d : ℝ) - 1)) * 2 := (hKs_int_eta ζ).2
  -- Apply exact pullback identity on `Q_sph`
  have hpb_eq := pullback_Q_sph_eq hd hN hx U hL_pos hQm hQ_sub
    (fun ζ => (hKs_int_eta ζ).1.aestronglyMeasurable.restrict)
    (hKs_int_out Q_sph hQsph_m).aestronglyMeasurable.restrict
  -- Split `B_sph` into `Q_sph × Q_sph`, `Q_sph × Q_sphᶜ`, `Q_sphᶜ × Q_sph`, and `Q_sphᶜ × Q_sphᶜ` (= 0)!
  have hKs_zero_cc : ∀ ζ ∈ Q_sphᶜ, ∀ η ∈ Q_sphᶜ, K_s ζ η = 0 := fun ζ hζ η hη => by
    have hvζ : v ζ = 0 := by by_contra hne; exact hζ (hv_supp_Q ζ hne).1
    have hvη : v η = 0 := by by_contra hne; exact hη (hv_supp_Q η hne).1
    dsimp only [K_s]; split_ifs <;> simp [hvζ, hvη]
  let F_in : Finset (Fin N) := Finset.univ.filter fun j => x j ∈ Q_sph
  let F_out : Finset (Fin N) := Finset.univ.filter fun j => x j ∈ Q_sphᶜ
  have hF_part : (Finset.univ : Finset (Fin N)) = F_in ∪ F_out := by
    ext j; simp only [F_in, F_out, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Set.mem_compl_iff, true_and, true_iff]
    exact em (x j ∈ Q_sph)
  have hF_disj : Disjoint F_in F_out := by
    rw [Finset.disjoint_left]; intro j h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  -- Exact exterior difference identity (using symmetry `hKs_symm` and `hKs_zero_cc`)
  have hdiff_eq : B_sph d N x v (shortKDeriv ((d : ℝ) - 1) L) -
      bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) Q_big (K_chart_short d hd U R L w) =
      2 * ((∑ i ∈ F_in, ∑ j ∈ F_out, K_s (x i) (x j)) -
        (N : ℝ) * (∑ i ∈ F_in, ∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d)) -
        (N : ℝ) * (∑ j ∈ F_out, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d)) +
        (N : ℝ) ^ 2 * ∫ ζ in Q_sph, ∫ η in Q_sphᶜ, K_s ζ η ∂(σ d) ∂(σ d)) := by
    rw [← hpb_eq]
    unfold B_sph
    have hs_sum : ∀ f : Fin N → ℝ, ∑ i : Fin N, f i = (∑ i ∈ F_in, f i) + ∑ i ∈ F_out, f i := fun f => by
      conv_lhs => rw [hF_part]; rw [Finset.sum_union hF_disj]
    have hs_int : ∀ f : Sphere d → ℝ, Integrable f (σ d) →
        ∫ η : Sphere d, f η ∂(σ d) = (∫ η in Q_sph, f η ∂(σ d)) + ∫ η in Q_sphᶜ, f η ∂(σ d) := fun f hf => by
      rw [← integral_add_compl hQsph_m hf]
    have hD1 : (∑ i : Fin N, ∑ j : Fin N, K_s (x i) (x j)) -
        (∑ i ∈ F_in, ∑ j ∈ F_in, K_s (x i) (x j)) = 2 * ∑ i ∈ F_in, ∑ j ∈ F_out, K_s (x i) (x j) := by
      rw [hs_sum]
      simp_rw [hs_sum]
      have h0 : ∑ i ∈ F_out, ∑ j ∈ F_out, K_s (x i) (x j) = 0 :=
        Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
          hKs_zero_cc (x i) (Finset.mem_filter.mp hi).2 (x j) (Finset.mem_filter.mp hj).2
      have hsym : ∑ i ∈ F_out, ∑ j ∈ F_in, K_s (x i) (x j) = ∑ i ∈ F_in, ∑ j ∈ F_out, K_s (x i) (x j) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hKs_symm (x j) (x i)
      simp_rw [Finset.sum_add_distrib, h0, hsym]; ring
    have hD2 : (∑ i : Fin N, ∫ η : Sphere d, K_s (x i) η ∂(σ d)) -
        (∑ i ∈ F_in, ∫ η in Q_sph, K_s (x i) η ∂(σ d)) =
        (∑ i ∈ F_in, ∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d)) + ∑ j ∈ F_out, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d) := by
      rw [hs_sum]
      have h1 : ∑ i ∈ F_in, ∫ η : Sphere d, K_s (x i) η ∂(σ d) =
          (∑ i ∈ F_in, ∫ η in Q_sph, K_s (x i) η ∂(σ d)) + ∑ i ∈ F_in, ∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hs_int _ (hKs_int_eta (x i)).1
      have h2 : ∑ j ∈ F_out, ∫ η : Sphere d, K_s (x j) η ∂(σ d) =
          ∑ j ∈ F_out, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hs_int _ (hKs_int_eta (x j)).1]
        have h0 : ∫ η in Q_sphᶜ, K_s (x j) η ∂(σ d) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun η hη => hKs_zero_cc (x j) (Finset.mem_filter.mp hj).2 η hη
        rw [h0, add_zero]
        exact integral_congr_ae (Eventually.of_forall fun ζ => hKs_symm (x j) ζ)
      rw [h1, h2]; ring
    have hD3 : (∑ j : Fin N, ∫ ζ : Sphere d, K_s ζ (x j) ∂(σ d)) -
        (∑ j ∈ F_in, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d)) =
        (∑ i ∈ F_in, ∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d)) + ∑ j ∈ F_out, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d) := by
      have ha : ∑ j : Fin N, ∫ ζ : Sphere d, K_s ζ (x j) ∂(σ d) = ∑ j : Fin N, ∫ ζ : Sphere d, K_s (x j) ζ ∂(σ d) :=
        Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun ζ => hKs_symm ζ (x j))
      have hb : ∑ j ∈ F_in, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d) = ∑ j ∈ F_in, ∫ ζ in Q_sph, K_s (x j) ζ ∂(σ d) :=
        Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun ζ => hKs_symm ζ (x j))
      rw [ha, hb]; exact hD2
    have hD4 : (∫ ζ : Sphere d, ∫ η : Sphere d, K_s ζ η ∂(σ d) ∂(σ d)) -
        (∫ ζ in Q_sph, ∫ η in Q_sph, K_s ζ η ∂(σ d) ∂(σ d)) =
        2 * ∫ ζ in Q_sph, ∫ η in Q_sphᶜ, K_s ζ η ∂(σ d) ∂(σ d) := by
      rw [hs_int _ (by simpa only [Measure.restrict_univ] using hKs_int_out Set.univ MeasurableSet.univ)]
      have h1 : ∫ ζ in Q_sph, ∫ η : Sphere d, K_s ζ η ∂(σ d) ∂(σ d) =
          (∫ ζ in Q_sph, ∫ η in Q_sph, K_s ζ η ∂(σ d) ∂(σ d)) +
            ∫ ζ in Q_sph, ∫ η in Q_sphᶜ, K_s ζ η ∂(σ d) ∂(σ d) := by
        rw [← integral_add (hKs_int_out Q_sph hQsph_m).integrableOn (hKs_int_out Q_sphᶜ hQsph_m.compl).integrableOn]
        exact integral_congr_ae (Eventually.of_forall fun ζ => hs_int _ (hKs_int_eta ζ).1)
      have h2 : ∫ ζ in Q_sphᶜ, ∫ η : Sphere d, K_s ζ η ∂(σ d) ∂(σ d) =
          ∫ ζ in Q_sphᶜ, ∫ η in Q_sph, K_s ζ η ∂(σ d) ∂(σ d) := by
        refine setIntegral_congr_fun hQsph_m.compl fun ζ hζ => ?_
        rw [hs_int _ (hKs_int_eta ζ).1]
        have h0 : ∫ η in Q_sphᶜ, K_s ζ η ∂(σ d) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun η hη => hKs_zero_cc ζ hζ η hη
        rw [h0, add_zero]
      have h3 : ∫ ζ in Q_sphᶜ, ∫ η in Q_sph, K_s ζ η ∂(σ d) ∂(σ d) =
          ∫ ζ in Q_sph, ∫ η in Q_sphᶜ, K_s ζ η ∂(σ d) ∂(σ d) := by
        have hprod_int : Integrable (Function.uncurry K_s) (((σ d).restrict Q_sphᶜ).prod ((σ d).restrict Q_sph)) := by
          refine (integrable_prod_iff hKs_meas_prod.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun ζ => (hKs_int_eta ζ).1.integrableOn, ?_⟩
          refine (integrable_const (C_K0 * B * (capA d 2)⁻¹ * R ^ (-((d : ℝ) - 1)) * 2)).mono'
            hKs_meas_prod.aestronglyMeasurable.norm.integral_prod_right' (Eventually.of_forall fun ζ => ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          exact (setIntegral_le_integral (hKs_int_eta ζ).1.abs (Eventually.of_forall fun _ => abs_nonneg _)).trans (hKs_int_eta ζ).2
        rw [integral_integral_swap hprod_int]
        exact integral_congr_ae (Eventually.of_forall fun η => integral_congr_ae (Eventually.of_forall fun ζ => hKs_symm ζ η))
      rw [h1, h2, h3]; ring
    change ((∑ i : Fin N, ∑ j : Fin N, K_s (x i) (x j)) -
        (N : ℝ) * (∑ i : Fin N, ∫ η : Sphere d, K_s (x i) η ∂(σ d)) -
        (N : ℝ) * (∑ j : Fin N, ∫ ζ : Sphere d, K_s ζ (x j) ∂(σ d)) +
        (N : ℝ) ^ 2 * ∫ ζ : Sphere d, ∫ η : Sphere d, K_s ζ η ∂(σ d) ∂(σ d)) -
      ((∑ i ∈ F_in, ∑ j ∈ F_in, K_s (x i) (x j)) -
        (N : ℝ) * (∑ i ∈ F_in, ∫ η in Q_sph, K_s (x i) η ∂(σ d)) -
        (N : ℝ) * (∑ j ∈ F_in, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d)) +
        (N : ℝ) ^ 2 * ∫ ζ in Q_sph, ∫ η in Q_sph, K_s ζ η ∂(σ d) ∂(σ d)) = _
    have hcomb :
        ((∑ i : Fin N, ∑ j : Fin N, K_s (x i) (x j)) -
            (N : ℝ) * (∑ i : Fin N, ∫ η : Sphere d, K_s (x i) η ∂(σ d)) -
            (N : ℝ) * (∑ j : Fin N, ∫ ζ : Sphere d, K_s ζ (x j) ∂(σ d)) +
            (N : ℝ) ^ 2 * ∫ ζ : Sphere d, ∫ η : Sphere d, K_s ζ η ∂(σ d) ∂(σ d)) -
        ((∑ i ∈ F_in, ∑ j ∈ F_in, K_s (x i) (x j)) -
            (N : ℝ) * (∑ i ∈ F_in, ∫ η in Q_sph, K_s (x i) η ∂(σ d)) -
            (N : ℝ) * (∑ j ∈ F_in, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d)) +
            (N : ℝ) ^ 2 * ∫ ζ in Q_sph, ∫ η in Q_sph, K_s ζ η ∂(σ d) ∂(σ d)) =
        ((∑ i : Fin N, ∑ j : Fin N, K_s (x i) (x j)) - ∑ i ∈ F_in, ∑ j ∈ F_in, K_s (x i) (x j)) -
          (N : ℝ) * ((∑ i : Fin N, ∫ η : Sphere d, K_s (x i) η ∂(σ d)) - ∑ i ∈ F_in, ∫ η in Q_sph, K_s (x i) η ∂(σ d)) -
          (N : ℝ) * ((∑ j : Fin N, ∫ ζ : Sphere d, K_s ζ (x j) ∂(σ d)) - ∑ j ∈ F_in, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d)) +
          (N : ℝ) ^ 2 * ((∫ ζ : Sphere d, ∫ η : Sphere d, K_s ζ η ∂(σ d) ∂(σ d)) - ∫ ζ in Q_sph, ∫ η in Q_sph, K_s ζ η ∂(σ d) ∂(σ d)) := by ring
    rw [hcomb, hD1, hD2, hD3, hD4]; ring
  exact ⟨hQsph_m, hKs_symm, hKs_pt, fun ζ => (hKs_int_eta ζ).1, hKs_int_out, hdiff_eq⟩

/-- Abstract 4-term exterior bound on `Q_sph × Q_sphᶜ`, keeping `K_s`, `Q_sph`, and `Cap_T` abstract for fast checking. -/
private lemma B_sph_ext_four_terms_bound {d N : ℕ} {x : Fin N → Sphere d}
    (Q_sph Cap_T : Set (Sphere d)) (K_s : Sphere d → Sphere d → ℝ)
    {A_c C_gs C_gi L : ℝ}
    (hQsph_m : MeasurableSet Q_sph) (hCap_m : MeasurableSet Cap_T)
    (hA : 0 ≤ A_c) (hCgs : 0 ≤ C_gs) (hCgi : 0 ≤ C_gi) (hL : 0 < L)
    (hKs_symm : ∀ ζ η : Sphere d, K_s ζ η = K_s η ζ)
    (hKs_int_eta : ∀ ζ : Sphere d, Integrable (K_s ζ) (σ d))
    (hKs_int_out : Integrable (fun ζ : Sphere d => ∫ η in Q_sphᶜ, K_s ζ η ∂(σ d)) (σ d))
    (hKs_ext_bd : ∀ ζ ∈ Q_sph, ∀ η ∈ Q_sphᶜ,
      |K_s ζ η| ≤ if ζ ∈ Cap_T then A_c * Real.exp (-(R_scale d N * ‖ζ.1 - η.1‖) ^ 2 / (4 * L ^ 2)) else 0)
    (hgs : ∀ ζ : Sphere d, ∑ j : Fin N, Real.exp (-(R_scale d N * ‖(x j).1 - ζ.1‖) ^ 2 / (4 * L ^ 2)) ≤ C_gs * L ^ d)
    (hgi : ∀ ζ : Sphere d, (N : ℝ) * ∫ η : Sphere d, Real.exp (-(R_scale d N * ‖η.1 - ζ.1‖) ^ 2 / (4 * L ^ 2)) ∂(σ d) ≤ C_gi * L ^ d) :
    let F_in : Finset (Fin N) := Finset.univ.filter fun j => x j ∈ Q_sph
    let F_out : Finset (Fin N) := Finset.univ.filter fun j => x j ∈ Q_sphᶜ
    let F_cap : Finset (Fin N) := Finset.univ.filter fun i => x i ∈ Cap_T
    |(∑ i ∈ F_in, ∑ j ∈ F_out, K_s (x i) (x j)) -
      (N : ℝ) * (∑ i ∈ F_in, ∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d)) -
      (N : ℝ) * (∑ j ∈ F_out, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d)) +
      (N : ℝ) ^ 2 * ∫ ζ in Q_sph, ∫ η in Q_sphᶜ, K_s ζ η ∂(σ d) ∂(σ d)| ≤
    ((F_cap.card : ℝ) + (N : ℝ) * ((σ d) Cap_T).toReal) * (A_c * ((C_gs + C_gi) * L ^ d)) := by
  let R : ℝ := R_scale d N
  let F_in : Finset (Fin N) := Finset.univ.filter fun j => x j ∈ Q_sph
  let F_out : Finset (Fin N) := Finset.univ.filter fun j => x j ∈ Q_sphᶜ
  let F_cap : Finset (Fin N) := Finset.univ.filter fun i => x i ∈ Cap_T
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hE1 : |∑ i ∈ F_in, ∑ j ∈ F_out, K_s (x i) (x j)| ≤
      (F_cap.card : ℝ) * (A_c * (C_gs * L ^ d)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hrow : ∀ i ∈ F_in, |∑ j ∈ F_out, K_s (x i) (x j)| ≤
        if x i ∈ Cap_T then A_c * (C_gs * L ^ d) else 0 := fun i hi => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      by_cases hic : x i ∈ Cap_T
      · simp only [hic, ite_true]
        calc ∑ j ∈ F_out, |K_s (x i) (x j)|
            ≤ ∑ j ∈ F_out, (A_c * Real.exp (-(R * ‖(x i).1 - (x j).1‖) ^ 2 / (4 * L ^ 2))) :=
              Finset.sum_le_sum fun j hj => by
                have h := hKs_ext_bd (x i) (Finset.mem_filter.mp hi).2 (x j) (Finset.mem_filter.mp hj).2
                simp only [hic, ite_true] at h; exact h
          _ ≤ ∑ j : Fin N, (A_c * Real.exp (-(R * ‖(x i).1 - (x j).1‖) ^ 2 / (4 * L ^ 2))) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
          _ = A_c * ∑ j : Fin N, Real.exp (-(R * ‖(x j).1 - (x i).1‖) ^ 2 / (4 * L ^ 2)) := by
              rw [← Finset.mul_sum]
              exact congrArg (A_c * ·) (Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev])
          _ ≤ A_c * (C_gs * L ^ d) := mul_le_mul_of_nonneg_left (hgs (x i)) hA
      · simp only [hic, ite_false]
        calc ∑ j ∈ F_out, |K_s (x i) (x j)| ≤ ∑ _j ∈ F_out, (0 : ℝ) :=
              Finset.sum_le_sum fun j hj => by
                have h := hKs_ext_bd (x i) (Finset.mem_filter.mp hi).2 (x j) (Finset.mem_filter.mp hj).2
                simp only [hic, ite_false] at h; exact h
          _ = 0 := by simp
    calc ∑ i ∈ F_in, |∑ j ∈ F_out, K_s (x i) (x j)|
        ≤ ∑ i ∈ F_in, (if x i ∈ Cap_T then A_c * (C_gs * L ^ d) else 0) := Finset.sum_le_sum hrow
      _ ≤ ∑ i : Fin N, (if x i ∈ Cap_T then A_c * (C_gs * L ^ d) else 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun i => by split_ifs <;> positivity
      _ = (F_cap.card : ℝ) * (A_c * (C_gs * L ^ d)) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hE2 : |(N : ℝ) * (∑ i ∈ F_in, ∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d))| ≤
      (F_cap.card : ℝ) * (A_c * (C_gi * L ^ d)) := by
    rw [abs_mul, abs_of_nonneg hN_nn]
    have hrow : ∀ i ∈ F_in, (N : ℝ) * |∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d)| ≤
        if x i ∈ Cap_T then A_c * (C_gi * L ^ d) else 0 := fun i hi => by
      by_cases hic : x i ∈ Cap_T
      · simp only [hic, ite_true]
        have hint_exp : Integrable (fun η : Sphere d => A_c * Real.exp (-(R * ‖η.1 - (x i).1‖) ^ 2 / (4 * L ^ 2))) (σ d) :=
          (Continuous.const_mul (Real.continuous_exp.comp
            (((((continuous_subtype_val.sub continuous_const).norm.const_mul R).pow 2).neg).div_const _)) _).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hle_i : |∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d)| ≤
            A_c * ∫ η : Sphere d, Real.exp (-(R * ‖η.1 - (x i).1‖) ^ 2 / (4 * L ^ 2)) ∂(σ d) := by
          calc |∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d)|
              ≤ ∫ η in Q_sphᶜ, |K_s (x i) η| ∂(σ d) := abs_integral_le_integral_abs
            _ ≤ ∫ η in Q_sphᶜ, (A_c * Real.exp (-(R * ‖η.1 - (x i).1‖) ^ 2 / (4 * L ^ 2))) ∂(σ d) := by
                refine setIntegral_mono_on (hKs_int_eta (x i)).abs.integrableOn hint_exp.integrableOn hQsph_m.compl fun η hη => ?_
                have h := hKs_ext_bd (x i) (Finset.mem_filter.mp hi).2 η hη
                simp only [hic, ite_true] at h; rwa [norm_sub_rev]
            _ ≤ ∫ η : Sphere d, (A_c * Real.exp (-(R * ‖η.1 - (x i).1‖) ^ 2 / (4 * L ^ 2))) ∂(σ d) :=
                setIntegral_le_integral hint_exp (Eventually.of_forall fun _ => by positivity)
            _ = A_c * ∫ η : Sphere d, Real.exp (-(R * ‖η.1 - (x i).1‖) ^ 2 / (4 * L ^ 2)) ∂(σ d) :=
                integral_const_mul _ _
        calc (N : ℝ) * |∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d)|
            ≤ (N : ℝ) * (A_c * ∫ η : Sphere d, Real.exp (-(R * ‖η.1 - (x i).1‖) ^ 2 / (4 * L ^ 2)) ∂(σ d)) :=
              mul_le_mul_of_nonneg_left hle_i hN_nn
          _ = A_c * ((N : ℝ) * ∫ η : Sphere d, Real.exp (-(R * ‖η.1 - (x i).1‖) ^ 2 / (4 * L ^ 2)) ∂(σ d)) := by ring
          _ ≤ A_c * (C_gi * L ^ d) := mul_le_mul_of_nonneg_left (hgi (x i)) hA
      · simp only [hic, ite_false]
        have h0 : ∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d) = 0 := setIntegral_eq_zero_of_forall_eq_zero fun η hη => by
          have h := hKs_ext_bd (x i) (Finset.mem_filter.mp hi).2 η hη
          simp only [hic, ite_false] at h
          exact abs_nonpos_iff.mp h
        rw [h0, abs_zero, mul_zero]
    calc (N : ℝ) * |∑ i ∈ F_in, ∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d)|
        ≤ (N : ℝ) * ∑ i ∈ F_in, |∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hN_nn
      _ = ∑ i ∈ F_in, (N : ℝ) * |∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d)| := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ F_in, (if x i ∈ Cap_T then A_c * (C_gi * L ^ d) else 0) := Finset.sum_le_sum hrow
      _ ≤ ∑ i : Fin N, (if x i ∈ Cap_T then A_c * (C_gi * L ^ d) else 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun i => by split_ifs <;> positivity
      _ = (F_cap.card : ℝ) * (A_c * (C_gi * L ^ d)) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hE3 : |(N : ℝ) * (∑ j ∈ F_out, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d))| ≤
      ((N : ℝ) * ((σ d) Cap_T).toReal) * (A_c * (C_gs * L ^ d)) := by
    rw [abs_mul, abs_of_nonneg hN_nn]
    have hint_j : ∀ j : Fin N, IntegrableOn (fun ζ : Sphere d => |K_s ζ (x j)|) Q_sph (σ d) := fun j =>
      ((hKs_int_eta (x j)).abs.congr (Eventually.of_forall fun ζ => by rw [hKs_symm])).integrableOn
    have hsum_pair : IntegrableOn (fun ζ : Sphere d => ∑ j ∈ F_out, |K_s ζ (x j)|) Q_sph (σ d) ∧
        ∑ j ∈ F_out, ∫ ζ in Q_sph, |K_s ζ (x j)| ∂(σ d) =
          ∫ ζ in Q_sph, ∑ j ∈ F_out, |K_s ζ (x j)| ∂(σ d) := by
      induction F_out using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        have h1 : IntegrableOn (fun ζ : Sphere d => |K_s ζ (x j)| + ∑ k ∈ s, |K_s ζ (x k)|) Q_sph (σ d) :=
          (hint_j j).add ih.1
        have h2 : (fun ζ : Sphere d => ∑ k ∈ insert j s, |K_s ζ (x k)|) =
            fun ζ : Sphere d => |K_s ζ (x j)| + ∑ k ∈ s, |K_s ζ (x k)| :=
          funext fun ζ => Finset.sum_insert hj
        rw [h2, Finset.sum_insert hj, ih.2, integral_add (hint_j j) ih.1]
        exact ⟨h1, rfl⟩
    have hle_sum : |∑ j ∈ F_out, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d)| ≤
        ∫ ζ in Q_sph, ∑ j ∈ F_out, |K_s ζ (x j)| ∂(σ d) := by
      calc |∑ j ∈ F_out, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d)|
          ≤ ∑ j ∈ F_out, |∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ F_out, ∫ ζ in Q_sph, |K_s ζ (x j)| ∂(σ d) := Finset.sum_le_sum fun j _ => abs_integral_le_integral_abs
        _ = ∫ ζ in Q_sph, ∑ j ∈ F_out, |K_s ζ (x j)| ∂(σ d) := hsum_pair.2
    have hpt_sum : ∀ ζ ∈ Q_sph, ∑ j ∈ F_out, |K_s ζ (x j)| ≤
        Set.indicator Cap_T (fun _ => A_c * (C_gs * L ^ d)) ζ := fun ζ hζ => by
      by_cases hζc : ζ ∈ Cap_T
      · rw [Set.indicator_of_mem hζc]
        calc ∑ j ∈ F_out, |K_s ζ (x j)|
            ≤ ∑ j ∈ F_out, (A_c * Real.exp (-(R * ‖ζ.1 - (x j).1‖) ^ 2 / (4 * L ^ 2))) :=
              Finset.sum_le_sum fun j hj => by
                have h := hKs_ext_bd ζ hζ (x j) (Finset.mem_filter.mp hj).2
                simp only [hζc, ite_true] at h; exact h
          _ ≤ ∑ j : Fin N, (A_c * Real.exp (-(R * ‖ζ.1 - (x j).1‖) ^ 2 / (4 * L ^ 2))) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
          _ = A_c * ∑ j : Fin N, Real.exp (-(R * ‖(x j).1 - ζ.1‖) ^ 2 / (4 * L ^ 2)) := by
              rw [← Finset.mul_sum]
              exact congrArg (A_c * ·) (Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev])
          _ ≤ A_c * (C_gs * L ^ d) := mul_le_mul_of_nonneg_left (hgs ζ) hA
      · rw [Set.indicator_of_notMem hζc]
        calc ∑ j ∈ F_out, |K_s ζ (x j)| ≤ ∑ _j ∈ F_out, (0 : ℝ) :=
              Finset.sum_le_sum fun j hj => by
                have h := hKs_ext_bd ζ hζ (x j) (Finset.mem_filter.mp hj).2
                simp only [hζc, ite_false] at h; exact h
          _ = 0 := by simp
    have hind_int : Integrable (Set.indicator Cap_T (fun _ : Sphere d => A_c * (C_gs * L ^ d))) (σ d) :=
      (integrable_const _).indicator hCap_m
    have hsum_int : IntegrableOn (fun ζ : Sphere d => ∑ j ∈ F_out, |K_s ζ (x j)|) Q_sph (σ d) := hsum_pair.1
    have hint_le : ∫ ζ in Q_sph, ∑ j ∈ F_out, |K_s ζ (x j)| ∂(σ d) ≤
        ((σ d) Cap_T).toReal * (A_c * (C_gs * L ^ d)) := by
      calc _ ≤ ∫ ζ in Q_sph, Set.indicator Cap_T (fun _ => A_c * (C_gs * L ^ d)) ζ ∂(σ d) :=
            setIntegral_mono_on hsum_int hind_int.integrableOn hQsph_m hpt_sum
        _ ≤ ∫ ζ : Sphere d, Set.indicator Cap_T (fun _ => A_c * (C_gs * L ^ d)) ζ ∂(σ d) :=
            setIntegral_le_integral hind_int (Eventually.of_forall fun ζ => by by_cases h : ζ ∈ Cap_T <;> simp [h]; positivity)
        _ = ((σ d) Cap_T).toReal * (A_c * (C_gs * L ^ d)) := by
            rw [integral_indicator hCap_m, setIntegral_const, smul_eq_mul]; rfl
    calc (N : ℝ) * |∑ j ∈ F_out, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d)|
        ≤ (N : ℝ) * (((σ d) Cap_T).toReal * (A_c * (C_gs * L ^ d))) :=
          mul_le_mul_of_nonneg_left (hle_sum.trans hint_le) hN_nn
      _ = ((N : ℝ) * ((σ d) Cap_T).toReal) * (A_c * (C_gs * L ^ d)) := by ring
  have hE4 : |(N : ℝ) ^ 2 * ∫ ζ in Q_sph, ∫ η in Q_sphᶜ, K_s ζ η ∂(σ d) ∂(σ d)| ≤
      ((N : ℝ) * ((σ d) Cap_T).toReal) * (A_c * (C_gi * L ^ d)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ))]
    have hpt_out : ∀ ζ ∈ Q_sph, (N : ℝ) * |∫ η in Q_sphᶜ, K_s ζ η ∂(σ d)| ≤
        Set.indicator Cap_T (fun _ => A_c * (C_gi * L ^ d)) ζ := fun ζ hζ => by
      by_cases hζc : ζ ∈ Cap_T
      · rw [Set.indicator_of_mem hζc]
        have hint_exp : Integrable (fun η : Sphere d => A_c * Real.exp (-(R * ‖η.1 - ζ.1‖) ^ 2 / (4 * L ^ 2))) (σ d) :=
          (Continuous.const_mul (Real.continuous_exp.comp
            (((((continuous_subtype_val.sub continuous_const).norm.const_mul R).pow 2).neg).div_const _)) _).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hle_ζ : |∫ η in Q_sphᶜ, K_s ζ η ∂(σ d)| ≤
            A_c * ∫ η : Sphere d, Real.exp (-(R * ‖η.1 - ζ.1‖) ^ 2 / (4 * L ^ 2)) ∂(σ d) := by
          calc |∫ η in Q_sphᶜ, K_s ζ η ∂(σ d)| ≤ ∫ η in Q_sphᶜ, |K_s ζ η| ∂(σ d) := abs_integral_le_integral_abs
            _ ≤ ∫ η in Q_sphᶜ, (A_c * Real.exp (-(R * ‖η.1 - ζ.1‖) ^ 2 / (4 * L ^ 2))) ∂(σ d) := by
                refine setIntegral_mono_on (hKs_int_eta ζ).abs.integrableOn hint_exp.integrableOn hQsph_m.compl fun η hη => ?_
                have h := hKs_ext_bd ζ hζ η hη
                simp only [hζc, ite_true] at h; rwa [norm_sub_rev]
            _ ≤ ∫ η : Sphere d, (A_c * Real.exp (-(R * ‖η.1 - ζ.1‖) ^ 2 / (4 * L ^ 2))) ∂(σ d) :=
                setIntegral_le_integral hint_exp (Eventually.of_forall fun _ => by positivity)
            _ = A_c * ∫ η : Sphere d, Real.exp (-(R * ‖η.1 - ζ.1‖) ^ 2 / (4 * L ^ 2)) ∂(σ d) :=
                integral_const_mul _ _
        calc (N : ℝ) * |∫ η in Q_sphᶜ, K_s ζ η ∂(σ d)|
            ≤ (N : ℝ) * (A_c * ∫ η : Sphere d, Real.exp (-(R * ‖η.1 - ζ.1‖) ^ 2 / (4 * L ^ 2)) ∂(σ d)) :=
              mul_le_mul_of_nonneg_left hle_ζ hN_nn
          _ = A_c * ((N : ℝ) * ∫ η : Sphere d, Real.exp (-(R * ‖η.1 - ζ.1‖) ^ 2 / (4 * L ^ 2)) ∂(σ d)) := by ring
          _ ≤ A_c * (C_gi * L ^ d) := mul_le_mul_of_nonneg_left (hgi ζ) hA
      · rw [Set.indicator_of_notMem hζc]
        have h0 : ∫ η in Q_sphᶜ, K_s ζ η ∂(σ d) = 0 := setIntegral_eq_zero_of_forall_eq_zero fun η hη => by
          have h := hKs_ext_bd ζ hζ η hη
          simp only [hζc, ite_false] at h
          exact abs_nonpos_iff.mp h
        rw [h0, abs_zero, mul_zero]
    have hind_int : Integrable (Set.indicator Cap_T (fun _ : Sphere d => A_c * (C_gi * L ^ d))) (σ d) :=
      (integrable_const _).indicator hCap_m
    have hinner_int : IntegrableOn (fun ζ : Sphere d => (N : ℝ) * |∫ η in Q_sphᶜ, K_s ζ η ∂(σ d)|) Q_sph (σ d) :=
      (hKs_int_out.abs.const_mul (N : ℝ)).integrableOn
    calc (N : ℝ) ^ 2 * |∫ ζ in Q_sph, ∫ η in Q_sphᶜ, K_s ζ η ∂(σ d) ∂(σ d)|
        ≤ (N : ℝ) ^ 2 * ∫ ζ in Q_sph, |∫ η in Q_sphᶜ, K_s ζ η ∂(σ d)| ∂(σ d) :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (sq_nonneg _)
      _ = (N : ℝ) * ∫ ζ in Q_sph, ((N : ℝ) * |∫ η in Q_sphᶜ, K_s ζ η ∂(σ d)|) ∂(σ d) := by
          rw [integral_const_mul]; ring
      _ ≤ (N : ℝ) * ∫ ζ in Q_sph, Set.indicator Cap_T (fun _ => A_c * (C_gi * L ^ d)) ζ ∂(σ d) :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_on hinner_int hind_int.integrableOn hQsph_m hpt_out) hN_nn
      _ ≤ (N : ℝ) * ∫ ζ : Sphere d, Set.indicator Cap_T (fun _ => A_c * (C_gi * L ^ d)) ζ ∂(σ d) :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hind_int (Eventually.of_forall fun ζ => by by_cases h : ζ ∈ Cap_T <;> simp [h]; positivity)) hN_nn
      _ = ((N : ℝ) * ((σ d) Cap_T).toReal) * (A_c * (C_gi * L ^ d)) := by
          rw [integral_indicator hCap_m, setIntegral_const, smul_eq_mul, Measure.real]; ring
  have htri1 := abs_add_le
    ((∑ i ∈ F_in, ∑ j ∈ F_out, K_s (x i) (x j)) -
      (N : ℝ) * (∑ i ∈ F_in, ∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d)) -
      (N : ℝ) * (∑ j ∈ F_out, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d)))
    ((N : ℝ) ^ 2 * ∫ ζ in Q_sph, ∫ η in Q_sphᶜ, K_s ζ η ∂(σ d) ∂(σ d))
  have htri2 := abs_sub
    ((∑ i ∈ F_in, ∑ j ∈ F_out, K_s (x i) (x j)) -
      (N : ℝ) * (∑ i ∈ F_in, ∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d)))
    ((N : ℝ) * (∑ j ∈ F_out, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d)))
  have htri3 := abs_sub
    (∑ i ∈ F_in, ∑ j ∈ F_out, K_s (x i) (x j))
    ((N : ℝ) * (∑ i ∈ F_in, ∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d)))
  have hsum_eq : (F_cap.card : ℝ) * (A_c * (C_gs * L ^ d)) + (F_cap.card : ℝ) * (A_c * (C_gi * L ^ d)) +
      ((N : ℝ) * ((σ d) Cap_T).toReal) * (A_c * (C_gs * L ^ d)) +
      ((N : ℝ) * ((σ d) Cap_T).toReal) * (A_c * (C_gi * L ^ d)) =
      ((F_cap.card : ℝ) + (N : ℝ) * ((σ d) Cap_T).toReal) * (A_c * ((C_gs + C_gi) * L ^ d)) := by ring
  linarith only [htri1, htri2, htri3, hE1, hE2, hE3, hE4, hsum_eq]

/-- Pullback bound for the short-range sphere first-variation form onto the flat grid union `gridUnion d W K_g`. -/
theorem B_sph_short_pullback_grid (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_ext > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) {T W L B : ℝ} {K_g : ℕ},
        2 ≤ W → 1 ≤ L → W ≤ T → T + W ≤ (K_g : ℝ) * W →
        4 * (d : ℝ) * ((K_g : ℝ) * W) ≤ R_scale d N / 4 → 0 ≤ B →
        ∀ {w : Ed d → Ed d}, ContDiff ℝ (⊤ : ℕ∞) w →
          (∀ u : Ed d, T ≤ ‖u‖ → w u = 0) →
          (∀ u : Ed d, ‖w u‖ ≤ B * T) →
          (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B) →
          |B_sph d N x (eaMicroPush d hd U (R_scale d N) w) (shortKDeriv ((d : ℝ) - 1) L) -
            bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d)
              (gridUnion d W K_g) (K_chart_short d hd U (R_scale d N) L w)| ≤
            C_ext * B * T ^ d * L ^ d * Real.exp (-(W ^ 2) / (16 * L ^ 2)) := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [hd2]
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcap_pos : 0 < capA d 2 := capA_two_pos hd
  obtain ⟨C_lip, hClip_pos, hlip⟩ := eaMicroPush_lipschitz d hd
  obtain ⟨C_sd1, hCsd1_pos, hCsd1⟩ := shortK_deriv_gauss_bound ((d : ℝ) - 1) hs_pos
  obtain ⟨C_gs, hCgs_pos, hgs⟩ := sphere_gauss_sum_le d hd
  obtain ⟨C_gi, hCgi_pos, hgi⟩ := sphere_gauss_int_le d hd
  obtain ⟨C_pack, hCpack_pos, hpack⟩ := cap_point_count_le hd
  let C_K0 : ℝ := 2 * C_lip * C_sd1
  let C_cap : ℝ := 2 * C_pack * (2 : ℝ) ^ d + (capA d 2)⁻¹ * (2 : ℝ) ^ d
  let C_ext : ℝ := 2 * C_K0 * (C_gs + C_gi) * C_cap
  refine ⟨C_ext, by positivity, fun {N} hN {x} hx U {T W L B} {K_g} hW2 hL1 hWT hTW hKgR hB {w} hw hw_supp hw0 hw1 => ?_⟩
  let R : ℝ := R_scale d N
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have hW_pos : 0 < W := by linarith only [hW2]
  have hL_pos : 0 < L := by linarith only [hL1]
  have hT_pos : 0 < T := by linarith only [hW2, hWT]
  have hT1 : 1 ≤ T := by linarith only [hW2, hWT]
  have hKgW_pos : 0 < (K_g : ℝ) * W := by linarith only [hT_pos, hW_pos, hTW]
  have hKgR' : 4 * (d : ℝ) * ((K_g : ℝ) * W) ≤ R / 4 := hKgR
  have hTR16 : T ≤ R / 16 := by
    have h8 : 8 * ((K_g : ℝ) * W) ≤ 4 * (d : ℝ) * ((K_g : ℝ) * W) :=
      mul_le_mul_of_nonneg_right (by linarith only [hd2]) hKgW_pos.le
    linarith only [hTW, hW_pos, h8, hKgR', hR_pos]
  let Q_big := gridUnion d W K_g
  let Q_sph : Set (Sphere d) := (Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' Q_big))
  let z0 := restrictSphere U (e0 d)
  let v := eaMicroPush d hd U R w
  let K_s : Sphere d → Sphere d → ℝ := fun ζ η =>
    if ζ = η then 0 else
      (shortKDeriv ((d : ℝ) - 1) L (R * ‖ζ.1 - η.1‖) / (R * ‖ζ.1 - η.1‖)) *
        inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)
  let F_in : Finset (Fin N) := Finset.univ.filter fun j => x j ∈ Q_sph
  let F_out : Finset (Fin N) := Finset.univ.filter fun j => x j ∈ Q_sphᶜ
  obtain ⟨_, hv_supp_Q, hsep_W⟩ := pullback_sep_ge_half_W hd U hW2 hWT hTW hKgR hw_supp
  obtain ⟨hQsph_m, hKs_symm, hKs_pt, hKs_int_eta, hKs_int_out, hdiff_eq⟩ :=
    K_s_integrable_and_diff hd hN hx U hClip_pos hCsd1_pos hlip hCsd1 hW2 hL1 hWT hTW hKgR hB hw hw_supp hw0 hw1
  -- Pointwise Gaussian exterior decay for `ζ ∈ Q_sph`, `η ∈ Q_sphᶜ`
  let E_w : ℝ := Real.exp (-(W ^ 2) / (16 * L ^ 2))
  let Cap_T : Set (Sphere d) := {ζ : Sphere d | ‖ζ.1 - z0.1‖ ≤ 2 * T / R}
  have hKs_ext_bd : ∀ ζ ∈ Q_sph, ∀ η ∈ Q_sphᶜ,
      |K_s ζ η| ≤ if ζ ∈ Cap_T then C_K0 * B * E_w * Real.exp (-(R * ‖ζ.1 - η.1‖) ^ 2 / (4 * L ^ 2)) else 0 := fun ζ _ η hη => by
    by_cases hv0 : v ζ = 0
    · have hvη : v η = 0 := by by_contra hne; exact hη (hv_supp_Q η hne).1
      have hK0 : K_s ζ η = 0 := by dsimp only [K_s]; split_ifs <;> simp [hv0, hvη]
      rw [hK0, abs_zero]; split_ifs <;> positivity
    · have hζ_cap : ζ ∈ Cap_T := (hv_supp_Q ζ hv0).2
      simp only [hζ_cap, ite_true]
      have hW_sep : W / 2 ≤ R * ‖ζ.1 - η.1‖ := hsep_W ζ η hv0 hη
      have hr1 : 1 ≤ R * ‖ζ.1 - η.1‖ := by linarith only [hW2, hW_sep]
      have hne : ζ ≠ η := fun heq => by rw [heq, sub_self, norm_zero, mul_zero] at hr1; linarith only [hr1]
      have h1 := hKs_pt ζ η hne
      have hrpow1 : (R * ‖ζ.1 - η.1‖) ^ (-((d : ℝ) - 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith only [hs_pos])
      have hexp_sp : Real.exp (-(R * ‖ζ.1 - η.1‖) ^ 2 / (2 * L ^ 2)) ≤ E_w * Real.exp (-(R * ‖ζ.1 - η.1‖) ^ 2 / (4 * L ^ 2)) := by
        dsimp only [E_w]; rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hsq : (W / 2) ^ 2 ≤ (R * ‖ζ.1 - η.1‖) ^ 2 := pow_le_pow_left₀ (by linarith only [hW2]) hW_sep 2
        have hsplit : -(R * ‖ζ.1 - η.1‖) ^ 2 / (2 * L ^ 2) =
            -(R * ‖ζ.1 - η.1‖) ^ 2 / (4 * L ^ 2) + -(R * ‖ζ.1 - η.1‖) ^ 2 / (4 * L ^ 2) := by ring
        have hdiv : -(R * ‖ζ.1 - η.1‖) ^ 2 / (4 * L ^ 2) ≤ -(W ^ 2) / (16 * L ^ 2) := by
          have hEq : -(W ^ 2) / (16 * L ^ 2) = -((W / 2) ^ 2) / (4 * L ^ 2) := by ring
          rw [hEq]; exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
        linarith only [hsplit, hdiv]
      calc |K_s ζ η| ≤ C_K0 * B * 1 * (E_w * Real.exp (-(R * ‖ζ.1 - η.1‖) ^ 2 / (4 * L ^ 2))) :=
            h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrpow1 (by positivity)) hexp_sp (Real.exp_pos _).le (by positivity))
        _ = C_K0 * B * E_w * Real.exp (-(R * ‖ζ.1 - η.1‖) ^ 2 / (4 * L ^ 2)) := by ring
  -- Cardinality and measure bounds on `Cap_T`
  let F_cap : Finset (Fin N) := Finset.univ.filter fun i => x i ∈ Cap_T
  have hFcap_card : (F_cap.card : ℝ) ≤ 2 * C_pack * (2 : ℝ) ^ d * T ^ d := by
    have hc := hpack hN hx z0 (div_pos (mul_pos zero_lt_two hT_pos) hR_pos)
    have hRh : (2 * T / R) / hScale d N = 2 * T := by
      dsimp only [R]; rw [div_eq_mul_inv]
      change (2 * T / R_scale d N) * R_scale d N = 2 * T
      exact div_mul_cancel₀ _ hR_pos.ne'
    rw [hRh, mul_pow] at hc
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ d * T ^ d := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hT1)
    exact hc.trans (by nlinarith only [hCpack_pos, h1_le])
  have hCap_vol : (N : ℝ) * ((σ d) Cap_T).toReal ≤ (capA d 2)⁻¹ * (2 : ℝ) ^ d * T ^ d :=
    sphere_cap_measure_le hd (by omega) z0 hT_pos hTR16
  have hCap_m : MeasurableSet Cap_T :=
    isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const |>.measurableSet
  have hsum4 := B_sph_ext_four_terms_bound Q_sph Cap_T K_s
    hQsph_m hCap_m (by positivity : 0 ≤ C_K0 * B * E_w) hCgs_pos.le hCgi_pos.le hL_pos
    hKs_symm hKs_int_eta (hKs_int_out Q_sphᶜ hQsph_m.compl) hKs_ext_bd
    (fun ζ => hgs hN hx ζ hL1) (fun ζ => hgi (by omega) ζ hL1)
  -- Combine all 4 terms
  change |B_sph d N x v (shortKDeriv ((d : ℝ) - 1) L) -
      bivSignedOffDiag d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) Q_big (K_chart_short d hd U R L w)| ≤ _
  rw [hdiff_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcap_sum : (F_cap.card : ℝ) + (N : ℝ) * ((σ d) Cap_T).toReal ≤ C_cap * T ^ d := by
    dsimp only [C_cap]; linarith only [hFcap_card, hCap_vol]
  calc 2 * |(∑ i ∈ F_in, ∑ j ∈ F_out, K_s (x i) (x j)) -
        (N : ℝ) * (∑ i ∈ F_in, ∫ η in Q_sphᶜ, K_s (x i) η ∂(σ d)) -
        (N : ℝ) * (∑ j ∈ F_out, ∫ ζ in Q_sph, K_s ζ (x j) ∂(σ d)) +
        (N : ℝ) ^ 2 * ∫ ζ in Q_sph, ∫ η in Q_sphᶜ, K_s ζ η ∂(σ d) ∂(σ d)|
      ≤ 2 * (((F_cap.card : ℝ) + (N : ℝ) * ((σ d) Cap_T).toReal) * (C_K0 * B * E_w * ((C_gs + C_gi) * L ^ d))) :=
        mul_le_mul_of_nonneg_left hsum4 zero_le_two
    _ ≤ 2 * ((C_cap * T ^ d) * (C_K0 * B * E_w * ((C_gs + C_gi) * L ^ d))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcap_sum (by positivity)) zero_le_two
    _ = C_ext * B * T ^ d * L ^ d * E_w := by dsimp only [C_ext]; ring

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgGrid
