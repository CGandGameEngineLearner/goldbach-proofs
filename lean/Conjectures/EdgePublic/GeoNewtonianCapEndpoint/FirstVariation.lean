import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
  (eucDiv integral_mul_eucDiv integral_eucDiv_eq_zero)
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation

/-! ### Section 1: Sphere First-Variation Form `B_sph` and Chart Pushforward `eaMicroPush` -/

/-- Centered first-variation bilinear form on `S^d` for a radial kernel derivative `K_rad`. -/
def B_sph (d N : ℕ) (x : Fin N → Sphere d) (v : Sphere d → E d) (K_rad : ℝ → ℝ) : ℝ :=
  let R : ℝ := R_scale d N
  let K : Sphere d → Sphere d → ℝ := fun ζ η =>
    if ζ = η then 0 else
      (K_rad (R * ‖ζ.1 - η.1‖) / (R * ‖ζ.1 - η.1‖)) *
        inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)
  (∑ i : Fin N, ∑ j : Fin N, K (x i) (x j)) -
    (N : ℝ) * (∑ i : Fin N, ∫ η : Sphere d, K (x i) η ∂(σ d)) -
    (N : ℝ) * (∑ j : Fin N, ∫ ζ : Sphere d, K ζ (x j) ∂(σ d)) +
    (N : ℝ) ^ 2 * ∫ ζ : Sphere d, ∫ η : Sphere d, K ζ η ∂(σ d) ∂(σ d)

/-- Pushforward of a flat vector field `w` on `Ed d` along `eaMicro d hd U R` onto `Sphere d`. -/
def eaMicroPush (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (R : ℝ) (w : Ed d → Ed d)
    (ζ : Sphere d) : E d :=
  if 0 < (U.symm ζ.1).ofLp 0 ∧ ‖eaChart0Inv d hd (U.symm ζ.1)‖ < 1 / 2 then
    fderiv ℝ (eaMicro d hd U R) (R • eaChart0Inv d hd (U.symm ζ.1))
      (w (R • eaChart0Inv d hd (U.symm ζ.1)))
  else 0

private lemma inv_smul_norm_le_half {d : ℕ} {R : ℝ} (hR : 0 < R) {u : Ed d} (hu : ‖u‖ ≤ R / 2) :
    ‖R⁻¹ • u‖ ≤ 1 / 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have h1 : R⁻¹ * (R / 2) = 1 / 2 := by field_simp [hR.ne']
  calc R⁻¹ * ‖u‖ ≤ R⁻¹ * (R / 2) := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hR.le)
    _ = 1 / 2 := h1

private lemma inv_smul_norm_lt_quarter {d : ℕ} {R : ℝ} (hR : 0 < R) {u : Ed d} (hu : ‖u‖ < R / 4) :
    ‖R⁻¹ • u‖ < 1 / 4 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have h1 : R⁻¹ * (R / 4) = 1 / 4 := by field_simp [hR.ne']
  calc R⁻¹ * ‖u‖ < R⁻¹ * (R / 4) := mul_lt_mul_of_pos_left hu (inv_pos.mpr hR)
    _ = 1 / 4 := h1

private lemma eaChart0_coord_zero_pos (d : ℕ) (hd : 2 ≤ d) {v : Ed d} (hv : ‖v‖ ≤ 1 / 2) :
    0 < (eaChart0 d hd v).ofLp 0 := by
  rw [eaChart0_coord_zero]
  have hr : rSq d hd v ≤ 1 / 4 := by
    have := rSq_le_norm_sq d hd v; nlinarith [norm_nonneg v]
  have hth : |v.ofLp ⟨d - 1, by omega⟩| ≤ 1 / 2 := (abs_last_le_norm d hd v).trans hv
  have hcos : 0 < Real.cos (v.ofLp ⟨d - 1, by omega⟩) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hth).1, Real.pi_gt_three],
      by linarith [(abs_le.mp hth).2, Real.pi_gt_three]⟩
  exact mul_pos (Real.sqrt_pos.mpr (by linarith)) hcos

lemma fderiv_eaMicro_eq_eaUnit (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ} (hR : 0 < R)
    {u : Ed d} (hu : ‖u‖ < 3 / 4 * R) :
    fderiv ℝ (eaMicro d hd U R) u = fderiv ℝ (eaUnit d hd U) (R⁻¹ • u) := by
  have hu' : R⁻¹ • u ∈ Metric.ball (0 : Ed d) (3 / 4) := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have h1 : R⁻¹ * (3 / 4 * R) = 3 / 4 := by field_simp [hR.ne']
    calc R⁻¹ * ‖u‖ < R⁻¹ * (3 / 4 * R) := mul_lt_mul_of_pos_left hu (inv_pos.mpr hR)
      _ = 3 / 4 := h1
  have hda : DifferentiableAt ℝ (eaUnit d hd U) (R⁻¹ • u) :=
    ((eaUnit_contDiffOn d hd U).differentiableOn (by simp) _ hu').differentiableAt
      (Metric.isOpen_ball.mem_nhds hu')
  let L : Ed d →L[ℝ] Ed d := R⁻¹ • ContinuousLinearMap.id ℝ (Ed d)
  have hfd : HasFDerivAt (eaMicro d hd U R) (R • ((fderiv ℝ (eaUnit d hd U) (R⁻¹ • u)).comp L)) u :=
    (hda.hasFDerivAt.comp u L.hasFDerivAt).const_smul R
  rw [hfd.fderiv]
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.id_apply,
    map_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

theorem eaMicroPush_eq_fderiv (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ} (hR : 0 < R)
    (w : Ed d → Ed d) {u : Ed d} (hu : ‖u‖ < R / 4) :
    eaMicroPush d hd U R w (eaUnitSphere d hd U (R⁻¹ • u)) =
      fderiv ℝ (eaMicro d hd U R) u (w u) := by
  have hv_lt : ‖R⁻¹ • u‖ < 1 / 4 := inv_smul_norm_lt_quarter hR hu
  have hv_le : ‖R⁻¹ • u‖ ≤ 1 / 2 := by linarith
  have hval : (eaUnitSphere d hd U (R⁻¹ • u)).1 = eaUnit d hd U (R⁻¹ • u) :=
    eaUnitSphere_val_of_le d hd U hv_le
  have hsymm : U.symm (eaUnitSphere d hd U (R⁻¹ • u)).1 = eaChart0 d hd (R⁻¹ • u) := by
    rw [hval]; unfold eaUnit; exact U.symm_apply_apply _
  have hpos : 0 < (U.symm (eaUnitSphere d hd U (R⁻¹ • u)).1).ofLp 0 := by
    rw [hsymm]; exact eaChart0_coord_zero_pos d hd hv_le
  have hinv : eaChart0Inv d hd (U.symm (eaUnitSphere d hd U (R⁻¹ • u)).1) = R⁻¹ • u := by
    rw [hsymm]; exact eaChart0Inv_eaChart0 d hd hv_le
  unfold eaMicroPush
  rw [hinv, smul_inv_smul₀ hR.ne']
  have hcond : 0 < (U.symm (eaUnitSphere d hd U (R⁻¹ • u)).1).ofLp 0 ∧ ‖R⁻¹ • u‖ < 1 / 2 :=
    ⟨hpos, by linarith⟩
  split_ifs with h
  · rfl
  · exact (h hcond).elim

theorem eaMicroPush_eq_zero_of_not_mem (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {R T : ℝ} (hR : 0 < R) (_hT : 0 < T) (_hTR : T ≤ R / 16)
    {w : Ed d → Ed d} (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0)
    {ζ : Sphere d} (hζ : ζ ∉ (fun u : Ed d => eaUnitSphere d hd U (R⁻¹ • u)) '' Metric.ball 0 T) :
    eaMicroPush d hd U R w ζ = 0 := by
  unfold eaMicroPush
  split_ifs with h
  · let u : Ed d := R • eaChart0Inv d hd (U.symm ζ.1)
    have hTu : T ≤ ‖u‖ := by
      by_contra hlt; push Not at hlt; apply hζ
      refine ⟨u, by simpa [Metric.mem_ball, dist_zero_right] using hlt, Subtype.ext ?_⟩
      have hv_le : ‖R⁻¹ • u‖ ≤ 1 / 2 := by dsimp [u]; rw [inv_smul_smul₀ hR.ne']; exact h.2.le
      rw [eaUnitSphere_val_of_le d hd U hv_le]
      dsimp [u, eaUnit]; rw [inv_smul_smul₀ hR.ne']
      rw [eaChart0_eaChart0Inv_of_pos d hd (by rw [U.symm.norm_map, norm_sphere_val]) h.1,
        U.apply_symm_apply]
    change fderiv ℝ (eaMicro d hd U R) u (w u) = 0
    rw [hw_supp u hTu, map_zero]
  · rfl

private lemma eaMicroPush_mem_chart_of_close (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {ζ : Sphere d} (hclose : ‖U.symm ζ.1 - (e0 d).1‖ < 1 / 4) :
    0 < (U.symm ζ.1).ofLp 0 ∧ ‖eaChart0Inv d hd (U.symm ζ.1)‖ < 1 / 2 := by
  have hn1 : ‖U.symm ζ.1‖ = 1 := by rw [U.symm.norm_map, norm_sphere_val]
  have h0_pos : 0 < (U.symm ζ.1).ofLp 0 := by
    have h1 := PiLp.norm_apply_le (U.symm ζ.1 - (e0 d).1) (0 : Fin (d + 1))
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
    have he0 : ((e0 d).1).ofLp 0 = 1 := by simp [e0, EuclideanSpace.single]
    rw [he0, abs_le] at h1; linarith
  have hinv := eaChart0_eaChart0Inv d hd hn1 hclose.le
  have hbi := (eaChart0_bilipschitz d hd (eaChart0Inv d hd (U.symm ζ.1))
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hinv.2)
    (0 : Ed d) (Metric.mem_closedBall_self (by norm_num))).1
  rw [sub_zero, hinv.1, eaChart0_zero] at hbi
  change (1 / 2) * ‖eaChart0Inv d hd (U.symm ζ.1)‖ ≤ ‖U.symm ζ.1 - (e0 d).1‖ at hbi
  exact ⟨h0_pos, by linarith⟩

theorem eaMicroPush_lipschitz (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_lip > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R T M0 M1 : ℝ}
      {w : Ed d → Ed d}, 0 < R → 0 < T → T ≤ R / 16 → 0 ≤ M0 → 0 ≤ M1 →
      ContDiff ℝ 1 w →
      (∀ u : Ed d, T ≤ ‖u‖ → w u = 0) →
      (∀ u : Ed d, ‖w u‖ ≤ M0) →
      (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ M1) →
      ∀ ζ η : Sphere d,
        ‖eaMicroPush d hd U R w ζ - eaMicroPush d hd U R w η‖ ≤
          C_lip * (M0 + M1 * R) * ‖ζ.1 - η.1‖ := by
  obtain ⟨C1, hC1_pos, hC1⟩ := eaUnit_iteratedFDeriv_bound d hd 1
  obtain ⟨C2, hC2_pos, hC2⟩ := eaUnit_iteratedFDeriv_bound d hd 2
  let C_lip : ℝ := max (8 * C1) (2 * C2 + 2 * C1)
  refine ⟨C_lip, by positivity, fun U R T M0 M1 w hR _hT hTR hM0 hM1 hw hw_supp hM0_bd hM1_bd ζ η => ?_⟩
  have hw_lip : ∀ u v : Ed d, ‖w u - w v‖ ≤ M1 * ‖u - v‖ := fun u v =>
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hw.differentiable one_ne_zero z) (fun z _ => hM1_bd z) convex_univ (mem_univ v) (mem_univ u)
  let inC : Sphere d → Prop := fun p => 0 < (U.symm p.1).ofLp 0 ∧ ‖eaChart0Inv d hd (U.symm p.1)‖ < 1 / 2
  have hval_chart : ∀ p : Sphere d, inC p →
      eaMicroPush d hd U R w p =
        fderiv ℝ (eaUnit d hd U) (eaChart0Inv d hd (U.symm p.1))
          (w (R • eaChart0Inv d hd (U.symm p.1))) := fun p hp => by
    unfold eaMicroPush
    split_ifs with h
    · have hlt : ‖R • eaChart0Inv d hd (U.symm p.1)‖ < 3 / 4 * R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]; nlinarith [hp.2]
      rw [fderiv_eaMicro_eq_eaUnit d hd U hR hlt, inv_smul_smul₀ hR.ne']
    · exact (h hp).elim
  have hzero_big : ∀ p : Sphere d, ¬ inC p ∨ 1 / 16 ≤ ‖eaChart0Inv d hd (U.symm p.1)‖ →
      eaMicroPush d hd U R w p = 0 := by
    intro p hp
    rcases hp with hnot | hge
    · unfold eaMicroPush
      split_ifs with h
      · exact (hnot h).elim
      · rfl
    · by_cases hpc : inC p
      · rw [hval_chart p hpc]
        have hTu : T ≤ ‖R • eaChart0Inv d hd (U.symm p.1)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]; nlinarith
        rw [hw_supp _ hTu, map_zero]
      · unfold eaMicroPush
        split_ifs with h
        · exact (hpc h).elim
        · rfl
  have hnorm_push : ∀ p : Sphere d, ‖eaMicroPush d hd U R w p‖ ≤ C1 * M0 := fun p => by
    by_cases hpc : inC p
    · rw [hval_chart p hpc]
      have h1 : ‖fderiv ℝ (eaUnit d hd U) (eaChart0Inv d hd (U.symm p.1))‖ ≤ C1 := by
        simpa [norm_iteratedFDeriv_one] using
          hC1 U _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hpc.2.le)
      exact ((fderiv ℝ (eaUnit d hd U) _).le_opNorm _).trans
        (mul_le_mul h1 (hM0_bd _) (norm_nonneg _) hC1_pos.le)
    · rw [hzero_big p (Or.inl hpc), norm_zero]; positivity
  have hboth : ∀ p q : Sphere d, inC p → inC q →
      ‖eaMicroPush d hd U R w p - eaMicroPush d hd U R w q‖ ≤
        (2 * C2 * M0 + 2 * C1 * M1 * R) * ‖p.1 - q.1‖ := by
    intro p q hp hq
    rw [hval_chart p hp, hval_chart q hq]
    let a : Ed d := eaChart0Inv d hd (U.symm p.1)
    let b : Ed d := eaChart0Inv d hd (U.symm q.1)
    have ha_cb : a ∈ Metric.closedBall (0 : Ed d) (1 / 2) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.le
    have hb_cb : b ∈ Metric.closedBall (0 : Ed d) (1 / 2) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hq.2.le
    have hbi := (eaUnit_bilipschitz d hd U ha_cb hb_cb).1
    have hea_a : eaUnit d hd U a = p.1 := by
      unfold eaUnit; dsimp [a]
      rw [eaChart0_eaChart0Inv_of_pos d hd (by rw [U.symm.norm_map, norm_sphere_val]) hp.1,
        U.apply_symm_apply]
    have hea_b : eaUnit d hd U b = q.1 := by
      unfold eaUnit; dsimp [b]
      rw [eaChart0_eaChart0Inv_of_pos d hd (by rw [U.symm.norm_map, norm_sphere_val]) hq.1,
        U.apply_symm_apply]
    rw [hea_a, hea_b] at hbi
    have hab : ‖a - b‖ ≤ 2 * ‖p.1 - q.1‖ := by linarith
    have hfd_lip : ‖fderiv ℝ (eaUnit d hd U) a - fderiv ℝ (eaUnit d hd U) b‖ ≤ C2 * ‖a - b‖ := by
      have hcd2 : ContDiffOn ℝ 2 (eaUnit d hd U) (Metric.ball 0 (3 / 4)) :=
        (eaUnit_contDiffOn d hd U).of_le (by simp)
      have hfd1 : ContDiffOn ℝ 1 (fderiv ℝ (eaUnit d hd U)) (Metric.ball 0 (3 / 4)) :=
        hcd2.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
      refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_ (convex_closedBall 0 (1 / 2)) hb_cb ha_cb
      · intro z hz
        have hz_b : z ∈ Metric.ball (0 : Ed d) (3 / 4) := Metric.closedBall_subset_ball (by norm_num) hz
        exact (hfd1.differentiableOn one_ne_zero z hz_b).differentiableAt (Metric.isOpen_ball.mem_nhds hz_b)
      · intro z hz
        have h2 := hC2 U z hz
        rwa [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ), norm_iteratedFDeriv_one (𝕜 := ℝ)] at h2
    have hfb : ‖fderiv ℝ (eaUnit d hd U) b‖ ≤ C1 := by
      simpa [norm_iteratedFDeriv_one] using hC1 U b hb_cb
    have hsplit : fderiv ℝ (eaUnit d hd U) a (w (R • a)) - fderiv ℝ (eaUnit d hd U) b (w (R • b)) =
        (fderiv ℝ (eaUnit d hd U) a - fderiv ℝ (eaUnit d hd U) b) (w (R • a)) +
          fderiv ℝ (eaUnit d hd U) b (w (R • a) - w (R • b)) := by simp [map_sub]
    rw [hsplit]
    have ht1 : ‖(fderiv ℝ (eaUnit d hd U) a - fderiv ℝ (eaUnit d hd U) b) (w (R • a))‖ ≤
        2 * C2 * M0 * ‖p.1 - q.1‖ := by
      calc _ ≤ ‖fderiv ℝ (eaUnit d hd U) a - fderiv ℝ (eaUnit d hd U) b‖ * ‖w (R • a)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C2 * ‖a - b‖) * M0 := mul_le_mul hfd_lip (hM0_bd _) (norm_nonneg _) (by positivity)
        _ ≤ (C2 * (2 * ‖p.1 - q.1‖)) * M0 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab hC2_pos.le) hM0
        _ = 2 * C2 * M0 * ‖p.1 - q.1‖ := by ring
    have ht2 : ‖fderiv ℝ (eaUnit d hd U) b (w (R • a) - w (R • b))‖ ≤
        2 * C1 * M1 * R * ‖p.1 - q.1‖ := by
      have hRa : ‖R • a - R • b‖ = R * ‖a - b‖ := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      calc _ ≤ ‖fderiv ℝ (eaUnit d hd U) b‖ * ‖w (R • a) - w (R • b)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C1 * (M1 * ‖R • a - R • b‖) := mul_le_mul hfb (hw_lip _ _) (norm_nonneg _) hC1_pos.le
        _ = C1 * M1 * R * ‖a - b‖ := by rw [hRa]; ring
        _ ≤ C1 * M1 * R * (2 * ‖p.1 - q.1‖) := mul_le_mul_of_nonneg_left hab (by positivity)
        _ = 2 * C1 * M1 * R * ‖p.1 - q.1‖ := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have hsep_one : ∀ p q : Sphere d, inC p → ‖eaChart0Inv d hd (U.symm p.1)‖ < 1 / 16 → ¬ inC q →
      ‖eaMicroPush d hd U R w p - eaMicroPush d hd U R w q‖ ≤ (8 * C1) * M0 * ‖p.1 - q.1‖ := by
    intro p q hp hp16 hnq
    rw [hzero_big q (Or.inl hnq), sub_zero]
    have hq_far : 1 / 4 ≤ ‖U.symm q.1 - (e0 d).1‖ := by
      by_contra hlt; exact hnq (eaMicroPush_mem_chart_of_close d hd U (lt_of_not_ge hlt))
    have hp_close : ‖U.symm p.1 - (e0 d).1‖ < 1 / 8 := by
      have hbi := (eaChart0_bilipschitz d hd (eaChart0Inv d hd (U.symm p.1))
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.le)
        (0 : Ed d) (Metric.mem_closedBall_self (by norm_num))).2
      rw [sub_zero, eaChart0_eaChart0Inv_of_pos d hd (by rw [U.symm.norm_map, norm_sphere_val]) hp.1,
        eaChart0_zero] at hbi
      change ‖U.symm p.1 - (e0 d).1‖ ≤ 2 * ‖eaChart0Inv d hd (U.symm p.1)‖ at hbi
      linarith
    have hdist : 1 / 8 ≤ ‖p.1 - q.1‖ := by
      rw [← U.symm.norm_map, map_sub]
      have htri : ‖U.symm q.1 - (e0 d).1‖ ≤ ‖U.symm p.1 - U.symm q.1‖ + ‖U.symm p.1 - (e0 d).1‖ := by
        have := norm_add_le (U.symm q.1 - U.symm p.1) (U.symm p.1 - (e0 d).1)
        rw [sub_add_sub_cancel, norm_sub_rev (U.symm q.1) (U.symm p.1)] at this; exact this
      linarith
    calc ‖eaMicroPush d hd U R w p‖ ≤ C1 * M0 := hnorm_push p
      _ = (8 * C1) * M0 * (1 / 8) := by ring
      _ ≤ (8 * C1) * M0 * ‖p.1 - q.1‖ := mul_le_mul_of_nonneg_left hdist (by positivity)
  have hC1_le : 8 * C1 ≤ C_lip := le_max_left _ _
  have hC2_le : 2 * C2 + 2 * C1 ≤ C_lip := le_max_right _ _
  by_cases hζc : inC ζ
  · by_cases hηc : inC η
    · refine (hboth ζ η hζc hηc).trans ?_
      have hM : 2 * C2 * M0 + 2 * C1 * M1 * R ≤ (2 * C2 + 2 * C1) * (M0 + M1 * R) := by
        nlinarith [mul_nonneg hM1 hR.le]
      exact mul_le_mul_of_nonneg_right (hM.trans (mul_le_mul_of_nonneg_right hC2_le (by positivity)))
        (norm_nonneg _)
    · by_cases hζ16 : ‖eaChart0Inv d hd (U.symm ζ.1)‖ < 1 / 16
      · refine (hsep_one ζ η hζc hζ16 hηc).trans ?_
        have hM : (8 * C1) * M0 ≤ C_lip * (M0 + M1 * R) := by
          have h1 : (8 * C1) * M0 ≤ C_lip * M0 := mul_le_mul_of_nonneg_right hC1_le hM0
          nlinarith [mul_nonneg hM1 hR.le, show 0 ≤ C_lip by positivity]
        exact mul_le_mul_of_nonneg_right hM (norm_nonneg _)
      · rw [hzero_big ζ (Or.inr (le_of_not_gt hζ16)), hzero_big η (Or.inl hηc), sub_self, norm_zero]
        positivity
  · by_cases hηc : inC η
    · by_cases hη16 : ‖eaChart0Inv d hd (U.symm η.1)‖ < 1 / 16
      · rw [norm_sub_rev, norm_sub_rev ζ.1 η.1]
        refine (hsep_one η ζ hηc hη16 hζc).trans ?_
        have hM : (8 * C1) * M0 ≤ C_lip * (M0 + M1 * R) := by
          have h1 : (8 * C1) * M0 ≤ C_lip * M0 := mul_le_mul_of_nonneg_right hC1_le hM0
          nlinarith [mul_nonneg hM1 hR.le, show 0 ≤ C_lip by positivity]
        exact mul_le_mul_of_nonneg_right hM (norm_nonneg _)
      · rw [hzero_big ζ (Or.inl hζc), hzero_big η (Or.inr (le_of_not_gt hη16)), sub_self, norm_zero]
        positivity
    · rw [hzero_big ζ (Or.inl hζc), hzero_big η (Or.inl hηc), sub_self, norm_zero]; positivity

private lemma continuous_of_sphere_lip {d : ℕ} {v : Sphere d → E d} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ ζ η : Sphere d, ‖v ζ - v η‖ ≤ L * ‖ζ.1 - η.1‖) : Continuous v :=
  Metric.continuous_iff.mpr fun ζ δ hδ =>
    ⟨δ / (L + 1), by positivity, fun η hη => by
      have hdist : ‖η.1 - ζ.1‖ < δ / (L + 1) := by simpa [Subtype.dist_eq, dist_eq_norm] using hη
      rw [dist_eq_norm]
      calc ‖v η - v ζ‖ ≤ L * ‖η.1 - ζ.1‖ := hlip η ζ
        _ ≤ (L + 1) * ‖η.1 - ζ.1‖ := by nlinarith [norm_nonneg (η.1 - ζ.1)]
        _ < (L + 1) * (δ / (L + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
        _ = δ := mul_div_cancel₀ δ (by positivity)⟩

private lemma exists_C1_bounds_of_supp {d : ℕ} {T : ℝ} (_hT : 0 < T) {w : Ed d → Ed d}
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0) :
    ∃ M0 M1 : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧ (∀ u : Ed d, ‖w u‖ ≤ M0) ∧ (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ M1) := by
  obtain ⟨A0, hA0⟩ := (isCompact_closedBall (0 : Ed d) T).exists_bound_of_continuousOn
    hw.continuous.continuousOn
  obtain ⟨A1, hA1⟩ := (isCompact_closedBall (0 : Ed d) (T + 1)).exists_bound_of_continuousOn
    (hw.continuous_fderiv (by simp)).continuousOn
  refine ⟨max A0 0, max A1 0, le_max_right _ _, le_max_right _ _, fun u => ?_, fun u => ?_⟩
  · by_cases hu : u ∈ Metric.closedBall (0 : Ed d) T
    · exact (hA0 u hu).trans (le_max_left _ _)
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hu
      rw [hw_supp u hu.le, norm_zero]; exact le_max_right _ _
  · by_cases hu : u ∈ Metric.closedBall (0 : Ed d) (T + 1)
    · exact (hA1 u hu).trans (le_max_left _ _)
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hu
      have hev : w =ᶠ[𝓝 u] fun _ => (0 : Ed d) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (by linarith : T < ‖u‖)]
          with z hz
        exact hw_supp z hz.le
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact le_max_right _ _

private lemma eucDiv_eq_zero_of_gt {d : ℕ} {T : ℝ} {w : Ed d → Ed d}
    (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0) {u : Ed d} (hu : T < ‖u‖) :
    eucDiv d w u = 0 := by
  have hev : w =ᶠ[𝓝 u] fun _ => (0 : Ed d) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hu] with z hz
    exact hw_supp z hz.le
  unfold eucDiv
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hev.fderiv_eq, fderiv_const_apply]; simp

/-! ### Section 2: Compactly Supported Flow `flowSph` and Pure Particle Stationarity -/

private def flowSph (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) (R : ℝ) (w : Ed d → Ed d)
    (t : ℝ) (ζ : Sphere d) : Sphere d :=
  if 0 < (U.symm ζ.1).ofLp 0 ∧ ‖eaChart0Inv d hd (U.symm ζ.1)‖ < 1 / 4 then
    eaUnitSphere d hd U
      (R⁻¹ • (R • eaChart0Inv d hd (U.symm ζ.1) + t • w (R • eaChart0Inv d hd (U.symm ζ.1))))
  else ζ

private lemma flowSph_zero (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ} (hR : 0 < R)
    (w : Ed d → Ed d) (ζ : Sphere d) :
    flowSph d hd U R w 0 ζ = ζ := by
  unfold flowSph
  split_ifs with h
  · simp only [zero_smul, add_zero, inv_smul_smul₀ hR.ne']
    apply Subtype.ext
    rw [eaUnitSphere_val_of_le d hd U (by linarith [h.2])]
    unfold eaUnit
    rw [eaChart0_eaChart0Inv_of_pos d hd (by rw [U.symm.norm_map, norm_sphere_val]) h.1,
      U.apply_symm_apply]
  · rfl

private lemma flowSph_step_norm_lt {d : ℕ} {R T M0 t : ℝ} (hR : 0 < R) (hTR : T ≤ R / 16)
    {w : Ed d → Ed d} (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0)
    (hM0_bd : ∀ u : Ed d, ‖w u‖ ≤ M0) (ht : |t| * M0 < R / 16)
    {v : Ed d} (hv : ‖v‖ < 1 / 4) :
    ‖R⁻¹ • (R • v + t • w (R • v))‖ < 1 / 4 := by
  by_cases hu : ‖R • v‖ < T
  · refine inv_smul_norm_lt_quarter hR ?_
    have htri : ‖R • v + t • w (R • v)‖ ≤ ‖R • v‖ + |t| * ‖w (R • v)‖ := by
      have h1 : ‖t • w (R • v)‖ = |t| * ‖w (R • v)‖ := by rw [norm_smul, Real.norm_eq_abs]
      linarith [norm_add_le (R • v) (t • w (R • v))]
    have htw : |t| * ‖w (R • v)‖ ≤ |t| * M0 :=
      mul_le_mul_of_nonneg_left (hM0_bd _) (abs_nonneg t)
    linarith
  · rw [hw_supp (R • v) (le_of_not_gt hu), smul_zero, add_zero, inv_smul_smul₀ hR.ne']
    exact hv

private lemma flowSph_injective (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {R T M0 M1 t : ℝ} (hR : 0 < R) (hTR : T ≤ R / 16)
    {w : Ed d → Ed d} (hw : ContDiff ℝ 1 w) (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0)
    (hM0_bd : ∀ u : Ed d, ‖w u‖ ≤ M0) (hM1_bd : ∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ M1)
    (ht0 : |t| * M0 < R / 16) (ht1 : |t| * M1 < 1 / 2) :
    Function.Injective (flowSph d hd U R w t) := by
  let Q : Sphere d → Prop := fun p => 0 < (U.symm p.1).ofLp 0 ∧ ‖eaChart0Inv d hd (U.symm p.1)‖ < 1 / 4
  have hQ_iff : ∀ p : Sphere d, Q (flowSph d hd U R w t p) ↔ Q p := by
    intro p; unfold flowSph
    split_ifs with hp
    · let v' := R⁻¹ • (R • eaChart0Inv d hd (U.symm p.1) + t • w (R • eaChart0Inv d hd (U.symm p.1)))
      have hv' : ‖v'‖ < 1 / 4 := flowSph_step_norm_lt hR hTR hw_supp hM0_bd ht0 hp.2
      have hsymm : U.symm (eaUnitSphere d hd U v').1 = eaChart0 d hd v' := by
        rw [eaUnitSphere_val_of_le d hd U (by linarith)]; unfold eaUnit; exact U.symm_apply_apply _
      have hpos : 0 < (U.symm (eaUnitSphere d hd U v').1).ofLp 0 := by
        rw [hsymm]; exact eaChart0_coord_zero_pos d hd (by linarith)
      have hinv : eaChart0Inv d hd (U.symm (eaUnitSphere d hd U v').1) = v' := by
        rw [hsymm]; exact eaChart0Inv_eaChart0 d hd (by linarith)
      exact ⟨fun _ => hp, fun _ => ⟨hpos, by rwa [hinv]⟩⟩
    · rfl
  have hfl : ∀ p : Sphere d, Q p → flowSph d hd U R w t p =
      eaUnitSphere d hd U
        (R⁻¹ • (R • eaChart0Inv d hd (U.symm p.1) + t • w (R • eaChart0Inv d hd (U.symm p.1)))) := fun p hp => by
    unfold flowSph
    split_ifs with h
    · rfl
    · exact (h hp).elim
  have hfl_not : ∀ p : Sphere d, ¬ Q p → flowSph d hd U R w t p = p := fun p hp => by
    unfold flowSph
    split_ifs with h
    · exact (hp h).elim
    · rfl
  intro ζ₁ ζ₂ heq
  by_cases h1 : Q ζ₁
  · have h2 : Q ζ₂ := (hQ_iff ζ₂).mp (heq ▸ (hQ_iff ζ₁).mpr h1)
    let v₁ := eaChart0Inv d hd (U.symm ζ₁.1)
    let v₂ := eaChart0Inv d hd (U.symm ζ₂.1)
    have hv₁' : ‖R⁻¹ • (R • v₁ + t • w (R • v₁))‖ < 1 / 4 :=
      flowSph_step_norm_lt hR hTR hw_supp hM0_bd ht0 h1.2
    have hv₂' : ‖R⁻¹ • (R • v₂ + t • w (R • v₂))‖ < 1 / 4 :=
      flowSph_step_norm_lt hR hTR hw_supp hM0_bd ht0 h2.2
    rw [hfl ζ₁ h1, hfl ζ₂ h2] at heq
    have hval_eq := congrArg (fun p : Sphere d => eaChart0Inv d hd (U.symm p.1)) heq
    have hsimp : ∀ v : Ed d, ‖v‖ < 1 / 4 →
        eaChart0Inv d hd (U.symm (eaUnitSphere d hd U v).1) = v := fun v hv => by
      rw [eaUnitSphere_val_of_le d hd U (by linarith)]
      unfold eaUnit; rw [U.symm_apply_apply, eaChart0Inv_eaChart0 d hd (by linarith)]
    rw [hsimp _ hv₁', hsimp _ hv₂'] at hval_eq
    have hu_eq : R • v₁ + t • w (R • v₁) = R • v₂ + t • w (R • v₂) :=
      smul_right_injective (Ed d) (inv_ne_zero hR.ne') hval_eq
    have hdiff : R • v₁ - R • v₂ = -(t • (w (R • v₁) - w (R • v₂))) := by
      have h1' : (R • v₁ - R • v₂) + t • (w (R • v₁) - w (R • v₂)) = 0 := by
        rw [smul_sub]
        have h2 : (R • v₁ - R • v₂) + (t • w (R • v₁) - t • w (R • v₂)) =
            (R • v₁ + t • w (R • v₁)) - (R • v₂ + t • w (R • v₂)) := by abel
        rw [h2, hu_eq, sub_self]
      exact eq_neg_of_add_eq_zero_left h1'
    have hlip : ‖w (R • v₁) - w (R • v₂)‖ ≤ M1 * ‖R • v₁ - R • v₂‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hw.differentiable one_ne_zero z) (fun z _ => hM1_bd z) convex_univ (mem_univ _) (mem_univ _)
    have hnorm_le : ‖R • v₁ - R • v₂‖ ≤ (|t| * M1) * ‖R • v₁ - R • v₂‖ := by
      calc ‖R • v₁ - R • v₂‖ = ‖-(t • (w (R • v₁) - w (R • v₂)))‖ := by rw [hdiff]
        _ = |t| * ‖w (R • v₁) - w (R • v₂)‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ |t| * (M1 * ‖R • v₁ - R • v₂‖) := mul_le_mul_of_nonneg_left hlip (abs_nonneg t)
        _ = (|t| * M1) * ‖R • v₁ - R • v₂‖ := by ring
    have h0 : ‖R • v₁ - R • v₂‖ = 0 := by nlinarith [norm_nonneg (R • v₁ - R • v₂)]
    have hv_eq : v₁ = v₂ := smul_right_injective (Ed d) hR.ne' (sub_eq_zero.mp (norm_eq_zero.mp h0))
    apply Subtype.ext; apply U.symm.injective
    rw [← eaChart0_eaChart0Inv_of_pos d hd (by rw [U.symm.norm_map, norm_sphere_val]) h1.1,
      ← eaChart0_eaChart0Inv_of_pos d hd (by rw [U.symm.norm_map, norm_sphere_val]) h2.1]
    exact congrArg (eaChart0 d hd) hv_eq
  · have h2 : ¬ Q ζ₂ := fun h2 => h1 ((hQ_iff ζ₁).mp (heq.symm ▸ (hQ_iff ζ₂).mpr h2))
    rw [hfl_not ζ₁ h1, hfl_not ζ₂ h2] at heq; exact heq

private lemma hasDerivAt_flowSph_scale (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {R T M0 δ : ℝ} (hR : 0 < R) (hTR : T ≤ R / 16)
    {w : Ed d → Ed d} (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0)
    (hM0_bd : ∀ u : Ed d, ‖w u‖ ≤ M0) (hδM0 : δ * M0 < R / 16)
    (ζ : Sphere d) {t : ℝ} (ht : |t| < δ) :
    let u0 := R • eaChart0Inv d hd (U.symm ζ.1)
    let derivVal : E d :=
      if 0 < (U.symm ζ.1).ofLp 0 ∧ ‖eaChart0Inv d hd (U.symm ζ.1)‖ < 1 / 4 then
        fderiv ℝ (eaMicro d hd U R) (u0 + t • w u0) (w u0)
      else 0
    HasDerivAt (fun s : ℝ => R • (flowSph d hd U R w s ζ).1) derivVal t := by
  intro u0 derivVal
  by_cases hQ : 0 < (U.symm ζ.1).ofLp 0 ∧ ‖eaChart0Inv d hd (U.symm ζ.1)‖ < 1 / 4
  · have hst_of : ∀ s : ℝ, |s| < δ → |s| * M0 < R / 16 := fun s hs => by
      have hM0_nn : 0 ≤ M0 := (norm_nonneg (w 0)).trans (hM0_bd 0)
      rcases eq_or_lt_of_le hM0_nn with rfl | hpos
      · rw [mul_zero]; positivity
      · exact (mul_lt_mul_of_pos_right hs hpos).trans hδM0
    have hev : (fun s : ℝ => R • (flowSph d hd U R w s ζ).1) =ᶠ[𝓝 t]
        fun s => eaMicro d hd U R (u0 + s • w u0) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with s hs
      have hv' := flowSph_step_norm_lt hR hTR hw_supp hM0_bd (hst_of s hs) hQ.2
      unfold flowSph eaMicro
      split_ifs with h
      · rw [eaUnitSphere_val_of_le d hd U (by linarith)]
      · exact (h hQ).elim
    have hlt_t : ‖u0 + t • w u0‖ < 3 / 4 * R := by
      have hv' := flowSph_step_norm_lt hR hTR hw_supp hM0_bd (hst_of t ht) hQ.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at hv'
      have h1 := mul_lt_mul_of_pos_left hv' hR
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at h1
      linarith
    have hda : DifferentiableAt ℝ (eaMicro d hd U R) (u0 + t • w u0) :=
      ((eaMicro_contDiffOn d hd U hR).differentiableOn (by simp) _
        (by simpa [Metric.mem_ball, dist_zero_right] using hlt_t)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hlt_t))
    have hline : HasDerivAt (fun s : ℝ => u0 + s • w u0) (w u0) t := by
      simpa using ((hasDerivAt_id t).smul_const (w u0)).const_add u0
    have hcomp := hda.hasFDerivAt.comp_hasDerivAt t hline
    have hd_eq : derivVal = fderiv ℝ (eaMicro d hd U R) (u0 + t • w u0) (w u0) := by
      dsimp only [derivVal]
      split_ifs with h
      · rfl
      · exact (h hQ).elim
    rw [hd_eq]; exact hcomp.congr_of_eventuallyEq hev
  · have hconst : (fun s : ℝ => R • (flowSph d hd U R w s ζ).1) = fun _ => R • ζ.1 := by
      funext s; unfold flowSph
      split_ifs with h
      · exact (hQ h).elim
      · rfl
    have hd_eq : derivVal = 0 := by
      dsimp only [derivVal]
      split_ifs with h
      · exact (hQ h).elim
      · rfl
    rw [hconst, hd_eq]; exact hasDerivAt_const t (R • ζ.1)

private lemma hasDerivAt_flowSph_scale_zero (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {R T M0 δ : ℝ} (hR : 0 < R) (hTR : T ≤ R / 16) (hδ : 0 < δ)
    {w : Ed d → Ed d} (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0)
    (hM0_bd : ∀ u : Ed d, ‖w u‖ ≤ M0) (hδM0 : δ * M0 < R / 16) (ζ : Sphere d) :
    HasDerivAt (fun s : ℝ => R • (flowSph d hd U R w s ζ).1) (eaMicroPush d hd U R w ζ) 0 := by
  have h0 := hasDerivAt_flowSph_scale d hd U hR hTR hw_supp hM0_bd hδM0 ζ (t := 0) (by simpa using hδ)
  convert h0 using 1
  simp only [zero_smul, add_zero]; unfold eaMicroPush
  split_ifs with h1 h2 h2
  · rfl
  · have hge : 1 / 4 ≤ ‖eaChart0Inv d hd (U.symm ζ.1)‖ := by
      by_contra hlt; exact h2 ⟨h1.1, lt_of_not_ge hlt⟩
    have hTu : T ≤ ‖R • eaChart0Inv d hd (U.symm ζ.1)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]; nlinarith
    rw [hw_supp _ hTu, map_zero]
  · exfalso; exact h1 ⟨h2.1, by linarith [h2.2]⟩
  · rfl

private lemma mul_div_succ_lt {A M : ℝ} (hA : 0 < A) (hM : 0 ≤ M) :
    A / (2 * (M + 1)) * M < A := by
  have hpos : 0 < M + 1 := by linarith
  have h1 : M / (M + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
  have h2 : A / (2 * (M + 1)) * M = (A / 2) * (M / (M + 1)) := by field_simp [hpos.ne']
  rw [h2]; nlinarith

private lemma pure_particle_sum_eq_zero {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x) (U : E d ≃ₗᵢ[ℝ] E d)
    {T M0 M1 : ℝ} (hTR : T ≤ R_scale d N / 16)
    {w : Ed d → Ed d} (hw : ContDiff ℝ 1 w) (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0)
    (hM0_bd : ∀ u : Ed d, ‖w u‖ ≤ M0) (hM1_bd : ∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ M1) :
    let R := R_scale d N
    let v := eaMicroPush d hd U R w
    let K_rad : ℝ → ℝ := fun r => -((d : ℝ) - 1) * r ^ (-((d : ℝ) - 1) - 1)
    let K : Sphere d → Sphere d → ℝ := fun ζ η =>
      if ζ = η then 0 else
        (K_rad (R * ‖ζ.1 - η.1‖) / (R * ‖ζ.1 - η.1‖)) *
          inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)
    ∑ i : Fin N, ∑ j : Fin N, K (x i) (x j) = 0 := by
  intro R v K_rad K
  have hR : 0 < R := R_scale_pos (by omega)
  have hM0_nn : 0 ≤ M0 := (norm_nonneg (w 0)).trans (hM0_bd 0)
  have hM1_nn : 0 ≤ M1 := (norm_nonneg (fderiv ℝ w 0)).trans (hM1_bd 0)
  let δ : ℝ := min ((R / 16) / (2 * (M0 + 1))) ((1 / 2) / (2 * (M1 + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδM0 : δ * M0 < R / 16 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hM0_nn).trans_lt (mul_div_succ_lt (by positivity) hM0_nn)
  have hδM1 : δ * M1 < 1 / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hM1_nn).trans_lt (mul_div_succ_lt (by norm_num) hM1_nn)
  let E_fun : ℝ → ℝ := fun t => newtonCost d N (fun i => flowSph d hd U R w t (x i))
  have hmin : IsLocalMin E_fun 0 := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hδ_pos)] with t ht
    have ht0 : |t| * M0 < R / 16 := by
      rcases eq_or_lt_of_le hM0_nn with rfl | hpos
      · rw [mul_zero]; positivity
      · exact (mul_lt_mul_of_pos_right ht hpos).trans hδM0
    have ht1 : |t| * M1 < 1 / 2 := by
      rcases eq_or_lt_of_le hM1_nn with rfl | hpos
      · rw [mul_zero]; norm_num
      · exact (mul_lt_mul_of_pos_right ht hpos).trans hδM1
    have hinj : Function.Injective (fun i => flowSph d hd U R w t (x i)) :=
      (flowSph_injective d hd U hR hTR hw hw_supp hM0_bd hM1_bd ht0 ht1).comp hx.1
    have h0 : E_fun 0 = newtonCost d N x := by
      dsimp [E_fun]; congr 1; funext i; exact flowSph_zero d hd U hR w (x i)
    rw [h0]; exact hx.2 _ hinj
  have hderiv_pair : ∀ i j : Fin N,
      HasDerivAt (fun t : ℝ => if i = j then (0 : ℝ) else
          ‖(flowSph d hd U R w t (x i)).1 - (flowSph d hd U R w t (x j)).1‖ ^ (-((d : ℝ) - 1)))
        (R ^ ((d : ℝ) - 1) * K (x i) (x j)) 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, K, mul_zero]; exact hasDerivAt_const 0 0
    · simp only [hij, ↓reduceIte]
      have hx_ne : x i ≠ x j := fun h => hij (hx.1 h)
      have hpos : 0 < R * ‖(x i).1 - (x j).1‖ :=
        mul_pos hR (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hx_ne (Subtype.ext h))))
      have hdi := hasDerivAt_flowSph_scale_zero d hd U hR hTR hδ_pos hw_supp hM0_bd hδM0 (x i)
      have hdj := hasDerivAt_flowSph_scale_zero d hd U hR hTR hδ_pos hw_supp hM0_bd hδM0 (x j)
      have hsub := hdi.fun_sub hdj
      have h0val : R • (flowSph d hd U R w 0 (x i)).1 - R • (flowSph d hd U R w 0 (x j)).1 =
          R • ((x i).1 - (x j).1) := by
        rw [flowSph_zero d hd U hR w (x i), flowSph_zero d hd U hR w (x j), smul_sub]
      have hsq : HasDerivAt (fun t : ℝ =>
            inner ℝ (R • (flowSph d hd U R w t (x i)).1 - R • (flowSph d hd U R w t (x j)).1)
              (R • (flowSph d hd U R w t (x i)).1 - R • (flowSph d hd U R w t (x j)).1))
          (2 * inner ℝ (R • ((x i).1 - (x j).1)) (v (x i) - v (x j))) 0 := by
        have h1 := hsub.inner ℝ hsub
        rw [h0val] at h1
        refine h1.congr_deriv ?_
        rw [real_inner_comm (v (x i) - v (x j))]; ring
      have hsq0 : inner ℝ (R • ((x i).1 - (x j).1)) (R • ((x i).1 - (x j).1)) =
          (R * ‖(x i).1 - (x j).1‖) ^ 2 := by
        rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      have hsq0_pos : 0 < inner ℝ (R • (flowSph d hd U R w 0 (x i)).1 -
          R • (flowSph d hd U R w 0 (x j)).1)
          (R • (flowSph d hd U R w 0 (x i)).1 - R • (flowSph d hd U R w 0 (x j)).1) := by
        rw [h0val, hsq0]; exact sq_pos_of_pos hpos
      have hrpow := (hsq.rpow_const (p := -((d : ℝ) - 1) / 2) (Or.inl hsq0_pos.ne')).const_mul
        (R ^ ((d : ℝ) - 1))
      have hfun_eq : (fun t : ℝ => ‖(flowSph d hd U R w t (x i)).1 - (flowSph d hd U R w t (x j)).1‖ ^
            (-((d : ℝ) - 1))) =
          fun t => R ^ ((d : ℝ) - 1) *
            (inner ℝ (R • (flowSph d hd U R w t (x i)).1 - R • (flowSph d hd U R w t (x j)).1)
              (R • (flowSph d hd U R w t (x i)).1 - R • (flowSph d hd U R w t (x j)).1)) ^
              (-((d : ℝ) - 1) / 2) := by
        funext t
        rw [real_inner_self_eq_norm_sq, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
          ← Real.rpow_natCast (R * _) 2, ← Real.rpow_mul (by positivity)]
        have hexp : ((2 : ℕ) : ℝ) * (-((d : ℝ) - 1) / 2) = -((d : ℝ) - 1) := by push_cast; ring
        rw [hexp, Real.mul_rpow hR.le (norm_nonneg _), ← mul_assoc, ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [hfun_eq]
      refine hrpow.congr_deriv ?_
      rw [h0val, hsq0]; simp only [K, K_rad, hx_ne, ↓reduceIte]
      have hpow_rew : ((R * ‖(x i).1 - (x j).1‖) ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1) =
          (R * ‖(x i).1 - (x j).1‖) ^ (-((d : ℝ) - 1) - 1) / (R * ‖(x i).1 - (x j).1‖) := by
        rw [← Real.rpow_natCast (R * _) 2, ← Real.rpow_mul hpos.le, ← Real.rpow_sub_one hpos.ne']
        congr 1; push_cast; ring
      rw [hpow_rew]; ring
  have hE_deriv : HasDerivAt E_fun (R ^ ((d : ℝ) - 1) * ∑ i : Fin N, ∑ j : Fin N, K (x i) (x j)) 0 := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hderiv_pair i j
    refine hsum.congr_deriv ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  exact (mul_eq_zero.mp (hmin.hasDerivAt_eq_zero hE_deriv)).resolve_left (Real.rpow_pos_of_pos hR _).ne'

/-! ### Section 3: Regularized Kernel `KEps`, Rotation Invariance, and Integration by Parts -/

private def gEps (d : ℕ) (ε : ℝ) (p : E d) : ℝ :=
  (‖p‖ ^ 2 + ε ^ 2) ^ (-((d : ℝ) - 1) / 2)

private def AEps (d : ℕ) (R : ℝ) (v : Sphere d → E d) (ε : ℝ) (ζ η : Sphere d) : ℝ :=
  -((d : ℝ) - 1) * ((R * ‖ζ.1 - η.1‖) ^ 2 + ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1) *
    inner ℝ (R • (ζ.1 - η.1)) (v ζ)

private def KEps (d : ℕ) (R : ℝ) (v : Sphere d → E d) (ε : ℝ) (ζ η : Sphere d) : ℝ :=
  -((d : ℝ) - 1) * ((R * ‖ζ.1 - η.1‖) ^ 2 + ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1) *
    inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)

private lemma KEps_eq_add_AEps (d : ℕ) (R : ℝ) (v : Sphere d → E d) (ε : ℝ) (ζ η : Sphere d) :
    KEps d R v ε ζ η = AEps d R v ε ζ η + AEps d R v ε η ζ := by
  unfold KEps AEps
  rw [norm_sub_rev η.1 ζ.1, inner_sub_right]
  have hrev : inner ℝ (R • (η.1 - ζ.1)) (v η) = -inner ℝ (R • (ζ.1 - η.1)) (v η) := by
    rw [show R • (η.1 - ζ.1) = -(R • (ζ.1 - η.1)) by rw [← smul_neg, neg_sub], inner_neg_left]
  rw [hrev]; ring

private lemma KEps_symm (d : ℕ) (R : ℝ) (v : Sphere d → E d) (ε : ℝ) (ζ η : Sphere d) :
    KEps d R v ε ζ η = KEps d R v ε η ζ := by
  rw [KEps_eq_add_AEps, KEps_eq_add_AEps, add_comm]

private lemma gEps_contDiff (d : ℕ) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ (⊤ : ℕ∞) (gEps d ε) := by
  have heq : gEps d ε = fun p => (inner ℝ p p + ε ^ 2) ^ (-((d : ℝ) - 1) / 2) := by
    funext p; dsimp [gEps]; rw [real_inner_self_eq_norm_sq]
  rw [heq]
  exact ((contDiff_id.inner ℝ contDiff_id).add contDiff_const).rpow_const_of_ne fun p => by
    rw [real_inner_self_eq_norm_sq]; exact (by positivity : 0 < ‖p‖ ^ 2 + ε ^ 2).ne'

private lemma hasFDerivAt_gEps (d : ℕ) {ε : ℝ} (hε : 0 < ε) (p : E d) :
    HasFDerivAt (gEps d ε)
      ((-((d : ℝ) - 1) * (‖p‖ ^ 2 + ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1)) • innerSL ℝ p) p := by
  have heq : gEps d ε = fun q => (inner ℝ q q + ε ^ 2) ^ (-((d : ℝ) - 1) / 2) := by
    funext q; dsimp [gEps]; rw [real_inner_self_eq_norm_sq]
  rw [heq]
  have hinner : HasFDerivAt (fun q : E d => inner ℝ q q) ((2 : ℝ) • innerSL ℝ p) p := by
    have h1 := (hasFDerivAt_id p).inner ℝ (hasFDerivAt_id p)
    have hder : (2 : ℝ) • innerSL ℝ p =
        (fderivInnerCLM ℝ (p, p)).comp
          ((ContinuousLinearMap.id ℝ (E d)).prod (ContinuousLinearMap.id ℝ (E d))) := by
      ext v
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply]
      rw [real_inner_comm v p]; ring
    rw [hder]; exact h1
  have hpos : 0 < inner ℝ p p + ε ^ 2 := by rw [real_inner_self_eq_norm_sq]; positivity
  have hrpow := (hinner.add_const (ε ^ 2)).rpow_const (p := -((d : ℝ) - 1) / 2) (Or.inl hpos.ne')
  convert hrpow using 1
  rw [real_inner_self_eq_norm_sq, smul_smul]; congr 1; ring

private lemma continuous_AEps {d : ℕ} {R ε : ℝ} (hε : 0 < ε) {v : Sphere d → E d} (hv : Continuous v) :
    Continuous (fun p : Sphere d × Sphere d => AEps d R v ε p.1 p.2) := by
  unfold AEps
  have hdiff : Continuous (fun p : Sphere d × Sphere d => (p.1.1 : E d) - p.2.1) :=
    (continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)
  have hpow : Continuous (fun p : Sphere d × Sphere d =>
      ((R * ‖p.1.1 - p.2.1‖) ^ 2 + ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1)) :=
    Continuous.rpow_const (((continuous_const.mul hdiff.norm).pow 2).add continuous_const) fun _ =>
      Or.inl (by positivity)
  have hRdiff : Continuous (fun p : Sphere d × Sphere d => R • (p.1.1 - p.2.1)) :=
    (continuous_const_smul R).comp hdiff
  exact (continuous_const.mul hpow).mul (hRdiff.inner (hv.comp continuous_fst))

private lemma continuous_AEps_left {d : ℕ} {R ε : ℝ} (hε : 0 < ε) {v : Sphere d → E d}
    (hv : Continuous v) (η : Sphere d) : Continuous (fun ζ : Sphere d => AEps d R v ε ζ η) := by
  unfold AEps
  have hdiff : Continuous (fun ζ : Sphere d => ζ.1 - η.1) := continuous_subtype_val.sub continuous_const
  have hpow : Continuous (fun ζ : Sphere d =>
      ((R * ‖ζ.1 - η.1‖) ^ 2 + ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1)) :=
    Continuous.rpow_const (((continuous_const.mul hdiff.norm).pow 2).add continuous_const) fun _ =>
      Or.inl (by positivity)
  exact (continuous_const.mul hpow).mul (((continuous_const_smul R).comp hdiff).inner hv)

private lemma continuous_AEps_right {d : ℕ} {R ε : ℝ} (hε : 0 < ε) {v : Sphere d → E d}
    (ζ : Sphere d) : Continuous (fun η : Sphere d => AEps d R v ε ζ η) := by
  unfold AEps
  have hdiff : Continuous (fun η : Sphere d => ζ.1 - η.1) := continuous_const.sub continuous_subtype_val
  have hpow : Continuous (fun η : Sphere d =>
      ((R * ‖ζ.1 - η.1‖) ^ 2 + ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1)) :=
    Continuous.rpow_const (((continuous_const.mul hdiff.norm).pow 2).add continuous_const) fun _ =>
      Or.inl (by positivity)
  exact (continuous_const.mul hpow).mul (((continuous_const_smul R).comp hdiff).inner continuous_const)

private lemma integral_gEps_sphere_const (d : ℕ) (R : ℝ) {ε : ℝ} (y₁ y₂ : Sphere d) :
    ∫ η : Sphere d, gEps d ε (R • y₁.1 - R • η.1) ∂(σ d) =
      ∫ η : Sphere d, gEps d ε (R • y₂.1 - R • η.1) ∂(σ d) := by
  obtain ⟨Q, hQ⟩ := exists_isometry_map y₁ y₂
  have hmp := measurePreserving_restrictSphere Q
  rw [← hmp.integral_comp (restrictSphere Q).measurableEmbedding
    (fun η : Sphere d => gEps d ε (R • y₂.1 - R • η.1))]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  change gEps d ε (R • y₁.1 - R • η.1) = gEps d ε (R • y₂.1 - R • Q η.1)
  have hnorm : ‖R • y₂.1 - R • Q η.1‖ = ‖R • y₁.1 - R • η.1‖ := by
    rw [← hQ, ← map_smul, ← map_smul, ← map_sub, Q.norm_map]
  simp only [gEps, hnorm]

private lemma gEps_deriv_norm_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (p u : E d) :
    |-((d : ℝ) - 1) * (‖p‖ ^ 2 + ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1) * inner ℝ p u| ≤
      ((d : ℝ) - 1) * (ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1 / 2) * ‖u‖ := by
  have hp_sq : 0 < ‖p‖ ^ 2 + ε ^ 2 := by positivity
  have hd1_nn : 0 ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hnorm_p : ‖p‖ ≤ (‖p‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) :=
    calc ‖p‖ = Real.sqrt (‖p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg p)).symm
      _ ≤ Real.sqrt (‖p‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      _ = (‖p‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hpow_le : (‖p‖ ^ 2 + ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1) * ‖p‖ ≤
      (ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1 / 2) := by
    calc (‖p‖ ^ 2 + ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1) * ‖p‖
        ≤ (‖p‖ ^ 2 + ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1) * (‖p‖ ^ 2 + ε ^ 2) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hnorm_p (Real.rpow_nonneg hp_sq.le _)
      _ = (‖p‖ ^ 2 + ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1 / 2) := by
          rw [← Real.rpow_add hp_sq]; congr 1; ring
      _ ≤ (ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1 / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) (by linarith [sq_nonneg ‖p‖]) (by linarith)
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hd1_nn, abs_of_pos (Real.rpow_pos_of_pos hp_sq _)]
  calc ((d : ℝ) - 1) * (‖p‖ ^ 2 + ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1) * |inner ℝ p u|
      ≤ ((d : ℝ) - 1) * (‖p‖ ^ 2 + ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1) * (‖p‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm p u) (by positivity)
    _ = ((d : ℝ) - 1) * ((‖p‖ ^ 2 + ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1) * ‖p‖) * ‖u‖ := by ring
    _ ≤ ((d : ℝ) - 1) * (ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1 / 2) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hd1_nn) (norm_nonneg u)

private lemma integral_AEps_eq_zero (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {R T M0 ε : ℝ} (hR : 0 < R) (hTR : T ≤ R / 16) (hε : 0 < ε)
    {w : Ed d → Ed d} (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0)
    (hM0_bd : ∀ u : Ed d, ‖w u‖ ≤ M0) (ζ : Sphere d) :
    ∫ η : Sphere d, AEps d R (eaMicroPush d hd U R w) ε ζ η ∂(σ d) = 0 := by
  obtain ⟨C1, hC1_pos, hC1⟩ := eaUnit_iteratedFDeriv_bound d hd 1
  have hM0_nn : 0 ≤ M0 := (norm_nonneg (w 0)).trans (hM0_bd 0)
  let δ : ℝ := (R / 16) / (2 * (M0 + 1))
  have hδ_pos : 0 < δ := by positivity
  have hδM0 : δ * M0 < R / 16 := mul_div_succ_lt (by positivity) hM0_nn
  let u0 : Ed d := R • eaChart0Inv d hd (U.symm ζ.1)
  let dvec : ℝ → E d := fun t =>
    if 0 < (U.symm ζ.1).ofLp 0 ∧ ‖eaChart0Inv d hd (U.symm ζ.1)‖ < 1 / 4 then
      fderiv ℝ (eaMicro d hd U R) (u0 + t • w u0) (w u0)
    else 0
  let F : ℝ → Sphere d → ℝ := fun t η => gEps d ε (R • (flowSph d hd U R w t ζ).1 - R • η.1)
  let F' : ℝ → Sphere d → ℝ := fun t η =>
    -((d : ℝ) - 1) * (‖R • (flowSph d hd U R w t ζ).1 - R • η.1‖ ^ 2 + ε ^ 2) ^
      (-((d : ℝ) - 1) / 2 - 1) *
      inner ℝ (R • (flowSph d hd U R w t ζ).1 - R • η.1) (dvec t)
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (σ d) :=
    Eventually.of_forall fun t =>
      ((gEps_contDiff d hε).continuous.comp
        (continuous_const.sub ((continuous_const_smul R).comp continuous_subtype_val))).aestronglyMeasurable
  have hF_int : Integrable (F 0) (σ d) :=
    ((gEps_contDiff d hε).continuous.comp
      (continuous_const.sub ((continuous_const_smul R).comp continuous_subtype_val))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable (F' 0) (σ d) := by
    have hsub_c : Continuous (fun η : Sphere d => R • (flowSph d hd U R w 0 ζ).1 - R • η.1) :=
      continuous_const.sub ((continuous_const_smul R).comp continuous_subtype_val)
    have hpow_c : Continuous (fun η : Sphere d =>
        (‖R • (flowSph d hd U R w 0 ζ).1 - R • η.1‖ ^ 2 + ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1)) :=
      Continuous.rpow_const ((hsub_c.norm.pow 2).add continuous_const) fun _ => Or.inl (by positivity)
    exact ((continuous_const.mul hpow_c).mul (hsub_c.inner continuous_const)).aestronglyMeasurable
  have hdvec_bd : ∀ t ∈ Metric.ball (0 : ℝ) (δ / 2), ‖dvec t‖ ≤ C1 * M0 := by
    intro t ht
    have ht_lt : |t| < δ := by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; linarith
    dsimp only [dvec]
    split_ifs with hQ
    · have hst : |t| * M0 < R / 16 := by
        rcases eq_or_lt_of_le hM0_nn with rfl | hpos
        · rw [mul_zero]; positivity
        · exact (mul_lt_mul_of_pos_right ht_lt hpos).trans hδM0
      have hv' := flowSph_step_norm_lt hR hTR hw_supp hM0_bd hst hQ.2
      have hlt34 : ‖u0 + t • w u0‖ < 3 / 4 * R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at hv'
        have h1 := mul_lt_mul_of_pos_left hv' hR
        rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at h1; linarith
      rw [fderiv_eaMicro_eq_eaUnit d hd U hR hlt34]
      have hmem : R⁻¹ • (u0 + t • w u0) ∈ Metric.closedBall (0 : Ed d) (1 / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hv'.le.trans (by norm_num)
      have h1 : ‖fderiv ℝ (eaUnit d hd U) (R⁻¹ • (u0 + t • w u0))‖ ≤ C1 := by
        simpa [norm_iteratedFDeriv_one] using hC1 U _ hmem
      exact ((fderiv ℝ (eaUnit d hd U) _).le_opNorm _).trans
        (mul_le_mul h1 (hM0_bd _) (norm_nonneg _) hC1_pos.le)
    · rw [norm_zero]; positivity
  let B_dom : ℝ := ((d : ℝ) - 1) * (ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1 / 2) * (C1 * M0)
  have hbound : ∀ᵐ η ∂(σ d), ∀ t ∈ Metric.ball (0 : ℝ) (δ / 2), ‖F' t η‖ ≤ B_dom :=
    Eventually.of_forall fun η t ht => by
      rw [Real.norm_eq_abs]
      refine (gEps_deriv_norm_le hd hε _ (dvec t)).trans ?_
      have hd1 : 0 ≤ (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      exact mul_le_mul_of_nonneg_left (hdvec_bd t ht)
        (mul_nonneg hd1 (Real.rpow_nonneg (sq_nonneg ε) _))
  have hdiff : ∀ᵐ η ∂(σ d), ∀ t ∈ Metric.ball (0 : ℝ) (δ / 2), HasDerivAt (F · η) (F' t η) t :=
    Eventually.of_forall fun η t ht => by
      have ht_lt : |t| < δ := by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; linarith
      have hfl := (hasDerivAt_flowSph_scale d hd U hR hTR hw_supp hM0_bd hδM0 ζ ht_lt).sub_const (R • η.1)
      have hcomp := (hasFDerivAt_gEps d hε (R • (flowSph d hd U R w t ζ).1 - R • η.1)).comp_hasDerivAt t hfl
      refine hcomp.congr_deriv ?_
      dsimp only [F', dvec, u0]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ_pos)) hF_meas hF_int hF'_meas
    hbound (integrable_const B_dom) hdiff).2
  have hconst : (fun t : ℝ => ∫ η : Sphere d, F t η ∂(σ d)) =
      fun _ => ∫ η : Sphere d, gEps d ε (R • ζ.1 - R • η.1) ∂(σ d) :=
    funext fun t => integral_gEps_sphere_const d R (flowSph d hd U R w t ζ) ζ
  have h0_deriv : HasDerivAt (fun t : ℝ => ∫ η : Sphere d, F t η ∂(σ d)) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 _
  rw [← hmain.unique h0_deriv]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  dsimp only [AEps, F']
  rw [flowSph_zero d hd U hR w ζ, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hd0 : dvec 0 = eaMicroPush d hd U R w ζ := by
    dsimp only [dvec, u0]; simp only [zero_smul, add_zero]; unfold eaMicroPush
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 ⟨h1.1, by linarith [h1.2]⟩
    · have hge : 1 / 4 ≤ ‖eaChart0Inv d hd (U.symm ζ.1)‖ := by
        by_contra hlt; exact h1 ⟨h2.1, lt_of_not_ge hlt⟩
      have hTu : T ≤ ‖R • eaChart0Inv d hd (U.symm ζ.1)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]; nlinarith
      rw [hw_supp _ hTu, map_zero]
    · rfl
  rw [hd0]

private lemma double_integral_KEps_eq_zero (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {R T M0 ε : ℝ} (hR : 0 < R) (hTR : T ≤ R / 16) (hε : 0 < ε)
    {w : Ed d → Ed d} (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0)
    (hM0_bd : ∀ u : Ed d, ‖w u‖ ≤ M0) (hv_cont : Continuous (eaMicroPush d hd U R w)) :
    ∫ ζ : Sphere d, ∫ η : Sphere d, KEps d R (eaMicroPush d hd U R w) ε ζ η ∂(σ d) ∂(σ d) = 0 := by
  have hA_cont := continuous_AEps (R := R) hε hv_cont
  have hA_int1 : ∀ ζ : Sphere d, Integrable (fun η => AEps d R (eaMicroPush d hd U R w) ε ζ η) (σ d) :=
    fun ζ => (hA_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hA_int2 : ∀ ζ : Sphere d, Integrable (fun η => AEps d R (eaMicroPush d hd U R w) ε η ζ) (σ d) :=
    fun ζ => (hA_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : ∀ ζ : Sphere d,
      ∫ η : Sphere d, KEps d R (eaMicroPush d hd U R w) ε ζ η ∂(σ d) =
        ∫ η : Sphere d, AEps d R (eaMicroPush d hd U R w) ε η ζ ∂(σ d) := fun ζ => by
    simp_rw [KEps_eq_add_AEps]
    rw [integral_add (hA_int1 ζ) (hA_int2 ζ),
      integral_AEps_eq_zero d hd U hR hTR hε hw_supp hM0_bd ζ, zero_add]
  simp_rw [hsplit]
  have hprod_int : Integrable (fun p : Sphere d × Sphere d =>
      AEps d R (eaMicroPush d hd U R w) ε p.2 p.1) ((σ d).prod (σ d)) :=
    (hA_cont.comp continuous_swap).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap hprod_int]
  simp_rw [integral_AEps_eq_zero d hd U hR hTR hε hw_supp hM0_bd]
  simp

private lemma chart_img_measurableSet (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ} (hR : 0 < R)
    {S : Set (Ed d)} (hSm : MeasurableSet S) (hS : S ⊆ Metric.ball 0 (R / 2)) :
    MeasurableSet ((Subtype.val : Sphere d → E d) ⁻¹'
      (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' S))) := by
  let S' : Set (Ed d) := (fun u : Ed d => R⁻¹ • u) '' S
  have hS'_eq : S' = (fun v : Ed d => R • v) ⁻¹' S := by
    ext v; simp only [S', mem_image, mem_preimage]
    exact ⟨fun ⟨u, hu, heq⟩ => by rw [← heq, smul_inv_smul₀ hR.ne']; exact hu,
           fun hv => ⟨R • v, hv, inv_smul_smul₀ hR.ne' v⟩⟩
  have hS'_m : MeasurableSet S' := by rw [hS'_eq]; exact hSm.preimage (continuous_const_smul R).measurable
  have hS'_sub : S' ⊆ Metric.ball 0 (1 / 2) := by
    rintro _ ⟨u, hu, rfl⟩
    have hu' : ‖u‖ < R / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hS hu
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have h1 : R⁻¹ * (R / 2) = 1 / 2 := by field_simp [hR.ne']
    calc R⁻¹ * ‖u‖ < R⁻¹ * (R / 2) := mul_lt_mul_of_pos_left hu' (inv_pos.mpr hR)
      _ = 1 / 2 := h1
  have hpre : (Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' S') =
      (restrictSphere U).symm ⁻¹' ((Subtype.val : Sphere d → E d) ⁻¹' (eaChart0 d hd '' S')) := by
    ext y; change y.1 ∈ eaUnit d hd U '' S' ↔ U.symm y.1 ∈ eaChart0 d hd '' S'
    simp only [eaUnit, mem_image]
    exact ⟨fun ⟨z, hz, heq⟩ => ⟨z, hz, by rw [← heq, U.symm_apply_apply]⟩,
           fun ⟨z, hz, heq⟩ => ⟨z, hz, by rw [heq, U.apply_symm_apply]⟩⟩
  rw [hpre]
  exact (eaChart0_sphere_preimage_measurableSet d hd hS'_m hS'_sub).preimage
    (restrictSphere U).symm.continuous.measurable

private lemma exists_smooth_cutoff_Uflat {d N : ℕ} (hd : 2 ≤ d)
    (x : Fin N → Sphere d) (U : E d ≃ₗᵢ[ℝ] E d) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ f_cut : Ed d → ℝ, ContDiff ℝ 1 f_cut ∧
      ∀ u ∈ Metric.ball (0 : Ed d) (R / 8),
        f_cut u = ∑ j : Fin N, gEps d ε (eaMicro d hd U R u - R • (x j).1) := by
  let χ : Ed d → ℝ := fun u =>
    1 - Real.smoothTransition ((inner ℝ u u - (R / 8) ^ 2) / ((R / 4) ^ 2 - (R / 8) ^ 2))
  have hχ_s : ContDiff ℝ (⊤ : ℕ∞) χ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_id.inner ℝ contDiff_id).sub contDiff_const).div_const _))
  have hD_pos : 0 < (R / 4) ^ 2 - (R / 8) ^ 2 := by nlinarith
  have hχ_one : ∀ u : Ed d, ‖u‖ ≤ R / 8 → χ u = 1 := fun u hu => by
    dsimp [χ]; rw [real_inner_self_eq_norm_sq,
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg u]) hD_pos.le),
      sub_zero]
  have hχ_zero : ∀ u : Ed d, R / 4 ≤ ‖u‖ → χ u = 0 := fun u hu => by
    dsimp [χ]; rw [real_inner_self_eq_norm_sq,
      Real.smoothTransition.one_of_one_le ((one_le_div hD_pos).mpr (by nlinarith [norm_nonneg u])),
      sub_self]
  let U_flat : Ed d → ℝ := fun u => ∑ j : Fin N, gEps d ε (eaMicro d hd U R u - R • (x j).1)
  let f_cut : Ed d → ℝ := (Metric.ball (0 : Ed d) (R / 2)).indicator (fun u => χ u * U_flat u)
  have hU_cd : ContDiffOn ℝ 1 U_flat (Metric.ball 0 (3 / 4 * R)) :=
    ContDiffOn.sum fun j _ =>
      ((gEps_contDiff d hε).of_le (by simp)).comp_contDiffOn
        (((eaMicro_contDiffOn d hd U hR).of_le (by simp)).sub contDiffOn_const)
  refine ⟨f_cut, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]; intro u
    by_cases hu : ‖u‖ < 3 / 8 * R
    · have hev : f_cut =ᶠ[𝓝 u] fun z => χ z * U_flat z := by
        filter_upwards [Metric.isOpen_ball.mem_nhds
          (show u ∈ Metric.ball (0 : Ed d) (R / 2) by rw [Metric.mem_ball, dist_zero_right]; linarith)]
          with z hz; exact Set.indicator_of_mem hz _
      exact ((hχ_s.of_le (by simp)).contDiffAt.mul
        (hU_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
          (by rw [Metric.mem_ball, dist_zero_right]; linarith)))).congr_of_eventuallyEq hev
    · have hev : f_cut =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show R / 4 < ‖u‖ by linarith [le_of_not_gt hu])] with z hz
        dsimp only [f_cut]
        by_cases hzb : z ∈ Metric.ball (0 : Ed d) (R / 2)
        · rw [Set.indicator_of_mem hzb, hχ_zero z hz.le, zero_mul]
        · exact Set.indicator_of_notMem hzb _
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro u hu
    have hu' : ‖u‖ < R / 8 := by simpa [Metric.mem_ball, dist_zero_right] using hu
    dsimp [f_cut]
    rw [Set.indicator_of_mem (by rw [Metric.mem_ball, dist_zero_right]; linarith),
      hχ_one u hu'.le, one_mul]

private lemma integral_mul_eucDiv_eq_neg_fderiv {d : ℕ} (hd : 2 ≤ d) {T : ℝ}
    {w : Ed d → Ed d} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0)
    {f_cut : Ed d → ℝ} (hf_cd : ContDiff ℝ 1 f_cut) :
    ∫ u : Ed d, f_cut u * eucDiv d w u ∂volume =
      -(∫ u : Ed d, fderiv ℝ f_cut u (w u) ∂volume) := by
  have hwcs : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Ed d) T) fun u hu => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; exact hu (hw_supp u (le_of_not_ge hgt))
  have hibp := integral_mul_eucDiv d (by omega) (hw.of_le (by simp)) hwcs hf_cd
  have hsum_fderiv : ∑ i : Fin d, ∫ u : Ed d,
      fderiv ℝ f_cut u (EuclideanSpace.single i 1) * (w u).ofLp i ∂volume =
      ∫ u : Ed d, fderiv ℝ f_cut u (w u) ∂volume := by
    have hint_i : ∀ i : Fin d, Integrable (fun u : Ed d =>
        fderiv ℝ f_cut u (EuclideanSpace.single i 1) * (w u).ofLp i) volume := fun i =>
      (((hf_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        ((EuclideanSpace.proj i).continuous.comp hw.continuous)).integrable_of_hasCompactSupport
        ((hwcs.comp_left (g := EuclideanSpace.proj i) (map_zero _)).mul_left)
    rw [← integral_finsetSum Finset.univ fun i _ => hint_i i]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hw_exp : w u = ∑ i : Fin d, (w u).ofLp i • EuclideanSpace.single i 1 := by
      ext j
      change (w u).ofLp j = (EuclideanSpace.proj j) (∑ i : Fin d, (w u).ofLp i • EuclideanSpace.single i 1)
      rw [map_sum, Finset.sum_eq_single j]
      · simp [EuclideanSpace.single]
      · intro i _ hi; simp [EuclideanSpace.single, hi]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    dsimp only
    conv_rhs => rw [hw_exp, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rwa [hsum_fderiv] at hibp

private lemma cross_pullback_AEps {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (x : Fin N → Sphere d) (U : E d ≃ₗᵢ[ℝ] E d)
    {T ε : ℝ} (hTR : T ≤ R_scale d N / 16) (hε : 0 < ε)
    {v : Sphere d → E d} (hv_cont : Continuous v)
    (hv_zero : ∀ ζ : Sphere d,
      ζ ∉ (fun u : Ed d => eaUnitSphere d hd U ((R_scale d N)⁻¹ • u)) '' Metric.ball 0 T → v ζ = 0) :
    (N : ℝ) * ∫ ζ : Sphere d, (∑ j : Fin N, AEps d (R_scale d N) v ε ζ (x j)) ∂(σ d) =
      ρ_sph d * ∫ u in Metric.ball (0 : Ed d) T,
        (∑ j : Fin N, AEps d (R_scale d N) v ε (eaUnitSphere d hd U ((R_scale d N)⁻¹ • u)) (x j)) ∂volume := by
  let R := R_scale d N
  have hR : 0 < R := R_scale_pos (by omega)
  have hA_l : ∀ j : Fin N, Continuous (fun ζ : Sphere d => AEps d R v ε ζ (x j)) :=
    fun j => continuous_AEps_left hε hv_cont (x j)
  let S : Set (Ed d) := Metric.ball 0 T
  have hS_m : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hS_sub : S ⊆ Metric.ball 0 (R / 2) := Metric.ball_subset_ball (by linarith)
  let A_sph : Set (Sphere d) :=
    (Subtype.val : Sphere d → E d) ⁻¹' (eaUnit d hd U '' ((fun u : Ed d => R⁻¹ • u) '' S))
  have hA_meas : MeasurableSet A_sph := chart_img_measurableSet d hd U hR hS_m hS_sub
  have hA_eq_img : A_sph = (fun u : Ed d => eaUnitSphere d hd U (R⁻¹ • u)) '' S := by
    ext ζ; simp only [A_sph, mem_preimage, mem_image]
    constructor
    · rintro ⟨_, ⟨u, huS, rfl⟩, hζ⟩
      have hu_lt : ‖u‖ < T := by simpa [S, Metric.mem_ball, dist_zero_right] using huS
      refine ⟨u, huS, Subtype.ext ?_⟩
      rw [eaUnitSphere_val_of_le d hd U (inv_smul_norm_le_half hR (by linarith)), hζ]
    · rintro ⟨u, huS, rfl⟩
      have hu_lt : ‖u‖ < T := by simpa [S, Metric.mem_ball, dist_zero_right] using huS
      exact ⟨R⁻¹ • u, ⟨u, huS, rfl⟩, (eaUnitSphere_val_of_le d hd U (inv_smul_norm_le_half hR (by linarith))).symm⟩
  let Phi_amb : E d → ℝ := fun y =>
    if hy : ‖y‖ = 1 then ∑ j : Fin N, AEps d R v ε ⟨y, by simpa [Sphere] using hy⟩ (x j) else 0
  have hPhi_on_sph : ∀ ζ : Sphere d, Phi_amb ζ.1 = ∑ j : Fin N, AEps d R v ε ζ (x j) := fun ζ => by
    dsimp [Phi_amb]
    split_ifs with h
    · rfl
    · exact (h (norm_sphere_val ζ)).elim
  have hrest : ∫ ζ : Sphere d, (∑ j : Fin N, AEps d R v ε ζ (x j)) ∂(σ d) =
      ∫ ζ in A_sph, Phi_amb ζ.1 ∂(σ d) := by
    rw [← integral_indicator hA_meas]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    by_cases hζ : ζ ∈ A_sph
    · rw [Set.indicator_of_mem hζ, hPhi_on_sph]
    · rw [Set.indicator_of_notMem hζ]
      rw [hA_eq_img] at hζ
      have hv0 : v ζ = 0 := hv_zero ζ hζ
      exact Finset.sum_eq_zero fun j _ => by simp [AEps, hv0]
  rw [hrest]
  have hmeas_Phi : AEStronglyMeasurable (fun ζ : Sphere d => Phi_amb ζ.1) ((σ d).restrict A_sph) :=
    ((continuous_finsetSum Finset.univ fun j _ => hA_l j).congr fun ζ =>
      (hPhi_on_sph ζ).symm).aestronglyMeasurable
  rw [← integral_eaMicro_eq_sigma d N hd (by omega) U hS_m hS_sub (f := Phi_amb) hmeas_Phi]
  congr 1
  refine setIntegral_congr_fun hS_m fun u hu => ?_
  have hu_lt : ‖u‖ < T := by simpa [S, Metric.mem_ball, dist_zero_right] using hu
  have hsph_val : (eaUnitSphere d hd U (R⁻¹ • u)).1 = eaUnit d hd U (R⁻¹ • u) :=
    eaUnitSphere_val_of_le d hd U (inv_smul_norm_le_half hR (by linarith))
  rw [← hsph_val, hPhi_on_sph]

private lemma fderiv_f_cut_eq_ind_AEps {d N : ℕ} (hd : 2 ≤ d)
    (x : Fin N → Sphere d) (U : E d ≃ₗᵢ[ℝ] E d)
    {R T ε : ℝ} (hR : 0 < R) (hTR : T ≤ R / 16) (hε : 0 < ε)
    {w : Ed d → Ed d} (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0)
    {f_cut : Ed d → ℝ}
    (hf_eq_ball : ∀ u ∈ Metric.ball (0 : Ed d) (R / 8),
      f_cut u = ∑ j : Fin N, gEps d ε (eaMicro d hd U R u - R • (x j).1)) (u : Ed d) :
    fderiv ℝ f_cut u (w u) = (Metric.ball (0 : Ed d) T).indicator
      (fun u => ∑ j : Fin N, AEps d R (eaMicroPush d hd U R w) ε (eaUnitSphere d hd U (R⁻¹ • u)) (x j)) u := by
  by_cases hu : u ∈ Metric.ball (0 : Ed d) T
  · rw [Set.indicator_of_mem hu]
    have hu_lt : ‖u‖ < T := by simpa [Metric.mem_ball, dist_zero_right] using hu
    let U_flat : Ed d → ℝ := fun z => ∑ j : Fin N, gEps d ε (eaMicro d hd U R z - R • (x j).1)
    have hev : f_cut =ᶠ[𝓝 u] U_flat := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (show u ∈ Metric.ball (0 : Ed d) (R / 8) by rw [Metric.mem_ball, dist_zero_right]; linarith)]
        with z hz; exact hf_eq_ball z hz
    rw [hev.fderiv_eq]
    have hda_m : DifferentiableAt ℝ (eaMicro d hd U R) u :=
      ((eaMicro_contDiffOn d hd U hR).differentiableOn (by simp) u
        (by rw [Metric.mem_ball, dist_zero_right]; linarith)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))
    have hfj : ∀ j : Fin N, HasFDerivAt (fun z : Ed d => gEps d ε (eaMicro d hd U R z - R • (x j).1))
        (((-((d : ℝ) - 1) * (‖eaMicro d hd U R u - R • (x j).1‖ ^ 2 + ε ^ 2) ^
          (-((d : ℝ) - 1) / 2 - 1)) • innerSL ℝ (eaMicro d hd U R u - R • (x j).1)).comp
            (fderiv ℝ (eaMicro d hd U R) u)) u := fun j => by
      have h := (hasFDerivAt_gEps d hε (eaMicro d hd U R u - R • (x j).1)).comp u
        (hda_m.hasFDerivAt.sub_const (R • (x j).1))
      exact h
    have hfd_U : HasFDerivAt U_flat
        (∑ j : Fin N, ((-((d : ℝ) - 1) * (‖eaMicro d hd U R u - R • (x j).1‖ ^ 2 + ε ^ 2) ^
          (-((d : ℝ) - 1) / 2 - 1)) • innerSL ℝ (eaMicro d hd U R u - R • (x j).1)).comp
            (fderiv ℝ (eaMicro d hd U R) u)) u :=
      HasFDerivAt.fun_sum fun j _ => hfj j
    rw [hfd_U.fderiv]
    have hsph_val : (eaUnitSphere d hd U (R⁻¹ • u)).1 = eaUnit d hd U (R⁻¹ • u) :=
      eaUnitSphere_val_of_le d hd U (inv_smul_norm_le_half hR (by linarith))
    simp only [sum_apply, ContinuousLinearMap.comp_apply,
      smul_apply, innerSL_apply_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [AEps]
    rw [eaMicroPush_eq_fderiv d hd U hR w (by linarith : ‖u‖ < R / 4), hsph_val]
    have hdiff_eq : eaMicro d hd U R u - R • (x j).1 = R • (eaUnit d hd U (R⁻¹ • u) - (x j).1) := by
      unfold eaMicro; rw [smul_sub]
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  · rw [Set.indicator_of_notMem hu,
      hw_supp u (by simpa [Metric.mem_ball, dist_zero_right] using hu), map_zero]

private lemma integral_Uflat_sub_const_eq {d N : ℕ} (hd : 2 ≤ d)
    (x : Fin N → Sphere d) (U : E d ≃ₗᵢ[ℝ] E d)
    {R T ε : ℝ} (hR : 0 < R) (hTR : T ≤ R / 16)
    {w : Ed d → Ed d} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0)
    {f_cut : Ed d → ℝ} (hf_cd : ContDiff ℝ 1 f_cut)
    (hf_eq_ball : ∀ u ∈ Metric.ball (0 : Ed d) (R / 8),
      f_cut u = ∑ j : Fin N, gEps d ε (eaMicro d hd U R u - R • (x j).1)) :
    ∫ u : Ed d, ((∑ j : Fin N, gEps d ε (eaMicro d hd U R u - R • (x j).1)) -
        R ^ (-((d : ℝ) - 1)) * (N : ℝ)) * eucDiv d w u ∂volume =
      ∫ u : Ed d, f_cut u * eucDiv d w u ∂volume := by
  have hwcs : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Ed d) T) fun u hu => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; exact hu (hw_supp u (le_of_not_ge hgt))
  have hcont_div : Continuous (eucDiv d w) :=
    continuous_finsetSum Finset.univ fun i _ =>
      (EuclideanSpace.proj i).continuous.comp
        ((hw.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hcs_div : HasCompactSupport (eucDiv d w) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Ed d) T) fun u hu => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; exact hu (eucDiv_eq_zero_of_gt hw_supp (lt_of_not_ge hgt))
  have hint1 : Integrable (fun u : Ed d => f_cut u * eucDiv d w u) volume :=
    (hf_cd.continuous.mul hcont_div).integrable_of_hasCompactSupport hcs_div.mul_left
  have hint2 : Integrable (fun u : Ed d => (R ^ (-((d : ℝ) - 1)) * (N : ℝ)) * eucDiv d w u) volume :=
    (hcont_div.integrable_of_hasCompactSupport hcs_div).const_mul _
  have hrew : (fun u : Ed d => ((∑ j : Fin N, gEps d ε (eaMicro d hd U R u - R • (x j).1)) -
        R ^ (-((d : ℝ) - 1)) * (N : ℝ)) * eucDiv d w u) =
      fun u => f_cut u * eucDiv d w u - (R ^ (-((d : ℝ) - 1)) * (N : ℝ)) * eucDiv d w u := by
    funext u; rw [sub_mul]
    by_cases hu : ‖u‖ ≤ T
    · rw [hf_eq_ball u (by rw [Metric.mem_ball, dist_zero_right]; linarith)]
    · simp only [eucDiv_eq_zero_of_gt hw_supp (lt_of_not_ge hu), mul_zero]
  rw [hrew, integral_sub hint1 hint2, integral_const_mul,
    integral_eucDiv_eq_zero d (by omega) (hw.of_le (by simp)) hwcs, mul_zero, sub_zero]

private lemma cross_reduce_KEps_to_AEps {d N : ℕ} {R ε : ℝ} (hε : 0 < ε)
    (x : Fin N → Sphere d) {v : Sphere d → E d} (hv_cont : Continuous v)
    (hAEps0 : ∀ ζ : Sphere d, ∫ η : Sphere d, AEps d R v ε ζ η ∂(σ d) = 0) :
    (-(N : ℝ)) * (∑ i : Fin N, ∫ η : Sphere d, KEps d R v ε (x i) η ∂(σ d)) -
      (N : ℝ) * (∑ j : Fin N, ∫ ζ : Sphere d, KEps d R v ε ζ (x j) ∂(σ d)) =
      -2 * ((N : ℝ) * ∫ ζ : Sphere d, (∑ j : Fin N, AEps d R v ε ζ (x j)) ∂(σ d)) := by
  have hA_l : ∀ j : Fin N, Continuous (fun ζ : Sphere d => AEps d R v ε ζ (x j)) :=
    fun j => continuous_AEps_left hε hv_cont (x j)
  have hA_r : ∀ j : Fin N, Continuous (fun ζ : Sphere d => AEps d R v ε (x j) ζ) :=
    fun j => continuous_AEps_right hε (x j)
  have hsymm_sum : (∑ i : Fin N, ∫ η : Sphere d, KEps d R v ε (x i) η ∂(σ d)) =
      ∑ j : Fin N, ∫ ζ : Sphere d, KEps d R v ε ζ (x j) ∂(σ d) :=
    Finset.sum_congr rfl fun j _ => integral_congr_ae (Eventually.of_forall fun ζ => KEps_symm d R v ε (x j) ζ)
  have hreduce : ∀ j : Fin N,
      ∫ ζ : Sphere d, KEps d R v ε ζ (x j) ∂(σ d) =
        ∫ ζ : Sphere d, AEps d R v ε ζ (x j) ∂(σ d) := fun j => by
    simp_rw [KEps_eq_add_AEps]
    rw [integral_add ((hA_l j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hA_r j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      hAEps0 (x j), add_zero]
  rw [hsymm_sum]; simp_rw [hreduce]
  rw [← integral_finsetSum Finset.univ fun j _ =>
    (hA_l j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  ring

private lemma cross_integral_KEps_eq {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (x : Fin N → Sphere d) (U : E d ≃ₗᵢ[ℝ] E d)
    {T M0 ε : ℝ} (hT : 0 < T) (hTR : T ≤ R_scale d N / 16) (hε : 0 < ε)
    {w : Ed d → Ed d} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0) (hM0_bd : ∀ u : Ed d, ‖w u‖ ≤ M0)
    (hv_cont : Continuous (eaMicroPush d hd U (R_scale d N) w)) :
    (-(N : ℝ)) * (∑ i : Fin N, ∫ η : Sphere d, KEps d (R_scale d N) (eaMicroPush d hd U (R_scale d N) w) ε (x i) η ∂(σ d)) -
      (N : ℝ) * (∑ j : Fin N, ∫ ζ : Sphere d, KEps d (R_scale d N) (eaMicroPush d hd U (R_scale d N) w) ε ζ (x j) ∂(σ d)) =
      2 * ρ_sph d * ∫ u : Ed d,
        ((∑ j : Fin N, gEps d ε (eaMicro d hd U (R_scale d N) u - R_scale d N • (x j).1)) -
          R_scale d N ^ (-((d : ℝ) - 1)) * (N : ℝ)) * eucDiv d w u ∂volume := by
  have hR : 0 < R_scale d N := R_scale_pos (by omega)
  have hred := cross_reduce_KEps_to_AEps hε x hv_cont
    (fun ζ => integral_AEps_eq_zero d hd U hR hTR hε hw_supp hM0_bd ζ)
  have hpull := cross_pullback_AEps hd hN x U hTR hε hv_cont
    (fun ζ hζ => eaMicroPush_eq_zero_of_not_mem d hd U hR hT hTR hw_supp hζ)
  obtain ⟨f_cut, hf_cd, hf_eq_ball⟩ := exists_smooth_cutoff_Uflat hd x U hR hε
  have hibp := integral_mul_eucDiv_eq_neg_fderiv hd hw hw_supp hf_cd
  have hsub_const := integral_Uflat_sub_const_eq hd x U hR hTR hw hw_supp hf_cd hf_eq_ball
  have hpull2 : ∫ u in Metric.ball (0 : Ed d) T,
      (∑ j : Fin N, AEps d (R_scale d N) (eaMicroPush d hd U (R_scale d N) w) ε
        (eaUnitSphere d hd U ((R_scale d N)⁻¹ • u)) (x j)) ∂volume =
      ∫ u : Ed d, fderiv ℝ f_cut u (w u) ∂volume := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    exact integral_congr_ae (Eventually.of_forall fun u =>
      (fderiv_f_cut_eq_ind_AEps hd x U hR hTR hε hw_supp hf_eq_ball u).symm)
  rw [hred, hpull, hpull2,
    show -2 * (ρ_sph d * ∫ u : Ed d, fderiv ℝ f_cut u (w u) ∂volume) =
      2 * ρ_sph d * (-(∫ u : Ed d, fderiv ℝ f_cut u (w u) ∂volume)) by ring,
    ← hibp, ← hsub_const]

/-! ### Section 4: Dominated Convergence (`ε → 0⁺`) and Main Theorem `first_variation_identity` -/

private lemma KEps_bound_of_lipschitz {d : ℕ} (hd : 2 ≤ d) {R L ε : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hε : 0 < ε) {v : Sphere d → E d} (hv_lip : ∀ ζ η : Sphere d, ‖v ζ - v η‖ ≤ L * ‖ζ.1 - η.1‖)
    (ζ η : Sphere d) :
    ‖KEps d R v ε ζ η‖ ≤ (((d : ℝ) - 1) * L * R ^ (-((d : ℝ) - 1) - 1)) *
      ‖ζ.1 - η.1‖ ^ (-((d : ℝ) - 1)) := by
  have hd1 : 0 ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  by_cases hζη : ζ = η
  · subst hζη
    rw [show KEps d R v ε ζ ζ = 0 by simp [KEps], norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hd1 hL) (Real.rpow_nonneg hR.le _))
      (Real.rpow_nonneg (norm_nonneg _) _)
  · have hdist : 0 < ‖ζ.1 - η.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hζη (Subtype.ext h)))
    have hr : 0 < R * ‖ζ.1 - η.1‖ := mul_pos hR hdist
    have hden : 0 < (R * ‖ζ.1 - η.1‖) ^ 2 + ε ^ 2 := by positivity
    have hpow_le : ((R * ‖ζ.1 - η.1‖) ^ 2 + ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1) ≤
        (R * ‖ζ.1 - η.1‖) ^ (-((d : ℝ) - 1) - 2) := by
      refine (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr) (by linarith [sq_nonneg ε])
        (by linarith)).trans_eq ?_
      rw [← Real.rpow_natCast (R * _) 2, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring
    rw [Real.norm_eq_abs]; unfold KEps
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hd1, abs_of_pos (Real.rpow_pos_of_pos hden _)]
    have hinner : |inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)| ≤ (R * ‖ζ.1 - η.1‖) * (L * ‖ζ.1 - η.1‖) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_left (hv_lip ζ η) hr.le
    calc ((d : ℝ) - 1) * ((R * ‖ζ.1 - η.1‖) ^ 2 + ε ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1) *
          |inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)|
        ≤ ((d : ℝ) - 1) * (R * ‖ζ.1 - η.1‖) ^ (-((d : ℝ) - 1) - 2) *
          ((R * ‖ζ.1 - η.1‖) * (L * ‖ζ.1 - η.1‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hd1) hinner (abs_nonneg _) (by positivity)
      _ = ((d : ℝ) - 1) * L * ((R * ‖ζ.1 - η.1‖) ^ (-((d : ℝ) - 1) - 2) * (R * ‖ζ.1 - η.1‖) *
          ‖ζ.1 - η.1‖) := by ring
      _ = (((d : ℝ) - 1) * L * R ^ (-((d : ℝ) - 1) - 1)) * ‖ζ.1 - η.1‖ ^ (-((d : ℝ) - 1)) := by
          have h1 : (R * ‖ζ.1 - η.1‖) ^ (-((d : ℝ) - 1) - 2) * (R * ‖ζ.1 - η.1‖) =
              (R * ‖ζ.1 - η.1‖) ^ (-((d : ℝ) - 1) - 1) := by
            rw [← Real.rpow_add_one hr.ne']; congr 1; ring
          rw [h1, Real.mul_rpow hR.le hdist.le, mul_assoc (R ^ _),
            ← Real.rpow_add_one hdist.ne', sub_add_cancel]; ring

private lemma tendsto_KEps {d : ℕ} {R : ℝ} (hR : 0 < R) (v : Sphere d → E d) (ζ η : Sphere d) :
    let K_rad : ℝ → ℝ := fun r => -((d : ℝ) - 1) * r ^ (-((d : ℝ) - 1) - 1)
    let K : Sphere d → Sphere d → ℝ := fun a b =>
      if a = b then 0 else
        (K_rad (R * ‖a.1 - b.1‖) / (R * ‖a.1 - b.1‖)) *
          inner ℝ (R • (a.1 - b.1)) (v a - v b)
    Tendsto (fun n : ℕ => KEps d R v (1 / ((n : ℝ) + 1)) ζ η) atTop (nhds (K ζ η)) := by
  intro K_rad K
  by_cases hζη : ζ = η
  · subst hζη
    have h0 : ∀ n : ℕ, KEps d R v (1 / ((n : ℝ) + 1)) ζ ζ = 0 := fun n => by simp [KEps]
    simp_rw [h0]; simp only [K, ↓reduceIte]; exact tendsto_const_nhds
  · have hdist : 0 < ‖ζ.1 - η.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hζη (Subtype.ext h)))
    have hr : 0 < R * ‖ζ.1 - η.1‖ := mul_pos hR hdist
    have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hbase : Tendsto (fun n : ℕ => (R * ‖ζ.1 - η.1‖) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)
        atTop (nhds ((R * ‖ζ.1 - η.1‖) ^ 2)) := by
      simpa using tendsto_const_nhds.add (hseq.pow 2)
    have hrpow := hbase.rpow_const (p := -((d : ℝ) - 1) / 2 - 1) (Or.inl (sq_pos_of_pos hr).ne')
    have hlim : (((R * ‖ζ.1 - η.1‖) ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1)) =
        (R * ‖ζ.1 - η.1‖) ^ (-((d : ℝ) - 1) - 1) / (R * ‖ζ.1 - η.1‖) := by
      rw [← Real.rpow_natCast (R * _) 2, ← Real.rpow_mul hr.le, ← Real.rpow_sub_one hr.ne']
      congr 1; push_cast; ring
    have hfull := (tendsto_const_nhds (x := -((d : ℝ) - 1)).mul hrpow).mul
      (tendsto_const_nhds (x := inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)))
    have hK_eq : -((d : ℝ) - 1) * ((R * ‖ζ.1 - η.1‖) ^ 2) ^ (-((d : ℝ) - 1) / 2 - 1) *
        inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η) = K ζ η := by
      simp only [K, K_rad, hζη, ↓reduceIte]; rw [hlim]; ring
    rwa [hK_eq] at hfull

private lemma integrableOn_Ufull_pullback {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (x : Fin N → Sphere d) (U : E d ≃ₗᵢ[ℝ] E d) {T : ℝ} (hTR : T ≤ R_scale d N / 16) :
    IntegrableOn (fun u : Ed d => U_full d N x (eaUnit d hd U ((R_scale d N)⁻¹ • u)))
      (Metric.closedBall 0 T) volume := by
  let R := R_scale d N
  have hR : 0 < R := R_scale_pos hN
  let S : Set (Ed d) := Metric.closedBall 0 T
  let S' : Set (Ed d) := (fun u : Ed d => R⁻¹ • u) '' S
  have hS'_eq : S' = (fun v : Ed d => R • v) ⁻¹' S := by
    ext v; simp only [S', mem_image, mem_preimage]
    exact ⟨fun ⟨u, hu, heq⟩ => by rw [← heq, smul_inv_smul₀ hR.ne']; exact hu,
           fun hv => ⟨R • v, hv, inv_smul_smul₀ hR.ne' v⟩⟩
  have hS'_m : MeasurableSet S' := by
    rw [hS'_eq]; exact Metric.isClosed_closedBall.measurableSet.preimage (continuous_const_smul R).measurable
  have hS'_sub : S' ⊆ Metric.ball 0 (1 / 2) := by
    rintro _ ⟨u, hu, rfl⟩
    have hu' : ‖u‖ ≤ T := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hu
    rw [Metric.mem_ball, dist_zero_right]
    exact (inv_smul_norm_lt_quarter hR (by linarith)).trans (by norm_num)
  have hU_int_σ : Integrable (fun y : Sphere d => U_full d N x (U y.1)) (σ d) := by
    have hmp := measurePreserving_restrictSphere U
    have h1 : Integrable (fun y : Sphere d => U_full d N x y.1) (σ d) :=
      integrable_finsetSum Finset.univ fun j _ =>
        (newton_shell_inner hd (x := (x j).1) (by rw [norm_sphere_val (x j)])).1.congr
          (Eventually.of_forall fun y => by dsimp only; rw [norm_sub_rev])
    exact (hmp.integrable_comp_emb (restrictSphere U).measurableEmbedding).mpr h1
  have hU_int_toSph : Integrable (fun y : Sphere d => U_full d N x (U y.1))
      ((volume : Measure (E d)).toSphere) := by
    have hsm : ((volume : Measure (E d)).toSphere Set.univ) • σ d =
        (volume : Measure (E d)).toSphere := by
      unfold σ
      rw [smul_smul, ENNReal.mul_inv_cancel (toSphere_univ_ne_zero d) (toSphere_univ_ne_top d), one_smul]
    rw [← hsm]; exact hU_int_σ.smul_measure (toSphere_univ_ne_top d)
  have hint_S' : IntegrableOn (fun v : Ed d => U_full d N x (eaUnit d hd U v)) S' volume :=
    (integrableOn_eaChart0_iff d hd hS'_m hS'_sub (f := fun z => U_full d N x (U z))
      hU_int_toSph.integrableOn.aestronglyMeasurable).mpr hU_int_toSph.integrableOn
  rw [← integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
  rw [← integrable_indicator_iff hS'_m] at hint_S'
  have hcomp := hint_S'.comp_smul (inv_ne_zero hR.ne')
  refine hcomp.congr (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ S
  · have hu' : R⁻¹ • u ∈ S' := ⟨u, hu, rfl⟩
    dsimp only [S] at hu
    simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hu', R]
  · have hu' : R⁻¹ • u ∉ S' := fun h => by
      rw [hS'_eq, mem_preimage, smul_inv_smul₀ hR.ne'] at h; exact hu h
    dsimp only [S] at hu
    simp only [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']

/-- Paper Section 15 Eq. (19): Exact first-variation identity on `S^d` for a Newtonian minimizer. -/
theorem first_variation_identity
    {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x)
    (U : E d ≃ₗᵢ[ℝ] E d)
    {T : ℝ} (hT_pos : 0 < T) (hT_le : T ≤ R_scale d N / 16)
    {w : Ed d → Ed d} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0) :
    B_sph d N x (eaMicroPush d hd U (R_scale d N) w)
      (fun r => -((d : ℝ) - 1) * r ^ (-((d : ℝ) - 1) - 1)) =
    2 * ρ_sph d * ∫ u : Ed d,
      (R_scale d N ^ (-((d : ℝ) - 1)) *
        (U_full d N x (eaUnitSphere d hd U ((R_scale d N)⁻¹ • u)).1 - (N : ℝ))) *
      eucDiv d w u ∂volume := by
  let R : ℝ := R_scale d N
  have hR : 0 < R := R_scale_pos (by omega)
  let v : Sphere d → E d := eaMicroPush d hd U R w
  let K_rad : ℝ → ℝ := fun r => -((d : ℝ) - 1) * r ^ (-((d : ℝ) - 1) - 1)
  let K : Sphere d → Sphere d → ℝ := fun ζ η =>
    if ζ = η then 0 else
      (K_rad (R * ‖ζ.1 - η.1‖) / (R * ‖ζ.1 - η.1‖)) *
        inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)
  obtain ⟨M0, M1, hM0_nn, hM1_nn, hM0_bd, hM1_bd⟩ := exists_C1_bounds_of_supp hT_pos hw hw_supp
  obtain ⟨C_lip, _, hlip⟩ := eaMicroPush_lipschitz d hd
  let L_v : ℝ := C_lip * (M0 + M1 * R)
  have hLv_nn : 0 ≤ L_v := by positivity
  have hv_lip : ∀ ζ η : Sphere d, ‖v ζ - v η‖ ≤ L_v * ‖ζ.1 - η.1‖ :=
    hlip U hR hT_pos hT_le hM0_nn hM1_nn (hw.of_le (by simp)) hw_supp hM0_bd hM1_bd
  have hv_cont : Continuous v := continuous_of_sphere_lip hLv_nn hv_lip
  have hpure : ∑ i : Fin N, ∑ j : Fin N, K (x i) (x j) = 0 :=
    pure_particle_sum_eq_zero hd hN hx U hT_le (hw.of_le (by simp)) hw_supp hM0_bd hM1_bd
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by dsimp [ε]; positivity
  let C_dom : ℝ := ((d : ℝ) - 1) * L_v * R ^ (-((d : ℝ) - 1) - 1)
  have hKEps_cont : ∀ n : ℕ, Continuous (fun p : Sphere d × Sphere d => KEps d R v (ε n) p.1 p.2) :=
    fun n => by
      have hA := continuous_AEps (R := R) (hε_pos n) hv_cont
      exact (hA.add (hA.comp continuous_swap)).congr fun p => (KEps_eq_add_AEps d R v (ε n) p.1 p.2).symm
  have hinner_tend : ∀ ζ : Sphere d,
      Tendsto (fun n : ℕ => ∫ η : Sphere d, KEps d R v (ε n) ζ η ∂(σ d)) atTop
        (nhds (∫ η : Sphere d, K ζ η ∂(σ d))) := fun ζ => by
    have hdom_int : Integrable (fun η : Sphere d => C_dom * ‖ζ.1 - η.1‖ ^ (-((d : ℝ) - 1))) (σ d) :=
      (newton_shell_inner hd (x := ζ.1) (by rw [norm_sphere_val ζ])).1.const_mul C_dom
    refine tendsto_integral_of_dominated_convergence (fun η => C_dom * ‖ζ.1 - η.1‖ ^ (-((d : ℝ) - 1)))
      (fun n => ((hKEps_cont n).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      hdom_int ?_ (Eventually.of_forall fun η => tendsto_KEps hR v ζ η)
    exact fun n => Eventually.of_forall fun η => KEps_bound_of_lipschitz hd hR hLv_nn (hε_pos n) hv_lip ζ η
  have hinner_symm_tend : ∀ η : Sphere d,
      Tendsto (fun n : ℕ => ∫ ζ : Sphere d, KEps d R v (ε n) ζ η ∂(σ d)) atTop
        (nhds (∫ ζ : Sphere d, K ζ η ∂(σ d))) := fun η => by
    have hK_symm : ∀ a b : Sphere d, K a b = K b a := fun a b => by
      dsimp only [K]
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab
        simp only [hab, hba, ↓reduceIte, norm_sub_rev a.1 b.1]
        have hsub : inner ℝ (R • (a.1 - b.1)) (v a - v b) =
            inner ℝ (R • (b.1 - a.1)) (v b - v a) := by
          rw [show R • (b.1 - a.1) = -(R • (a.1 - b.1)) by rw [← smul_neg, neg_sub],
            show v b - v a = -(v a - v b) by rw [neg_sub], inner_neg_left, inner_neg_right, neg_neg]
        rw [hsub]
    have heq_lim : ∫ ζ : Sphere d, K ζ η ∂(σ d) = ∫ ζ : Sphere d, K η ζ ∂(σ d) :=
      integral_congr_ae (Eventually.of_forall fun ζ => hK_symm ζ η)
    rw [heq_lim]
    exact (hinner_tend η).congr fun n =>
      integral_congr_ae (Eventually.of_forall fun ζ => KEps_symm d R v (ε n) η ζ)
  have hdbl_tend : Tendsto
      (fun n : ℕ => ∫ ζ : Sphere d, ∫ η : Sphere d, KEps d R v (ε n) ζ η ∂(σ d) ∂(σ d)) atTop
      (nhds (∫ ζ : Sphere d, ∫ η : Sphere d, K ζ η ∂(σ d) ∂(σ d))) := by
    have hmeas_outer : ∀ n : ℕ, AEStronglyMeasurable
        (fun ζ : Sphere d => ∫ η : Sphere d, KEps d R v (ε n) ζ η ∂(σ d)) (σ d) := fun n =>
      ((hKEps_cont n).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integral_prod_left.aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence (fun _ => C_dom) hmeas_outer
      (integrable_const C_dom) ?_ (Eventually.of_forall hinner_tend)
    intro n; refine Eventually.of_forall fun ζ => ?_
    have hdom_int : Integrable (fun η : Sphere d => C_dom * ‖ζ.1 - η.1‖ ^ (-((d : ℝ) - 1))) (σ d) :=
      (newton_shell_inner hd (x := ζ.1) (by rw [norm_sphere_val ζ])).1.const_mul C_dom
    calc ‖∫ η : Sphere d, KEps d R v (ε n) ζ η ∂(σ d)‖
        ≤ ∫ η : Sphere d, ‖KEps d R v (ε n) ζ η‖ ∂(σ d) := norm_integral_le_integral_norm _
      _ ≤ ∫ η : Sphere d, C_dom * ‖ζ.1 - η.1‖ ^ (-((d : ℝ) - 1)) ∂(σ d) :=
          integral_mono (((hKEps_cont n).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).norm hdom_int
            (fun η => KEps_bound_of_lipschitz hd hR hLv_nn (hε_pos n) hv_lip ζ η)
      _ = C_dom * 1 := by
          rw [integral_const_mul, (newton_shell_inner hd (x := ζ.1) (by rw [norm_sphere_val ζ])).2]
      _ = C_dom := mul_one C_dom
  have hdbl_zero : ∫ ζ : Sphere d, ∫ η : Sphere d, K ζ η ∂(σ d) ∂(σ d) = 0 := by
    have hseq0 : ∀ n : ℕ, ∫ ζ : Sphere d, ∫ η : Sphere d, KEps d R v (ε n) ζ η ∂(σ d) ∂(σ d) = 0 :=
      fun n => double_integral_KEps_eq_zero d hd U hR hT_le (hε_pos n) hw_supp hM0_bd hv_cont
    simp_rw [hseq0] at hdbl_tend
    exact tendsto_nhds_unique hdbl_tend tendsto_const_nhds
  have hLHS_tend : Tendsto (fun n : ℕ =>
      (-(N : ℝ)) * (∑ i : Fin N, ∫ η : Sphere d, KEps d R v (ε n) (x i) η ∂(σ d)) -
      (N : ℝ) * (∑ j : Fin N, ∫ ζ : Sphere d, KEps d R v (ε n) ζ (x j) ∂(σ d))) atTop
      (nhds ((-(N : ℝ)) * (∑ i : Fin N, ∫ η : Sphere d, K (x i) η ∂(σ d)) -
        (N : ℝ) * (∑ j : Fin N, ∫ ζ : Sphere d, K ζ (x j) ∂(σ d)))) :=
    (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ => hinner_tend (x i))).sub
      (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ => hinner_symm_tend (x j)))
  -- RHS DCT
  have hcont_div : Continuous (eucDiv d w) :=
    continuous_finsetSum Finset.univ fun i _ =>
      (EuclideanSpace.proj i).continuous.comp
        ((hw.continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨M_div0, hMdiv0⟩ := (isCompact_closedBall (0 : Ed d) T).exists_bound_of_continuousOn
    hcont_div.continuousOn
  let M_div : ℝ := max M_div0 0
  have hMdiv_bd : ∀ u : Ed d, |eucDiv d w u| ≤ M_div := fun u => by
    by_cases hu : u ∈ Metric.closedBall (0 : Ed d) T
    · exact (by simpa [Real.norm_eq_abs] using hMdiv0 u hu : |eucDiv d w u| ≤ M_div0).trans (le_max_left _ _)
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hu
      rw [eucDiv_eq_zero_of_gt hw_supp hu, abs_zero]; exact le_max_right _ _
  let S_cl : Set (Ed d) := Metric.closedBall 0 T
  have hS_cl_m : MeasurableSet S_cl := Metric.isClosed_closedBall.measurableSet
  let dom_rhs : Ed d → ℝ := S_cl.indicator fun u =>
    M_div * (R ^ (-((d : ℝ) - 1)) * (U_full d N x (eaUnit d hd U (R⁻¹ • u)) + (N : ℝ)))
  have hdom_rhs_int : Integrable dom_rhs volume := by
    rw [integrable_indicator_iff hS_cl_m]
    exact (((integrableOn_Ufull_pullback hd (by omega) x U hT_le).add
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))).const_mul _).const_mul _
  have hae_avoid : ∀ᵐ u ∂(volume : Measure (Ed d)),
      u ∈ S_cl → ∀ j : Fin N, eaUnit d hd U (R⁻¹ • u) ≠ (x j).1 := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    have hfin_j : ∀ j : Fin N, Set.Subsingleton
        {u : Ed d | u ∈ S_cl ∧ eaUnit d hd U (R⁻¹ • u) = (x j).1} := fun j u₁ hu₁ u₂ hu₂ => by
      have hu₁_le : ‖u₁‖ ≤ T := by simpa [S_cl, Metric.mem_closedBall, dist_zero_right] using hu₁.1
      have hu₂_le : ‖u₂‖ ≤ T := by simpa [S_cl, Metric.mem_closedBall, dist_zero_right] using hu₂.1
      have h1 : ‖R⁻¹ • u₁‖ ≤ 1 / 2 := inv_smul_norm_le_half hR (by linarith)
      have h2 : ‖R⁻¹ • u₂‖ ≤ 1 / 2 := inv_smul_norm_le_half hR (by linarith)
      have heq_inv := congrArg (eaChart0Inv d hd) (U.injective (hu₁.2.trans hu₂.2.symm))
      rw [eaChart0Inv_eaChart0 d hd h1, eaChart0Inv_eaChart0 d hd h2] at heq_inv
      exact smul_right_injective (Ed d) (inv_ne_zero hR.ne') heq_inv
    have hnull : volume (⋃ j : Fin N, {u : Ed d | u ∈ S_cl ∧ eaUnit d hd U (R⁻¹ • u) = (x j).1}) = 0 :=
      measure_iUnion_null fun j => (hfin_j j).measure_zero volume
    have hsub : {u : Ed d | ¬ (u ∈ S_cl → ∀ j : Fin N, eaUnit d hd U (R⁻¹ • u) ≠ (x j).1)} ⊆
        ⋃ j : Fin N, {u : Ed d | u ∈ S_cl ∧ eaUnit d hd U (R⁻¹ • u) = (x j).1} := by
      intro u hu; simp only [mem_ofPred_eq, not_forall, not_not] at hu
      rcases hu with ⟨huS, j, heq⟩; exact mem_iUnion.mpr ⟨j, huS, heq⟩
    rw [ae_iff]; exact measure_mono_null hsub hnull
  have hRHS_tend : Tendsto (fun n : ℕ =>
      2 * ρ_sph d * ∫ u : Ed d,
        ((∑ j : Fin N, gEps d (ε n) (eaMicro d hd U R u - R • (x j).1)) -
          R ^ (-((d : ℝ) - 1)) * (N : ℝ)) * eucDiv d w u ∂volume) atTop
      (nhds (2 * ρ_sph d * ∫ u : Ed d,
        (R ^ (-((d : ℝ) - 1)) *
          (U_full d N x (eaUnitSphere d hd U (R⁻¹ • u)).1 - (N : ℝ))) *
        eucDiv d w u ∂volume)) := by
    refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_of_dominated_convergence dom_rhs ?_ hdom_rhs_int ?_ ?_
    · intro n
      have hcont_ea : Continuous (eaMicro d hd U R) :=
        (continuous_const_smul R).comp (U.continuous.comp ((eaChart0_continuous d hd).comp (continuous_const_smul R⁻¹)))
      exact (((continuous_finsetSum Finset.univ fun j _ =>
        (gEps_contDiff d (hε_pos n)).continuous.comp (hcont_ea.sub continuous_const)).sub
        continuous_const).mul hcont_div).aestronglyMeasurable
    · intro n; filter_upwards [hae_avoid] with u hu_av
      dsimp only [dom_rhs]
      by_cases huS : u ∈ S_cl
      · rw [Set.indicator_of_mem huS, Real.norm_eq_abs, abs_mul]
        have hsum_le : ∑ j : Fin N, gEps d (ε n) (eaMicro d hd U R u - R • (x j).1) ≤
            R ^ (-((d : ℝ) - 1)) * U_full d N x (eaUnit d hd U (R⁻¹ • u)) := by
          unfold U_full; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have hdist : 0 < ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (hu_av huS j))
          have hnorm : ‖eaMicro d hd U R u - R • (x j).1‖ = R * ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖ := by
            rw [show eaMicro d hd U R u - R • (x j).1 = R • (eaUnit d hd U (R⁻¹ • u) - (x j).1) by
              unfold eaMicro; rw [smul_sub], norm_smul, Real.norm_eq_abs, abs_of_pos hR]
          have hd1 : 0 ≤ (d : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            linarith
          unfold gEps; rw [hnorm]
          calc ((R * ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖) ^ 2 + (ε n) ^ 2) ^ (-((d : ℝ) - 1) / 2)
              ≤ ((R * ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖) ^ 2) ^ (-((d : ℝ) - 1) / 2) :=
                Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (mul_pos hR hdist))
                  (by linarith [sq_nonneg (ε n)]) (by linarith)
            _ = R ^ (-((d : ℝ) - 1)) * ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖ ^ (-((d : ℝ) - 1)) := by
                rw [← Real.rpow_natCast (R * _) 2, ← Real.rpow_mul (mul_pos hR hdist).le]
                have hexp : ((2 : ℕ) : ℝ) * (-((d : ℝ) - 1) / 2) = -((d : ℝ) - 1) := by push_cast; ring
                rw [hexp, Real.mul_rpow hR.le hdist.le]
        have hsum_nn : 0 ≤ ∑ j : Fin N, gEps d (ε n) (eaMicro d hd U R u - R • (x j).1) :=
          Finset.sum_nonneg fun j _ => Real.rpow_nonneg (by positivity) _
        have hRN_nn : 0 ≤ R ^ (-((d : ℝ) - 1)) * (N : ℝ) :=
          mul_nonneg (Real.rpow_nonneg hR.le _) (Nat.cast_nonneg N)
        have habs_le : |(∑ j : Fin N, gEps d (ε n) (eaMicro d hd U R u - R • (x j).1)) -
            R ^ (-((d : ℝ) - 1)) * (N : ℝ)| ≤
            R ^ (-((d : ℝ) - 1)) * (U_full d N x (eaUnit d hd U (R⁻¹ • u)) + (N : ℝ)) := by
          rw [mul_add, abs_le]; constructor <;> linarith
        rw [mul_comm M_div]
        exact mul_le_mul habs_le (hMdiv_bd u) (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg hR.le _)
          (add_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg N)))
      · rw [Set.indicator_of_notMem huS]
        have hgt : T < ‖u‖ := by simpa [S_cl, Metric.mem_closedBall, dist_zero_right] using huS
        rw [eucDiv_eq_zero_of_gt hw_supp hgt, mul_zero, norm_zero]
    · filter_upwards [hae_avoid] with u hu_av
      by_cases huS : u ∈ S_cl
      · have hu_le : ‖u‖ ≤ T := by simpa [S_cl, Metric.mem_closedBall, dist_zero_right] using huS
        rw [eaUnitSphere_val_of_le d hd U (inv_smul_norm_le_half hR (by linarith))]
        have hsum_tend : Tendsto (fun n : ℕ =>
            ∑ j : Fin N, gEps d (ε n) (eaMicro d hd U R u - R • (x j).1)) atTop
            (nhds (R ^ (-((d : ℝ) - 1)) * U_full d N x (eaUnit d hd U (R⁻¹ • u)))) := by
          unfold U_full; rw [Finset.mul_sum]
          refine tendsto_finsetSum Finset.univ fun j _ => ?_
          have hdist : 0 < ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (hu_av huS j))
          have hnorm : ‖eaMicro d hd U R u - R • (x j).1‖ = R * ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖ := by
            rw [show eaMicro d hd U R u - R • (x j).1 = R • (eaUnit d hd U (R⁻¹ • u) - (x j).1) by
              unfold eaMicro; rw [smul_sub], norm_smul, Real.norm_eq_abs, abs_of_pos hR]
          have hseq0 : Tendsto ε atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hseq : Tendsto (fun n : ℕ => (ε n) ^ 2) atTop (nhds 0) := by
            simpa only [zero_pow two_ne_zero] using hseq0.pow 2
          have hbase : Tendsto (fun n : ℕ => (R * ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖) ^ 2 + (ε n) ^ 2)
              atTop (nhds ((R * ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖) ^ 2)) := by
            simpa using tendsto_const_nhds.add hseq
          have ht := hbase.rpow_const (p := -((d : ℝ) - 1) / 2)
            (Or.inl (sq_pos_of_pos (mul_pos hR hdist)).ne')
          have hlim : ((R * ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖) ^ 2) ^ (-((d : ℝ) - 1) / 2) =
              R ^ (-((d : ℝ) - 1)) * ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖ ^ (-((d : ℝ) - 1)) := by
            rw [← Real.rpow_natCast (R * _) 2, ← Real.rpow_mul (mul_pos hR hdist).le]
            have hexp : ((2 : ℕ) : ℝ) * (-((d : ℝ) - 1) / 2) = -((d : ℝ) - 1) := by push_cast; ring
            rw [hexp, Real.mul_rpow hR.le hdist.le]
          rw [hlim] at ht
          exact ht.congr fun n => by simp [gEps, hnorm]
        have hfull := (hsum_tend.sub (tendsto_const_nhds (x := R ^ (-((d : ℝ) - 1)) * (N : ℝ)))).mul
          (tendsto_const_nhds (x := eucDiv d w u))
        have hrew : (R ^ (-((d : ℝ) - 1)) * U_full d N x (eaUnit d hd U (R⁻¹ • u)) -
            R ^ (-((d : ℝ) - 1)) * (N : ℝ)) * eucDiv d w u =
            (R ^ (-((d : ℝ) - 1)) * (U_full d N x (eaUnit d hd U (R⁻¹ • u)) - (N : ℝ))) * eucDiv d w u := by
          ring
        rwa [hrew] at hfull
      · have hgt : T < ‖u‖ := by simpa [S_cl, Metric.mem_closedBall, dist_zero_right] using huS
        simp_rw [eucDiv_eq_zero_of_gt hw_supp hgt, mul_zero]
        exact tendsto_const_nhds
  have hLHS_eq_RHS_n : ∀ n : ℕ,
      (-(N : ℝ)) * (∑ i : Fin N, ∫ η : Sphere d, KEps d R v (ε n) (x i) η ∂(σ d)) -
      (N : ℝ) * (∑ j : Fin N, ∫ ζ : Sphere d, KEps d R v (ε n) ζ (x j) ∂(σ d)) =
      2 * ρ_sph d * ∫ u : Ed d,
        ((∑ j : Fin N, gEps d (ε n) (eaMicro d hd U R u - R • (x j).1)) -
          R ^ (-((d : ℝ) - 1)) * (N : ℝ)) * eucDiv d w u ∂volume :=
    fun n => cross_integral_KEps_eq hd hN x U hT_pos hT_le (hε_pos n) hw hw_supp hM0_bd hv_cont
  have hcross_eq := tendsto_nhds_unique (hLHS_tend.congr hLHS_eq_RHS_n) hRHS_tend
  change (∑ i : Fin N, ∑ j : Fin N, K (x i) (x j)) -
    (N : ℝ) * (∑ i : Fin N, ∫ η : Sphere d, K (x i) η ∂(σ d)) -
    (N : ℝ) * (∑ j : Fin N, ∫ ζ : Sphere d, K ζ (x j) ∂(σ d)) +
    (N : ℝ) ^ 2 * ∫ ζ : Sphere d, ∫ η : Sphere d, K ζ η ∂(σ d) ∂(σ d) = _
  rw [hpure, hdbl_zero, mul_zero, add_zero, zero_sub]
  simpa only [neg_mul] using hcross_eq

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
