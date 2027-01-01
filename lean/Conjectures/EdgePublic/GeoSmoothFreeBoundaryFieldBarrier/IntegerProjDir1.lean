import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Transverse
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.MollifyExt
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.GridCohomology
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedX
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXBasis
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjSub
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1Aux

open MeasureTheory Filter Topology

namespace GeoFreeBdy
namespace IntProj

open WeightedX EL Transverse GridCohom

/-! ### Phase 1-form `α(P) = Im(P̄ dP) / |P|²` and Schwarz symmetry -/
lemma jacDet_ne_zero_of_weightData {Ω : Set ℂ} (D : WeightData Ω) (i : Fin D.N) :
    jacDet D.P (D.zs i) ≠ 0 := by
  have hP0 : D.P (D.zs i) = 0 := norm_eq_zero.mp (le_antisymm
    (by simpa using (D.hP_near i (D.zs i) (Metric.mem_closedBall_self D.hr_pos.le)).2) (norm_nonneg _))
  have hinj : Function.Injective (fderiv ℝ D.P (D.zs i)) := by
    intro v₁ v₂ h
    by_contra hne
    let v := v₁ - v₂
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
    have hLv : fderiv ℝ D.P (D.zs i) v = 0 := by dsimp [v]; rw [map_sub, h, sub_self]
    have hfd : HasDerivAt (fun t : ℝ => D.P (D.zs i + t • v)) 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 := (hasDerivAt_id (0 : ℝ)).smul_const v
      rw [one_smul] at h1
      have hlin := h1.const_add (D.zs i)
      have hPfd : HasFDerivAt D.P (fderiv ℝ D.P (D.zs i)) (D.zs i + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]; exact (D.hP_cd.differentiable smTop_ne_zero (D.zs i)).hasFDerivAt
      have hcomp : HasDerivAt (D.P ∘ fun t : ℝ => D.zs i + t • v) (fderiv ℝ D.P (D.zs i) v) 0 :=
        HasFDerivAt.comp_hasDerivAt (0 : ℝ) hPfd hlin
      rwa [hLv] at hcomp
    have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hfd).mono_left
      (nhdsWithin_mono 0 fun _ h => ne_of_gt (Set.mem_Ioi.mp h))
    have hbd : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ‖t⁻¹ • (D.P (D.zs i + t • v) - D.P (D.zs i))‖ < D.c_lo * ‖v‖ := by
      have ht0 : Tendsto (fun t : ℝ => ‖t⁻¹ • (D.P (D.zs i + (0 + t) • v) - D.P (D.zs i + (0 : ℝ) • v))‖)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa [norm_zero] using ht.norm
      filter_upwards [ht0.eventually (gt_mem_nhds (mul_pos D.hc_lo_pos (norm_pos_iff.mpr hv_ne)))] with t ht'
      simpa only [zero_add, zero_smul, add_zero] using ht'
    have hv1_pos : 0 < ‖v‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg v) one_pos
    have hsmall : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t < D.r / (‖v‖ + 1) :=
      nhdsWithin_le_nhds (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (div_pos D.hr_pos hv1_pos))
        fun t ht => (le_abs_self t).trans_lt (by simpa [Metric.mem_ball, Real.dist_eq] using ht))
    obtain ⟨t, ht_bd, ht_sm, ht_pos⟩ := (hbd.and (hsmall.and self_mem_nhdsWithin)).exists
    have hmem : D.zs i + t • v ∈ Metric.closedBall (D.zs i) D.r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have := mul_lt_mul_of_pos_right ht_sm hv1_pos
      rw [div_mul_cancel₀ _ hv1_pos.ne'] at this; nlinarith only [this, ht_pos]
    have hlo := (D.hP_near i _ hmem).1
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hlo
    rw [hP0, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht_pos] at ht_bd
    have hmul := mul_lt_mul_of_pos_left ht_bd ht_pos
    field_simp [ht_pos.ne'] at hmul; linarith only [hlo, hmul]
  have hbij : Function.Bijective (fderiv ℝ D.P (D.zs i)) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact (jacDet_ne_zero_iff_bijective (fderiv ℝ D.P (D.zs i))).mpr hbij

lemma vortex_pairing_eq_int {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {V : ℂ → ℝ} (hV : IsTestFun D V) :
    ∫ z in Ω, (-(phaseY D.P z) * dx V z + phaseX D.P z * dy V z) =
      2 * Real.pi * ∑ i : Fin D.N, (if 0 < jacDet D.P (D.zs i) then (1 : ℝ) else -1) * V (D.zs i) := by
  have hP0 : ∀ i : Fin D.N, D.P (D.zs i) = 0 := fun i => norm_eq_zero.mp (le_antisymm
    (by simpa using (D.hP_near i (D.zs i) (Metric.mem_closedBall_self D.hr_pos.le)).2) (norm_nonneg _))
  -- Choose a single small `r₀ ∈ (0, D.r / 2)` where `V` is constant on `ball (zs i) r₀` and `P` is homotopic to `dP(zs i)`
  have hloc_r : ∀ i : Fin D.N, ∃ ri : ℝ, 0 < ri ∧ ri < D.r / 2 ∧
      (∀ z ∈ Metric.ball (D.zs i) ri, V z = V (D.zs i)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, ri / 4 ≤ ‖z - D.zs i‖ → ‖z - D.zs i‖ ≤ ri →
        (1 - t) • fderiv ℝ D.P (D.zs i) (z - D.zs i) + t • D.P z ≠ 0) := fun i => by
    obtain ⟨ρ₁, hρ₁, hVc⟩ := hV.2.2.2 i
    have hdet := jacDet_ne_zero_of_weightData D i
    have hbij := (jacDet_ne_zero_iff_bijective (fderiv ℝ D.P (D.zs i))).mp hdet
    let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ D.P (D.zs i))
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    have hinv_pos : 0 < ‖(e.symm : ℂ →L[ℝ] ℂ)‖ := by
      by_contra hle; push Not at hle
      have h0 : (e.symm : ℂ →L[ℝ] ℂ) = 0 := norm_le_zero_iff.mp hle
      have : (1 : ℂ) = 0 := by
        calc (1 : ℂ) = e (e.symm 1) := (e.apply_symm_apply 1).symm
          _ = e 0 := by change e ((e.symm : ℂ →L[ℝ] ℂ) 1) = _; rw [h0]; rfl
          _ = 0 := map_zero e
      norm_num at this
    let ε := (2 * ‖(e.symm : ℂ →L[ℝ] ℂ)‖)⁻¹
    have hε : 0 < ε := by positivity
    have hstrict := (D.hP_cd.differentiable smTop_ne_zero (D.zs i)).hasFDerivAt
    have hlim := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hstrict).bound hε
    obtain ⟨ρ₂, hρ₂, hρ₂_bd⟩ := Metric.mem_nhds_iff.mp hlim
    let ri := min (min (ρ₁ / 2) (ρ₂ / 2)) (D.r / 4)
    refine ⟨ri, lt_min (lt_min (half_pos hρ₁) (half_pos hρ₂)) (by linarith [D.hr_pos]),
      (min_le_right _ _).trans_lt (by linarith [D.hr_pos]),
      fun z hz => hVc z (Metric.ball_subset_ball ((min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))) hz),
      fun t ht z hlo hhi h0 => ?_⟩
    have hrem_bd : ‖D.P z - fderiv ℝ D.P (D.zs i) (z - D.zs i)‖ ≤ ε * ‖z - D.zs i‖ := by
      have hm : z - D.zs i ∈ Metric.ball (0 : ℂ) ρ₂ := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hhi.trans_lt ((min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ₂)))
      simpa [hP0 i] using hρ₂_bd hm
    have hL_lo : 2 * ε * ‖z - D.zs i‖ ≤ ‖fderiv ℝ D.P (D.zs i) (z - D.zs i)‖ := by
      have h1 : ‖z - D.zs i‖ = ‖(e.symm : ℂ →L[ℝ] ℂ) (fderiv ℝ D.P (D.zs i) (z - D.zs i))‖ := by
        change ‖z - D.zs i‖ = ‖e.symm (e (z - D.zs i))‖; rw [e.symm_apply_apply]
      have h2 := ContinuousLinearMap.le_opNorm (e.symm : ℂ →L[ℝ] ℂ) (fderiv ℝ D.P (D.zs i) (z - D.zs i))
      rw [← h1] at h2
      have h3 : 2 * ε * ‖(e.symm : ℂ →L[ℝ] ℂ)‖ = 1 := by dsimp [ε]; field_simp [hinv_pos.ne']
      nlinarith [norm_nonneg (fderiv ℝ D.P (D.zs i) (z - D.zs i))]
    have hrew : (1 - t) • fderiv ℝ D.P (D.zs i) (z - D.zs i) + t • D.P z =
        fderiv ℝ D.P (D.zs i) (z - D.zs i) + t • (D.P z - fderiv ℝ D.P (D.zs i) (z - D.zs i)) := by
      simp [sub_smul, smul_sub]; abel
    rw [hrew] at h0
    have heq := congrArg norm (eq_neg_of_add_eq_zero_left h0)
    rw [norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at heq
    have hz_pos : 0 < ‖z - D.zs i‖ := by linarith [lt_min (lt_min (half_pos hρ₁) (half_pos hρ₂)) (by linarith [D.hr_pos] : 0 < D.r / 4)]
    nlinarith [ht.2, norm_nonneg (D.P z - fderiv ℝ D.P (D.zs i) (z - D.zs i))]
  choose r_f hr_pos hr_lt hV_c hhom using hloc_r
  -- Build smooth cutoff `ζ i` equal to `1` on `closedBall (zs i) (r_f i / 2)` and `0` outside `ball (zs i) (3 * r_f i / 4)`
  have hζ_ex : ∀ i : Fin D.N, ∃ ζ : ℂ → ℝ, ContDiff ℝ smTop ζ ∧
      (∀ z, ‖z - D.zs i‖ ≤ r_f i / 2 → ζ z = 1) ∧
      (∀ z, 3 * r_f i / 4 ≤ ‖z - D.zs i‖ → ζ z = 0) := fun i => by
    obtain ⟨ζ, hζ_cd, _, hζ_one, _, hζ_zero⟩ := Mollify.exists_smooth_cutoff
      (isCompact_closedBall (D.zs i) (r_f i / 2)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by linarith [hr_pos i] : r_f i / 2 < 3 * r_f i / 4))
    exact ⟨ζ, hζ_cd, fun z hz => hζ_one z (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz),
      fun z hz => hζ_zero z (by simpa [Metric.mem_ball, dist_eq_norm] using not_lt.mpr hz)⟩
  choose ζ hζ_cd hζ_in hζ_out using hζ_ex
  have hdisj_r : ∀ i j : Fin D.N, i ≠ j → ∀ z : ℂ, ‖z - D.zs i‖ < r_f i → ‖z - D.zs j‖ ≥ r_f j :=
    fun i j hij z hi => by
      by_contra hj; push Not at hj
      have htri : dist (D.zs i) (D.zs j) ≤ dist (D.zs i) z + dist z (D.zs j) := dist_triangle _ _ _
      rw [dist_comm (D.zs i) z, dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
      have hsep := D.hsep i j hij
      rw [dist_eq_norm] at hsep
      linarith only [hsep, htri, hi, hj, hr_lt i, hr_lt j, D.hr_pos]
  -- Evaluate `∫ (-(phaseY D.P) dx (ζ i) + phaseX D.P dy (ζ i))` via homotopy + linear winding!
  have hwind : ∀ i : Fin D.N,
      ∫ z, (-(phaseY D.P z) * dx (ζ i) z + phaseX D.P z * dy (ζ i) z) =
        2 * Real.pi * if 0 < jacDet D.P (D.zs i) then (1 : ℝ) else -1 := fun i => by
    let H : ℝ → ℂ → ℂ := fun t z => (1 - t) • fderiv ℝ D.P (D.zs i) (z - D.zs i) + t • D.P z
    have hH_cd : ContDiff ℝ smTop (Function.uncurry H) := by
      have hlin : ContDiff ℝ smTop (fun p : ℝ × ℂ => fderiv ℝ D.P (D.zs i) (p.2 - D.zs i)) :=
        (fderiv ℝ D.P (D.zs i)).contDiff.comp (contDiff_snd.sub contDiff_const)
      exact ((contDiff_const.sub contDiff_fst).smul hlin).add (contDiff_fst.smul (D.hP_cd.comp contDiff_snd))
    have hζ_d0 : ∀ z : ℂ, ‖z - D.zs i‖ ≤ r_f i / 2 → dx (ζ i) z = 0 ∧ dy (ζ i) z = 0 := fun z hz => by
      by_cases hlt : ‖z - D.zs i‖ < r_f i / 2
      · have hev : ζ i =ᶠ[nhds z] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hlt)
            fun w hw => hζ_in i w hw.le
        exact ⟨by rw [dx_eq_fderiv ((hζ_cd i).differentiable smTop_ne_zero z), hev.fderiv_eq]; simp,
               by rw [dy_eq_fderiv ((hζ_cd i).differentiable smTop_ne_zero z), hev.fderiv_eq]; simp⟩
      · have hseq : ∀ n : ℕ, ‖D.zs i + (1 - 1 / (n + 2 : ℝ)) • (z - D.zs i) - D.zs i‖ < r_f i / 2 := fun n => by
          have hnn : 0 ≤ (1 : ℝ) - 1 / (n + 2 : ℝ) := by
            have : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
            linarith
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hnn]
          have hpos_z : 0 < ‖z - D.zs i‖ := by linarith [hr_pos i, le_of_not_gt hlt]
          have : 1 - 1 / (n + 2 : ℝ) < 1 := by linarith [show (0 : ℝ) < 1 / (n + 2 : ℝ) by positivity]
          nlinarith [hz, hpos_z]
        have htend : Tendsto (fun n : ℕ => D.zs i + (1 - 1 / (n + 2 : ℝ)) • (z - D.zs i)) atTop (nhds z) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (nhds 1) := by
            have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) + 1 : ℝ)) atTop (nhds 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
            have h3 : (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) + 1 : ℝ)) = fun n : ℕ => 1 / ((n : ℝ) + 2) :=
              funext fun n => by push_cast; ring
            rw [h3] at h2; simpa using tendsto_const_nhds.sub h2
          have hc : Tendsto (fun _ : ℕ => D.zs i) atTop (nhds (D.zs i)) := tendsto_const_nhds
          simpa using hc.add (h1.smul_const (z - D.zs i))
        have hx0 : ∀ n : ℕ, dx (ζ i) (D.zs i + (1 - 1 / (n + 2 : ℝ)) • (z - D.zs i)) = 0 := fun n => by
          have hev : ζ i =ᶠ[nhds _] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds (hseq n))
              fun w hw => hζ_in i w hw.le
          rw [dx_eq_fderiv ((hζ_cd i).differentiable smTop_ne_zero _), hev.fderiv_eq]; simp
        have hy0 : ∀ n : ℕ, dy (ζ i) (D.zs i + (1 - 1 / (n + 2 : ℝ)) • (z - D.zs i)) = 0 := fun n => by
          have hev : ζ i =ᶠ[nhds _] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds (hseq n))
              fun w hw => hζ_in i w hw.le
          rw [dy_eq_fderiv ((hζ_cd i).differentiable smTop_ne_zero _), hev.fderiv_eq]; simp
        exact ⟨tendsto_nhds_unique (((contDiff_dx (hζ_cd i)).continuous.tendsto z).comp htend) (tendsto_const_nhds.congr fun n => (hx0 n).symm),
               tendsto_nhds_unique (((contDiff_dy (hζ_cd i)).continuous.tendsto z).comp htend) (tendsto_const_nhds.congr fun n => (hy0 n).symm)⟩
    have hinv := phase_homotopy_inv (hr_pos i) hH_cd (hhom i) (hζ_cd i) hζ_d0 (hζ_out i)
    have hH1 : H 1 = D.P := funext fun z => by dsimp [H]; simp
    have hH0 : H 0 = fun z => fderiv ℝ D.P (D.zs i) (z - D.zs i) := funext fun z => by dsimp [H]; simp
    rw [hH1, hH0] at hinv
    rw [hinv]
    -- Translate `z ↦ z + zs i` to center at `0`!
    let ζ' : ℂ → ℝ := fun w => ζ i (w + D.zs i)
    have hζ'_cd : ContDiff ℝ smTop ζ' := (hζ_cd i).comp (contDiff_id.add contDiff_const)
    have htr_dx : ∀ (Q : ℂ → ℂ) (w : ℂ), dx (fun y => Q (y + D.zs i) |> fun _ => ζ i (y + D.zs i)) w = dx (ζ i) (w + D.zs i) :=
      fun _ w => by unfold dx; simp [add_right_comm]
    have htr_pX : ∀ w : ℂ, phaseX (fun y => fderiv ℝ D.P (D.zs i) (y - D.zs i)) (w + D.zs i) =
        phaseX (fderiv ℝ D.P (D.zs i)) w := fun w => by
      dsimp [phaseX]; unfold dx
      have h1 : ∀ t : ℝ, w + D.zs i + (t : ℂ) - D.zs i = w + (t : ℂ) := fun _ => by ring
      simp_rw [h1, add_sub_cancel_right]
    have htr_pY : ∀ w : ℂ, phaseY (fun y => fderiv ℝ D.P (D.zs i) (y - D.zs i)) (w + D.zs i) =
        phaseY (fderiv ℝ D.P (D.zs i)) w := fun w => by
      dsimp [phaseY]; unfold dy
      have h1 : ∀ t : ℝ, w + D.zs i + Complex.I * (t : ℂ) - D.zs i = w + Complex.I * (t : ℂ) := fun _ => by ring
      simp_rw [h1, add_sub_cancel_right]
    have htr_dx' : ∀ w : ℂ, dx (ζ i) (w + D.zs i) = dx ζ' w := fun w => by
      unfold dx; dsimp [ζ']; simp_rw [add_right_comm]
    have htr_dy' : ∀ w : ℂ, dy (ζ i) (w + D.zs i) = dy ζ' w := fun w => by
      unfold dy; dsimp [ζ']; simp_rw [add_right_comm]
    rw [← MeasureTheory.integral_add_right_eq_self _ (D.zs i)]
    simp_rw [htr_pX, htr_pY, htr_dx', htr_dy']
    exact phase_linear_winding (fderiv ℝ D.P (D.zs i)) (jacDet_ne_zero_of_weightData D i)
      (hr_pos i) hζ'_cd (fun w hw => hζ_in i _ (by simpa using hw)) (fun w hw => hζ_out i _ (by simpa using hw))
  -- Apply `closed_form_pair_zero` to `g := V * (1 - ∑ i, ζ i) ∈ C_c^∞(Ω \ {zs})`!
  let g : ℂ → ℝ := fun z => V z * (1 - ∑ i : Fin D.N, ζ i z)
  let O_punc : Set ℂ := Ω \ Set.range D.zs
  have hO_punc : IsOpen O_punc := hΩ.1.sdiff (Set.finite_range D.zs).isClosed
  have hP_ne_punc : ∀ z ∈ O_punc, D.P z ≠ 0 := fun z ⟨hzΩ, hznz⟩ => by
    by_cases hfar : ∀ i, D.r ≤ dist z (D.zs i)
    · exact norm_pos_iff.mp (lt_of_lt_of_le D.hc_f_pos (D.hP_far z (subset_closure hzΩ) hfar))
    · push Not at hfar; obtain ⟨i, hi⟩ := hfar
      have hlo := (D.hP_near i z (Metric.mem_closedBall.mpr hi.le)).1
      have hne : z - D.zs i ≠ 0 := sub_ne_zero.mpr fun h => hznz ⟨i, h.symm⟩
      exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos D.hc_lo_pos (norm_pos_iff.mpr hne)) hlo)
  have hg_cd : ContDiff ℝ smTop g := hV.1.mul (contDiff_const.sub (ContDiff.sum fun i _ => hζ_cd i))
  have hg_c : HasCompactSupport g := hV.2.1.mul_right
  have hg_ts : tsupport g ⊆ O_punc := fun z hz => by
    refine ⟨hV.2.2.1 (tsupport_mul_subset_left hz), ?_⟩
    rintro ⟨i, rfl⟩
    have hev : g =ᶠ[nhds (D.zs i)] 0 := Filter.eventually_of_mem (Metric.ball_mem_nhds (D.zs i) (half_pos (hr_pos i)))
      fun w hw => by
        have hwi : ‖w - D.zs i‖ < r_f i / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have hsum1 : ∑ j : Fin D.N, ζ j w = 1 := by
          rw [Finset.sum_eq_single i]
          · exact hζ_in i w hwi.le
          · intro j _ hji
            exact hζ_out j w (by have := hdisj_r i j hji.symm w (hwi.trans (half_lt_self (hr_pos i))); linarith [hr_pos j])
          · intro h; exact (h (Finset.mem_univ i)).elim
        simp [g, hsum1]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hz
  have hcl0 := closed_form_pair_zero hO_punc
    (fun z hz => (phaseX_contDiffAt D.hP_cd (hP_ne_punc z hz)).contDiffWithinAt)
    (fun z hz => (phaseY_contDiffAt D.hP_cd (hP_ne_punc z hz)).contDiffWithinAt)
    (fun z hz => phase_closed D.hP_cd (hP_ne_punc z hz)) hg_cd hg_c hg_ts
  -- Expand `g = V - ∑ i, V (zs i) • ζ i` (since `V = V(zs i)` on `supp ζ i`!)
  have hg_eq : g = fun z => V z - ∑ i : Fin D.N, V (D.zs i) * ζ i z := funext fun z => by
    dsimp [g]; rw [mul_sub, mul_one, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hzi : ‖z - D.zs i‖ < r_f i
    · rw [hV_c i z (by simpa [Metric.mem_ball, dist_eq_norm] using hzi)]
    · rw [hζ_out i z (by linarith [hr_pos i])]; simp
  have hdx_g : ∀ z, dx g z = dx V z - ∑ i : Fin D.N, V (D.zs i) * dx (ζ i) z := fun z => by
    rw [hg_eq]
    have hsum_d : DifferentiableAt ℝ (fun w => ∑ i : Fin D.N, V (D.zs i) * ζ i w) z :=
      DifferentiableAt.fun_sum fun i _ => ((hζ_cd i).differentiable smTop_ne_zero z).const_mul _
    rw [dx_sub_at (hV.1.differentiable smTop_ne_zero z) hsum_d]
    congr 1
    rw [dx_eq_fderiv hsum_d, fderiv_fun_sum fun i _ => ((hζ_cd i).differentiable smTop_ne_zero z).const_mul _, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_const_mul ((hζ_cd i).differentiable smTop_ne_zero z), smul_apply, smul_eq_mul,
        ← dx_eq_fderiv ((hζ_cd i).differentiable smTop_ne_zero z)]
  have hdy_g : ∀ z, dy g z = dy V z - ∑ i : Fin D.N, V (D.zs i) * dy (ζ i) z := fun z => by
    rw [hg_eq]
    have hsum_d : DifferentiableAt ℝ (fun w => ∑ i : Fin D.N, V (D.zs i) * ζ i w) z :=
      DifferentiableAt.fun_sum fun i _ => ((hζ_cd i).differentiable smTop_ne_zero z).const_mul _
    rw [dy_sub_at (hV.1.differentiable smTop_ne_zero z) hsum_d]
    congr 1
    rw [dy_eq_fderiv hsum_d, fderiv_fun_sum fun i _ => ((hζ_cd i).differentiable smTop_ne_zero z).const_mul _, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_const_mul ((hζ_cd i).differentiable smTop_ne_zero z), smul_apply, smul_eq_mul,
        ← dy_eq_fderiv ((hζ_cd i).differentiable smTop_ne_zero z)]
  have hpair_int : ∀ (f : ℂ → ℝ), ContDiff ℝ smTop f → HasCompactSupport f → tsupport f ⊆ Ω →
      (∀ i : Fin D.N, ∃ ρ > 0, ∀ z ∈ Metric.ball (D.zs i) ρ, dx f z = 0 ∧ dy f z = 0) →
      Integrable (fun z => -(phaseY D.P z) * dx f z + phaseX D.P z * dy f z) volume := by
    intro f hf hfc hfs hfloc
    choose ρf hρf_pos hρf0 using hfloc
    let K := tsupport f \ ⋃ i : Fin D.N, Metric.ball (D.zs i) (ρf i)
    have hKc : IsCompact K := hfc.isCompact.of_isClosed_subset
      ((isClosed_tsupport f).sdiff (isOpen_iUnion fun _ => Metric.isOpen_ball)) Set.sdiff_subset
    have heq_i : (fun z => -(phaseY D.P z) * dx f z + phaseX D.P z * dy f z) =
        K.indicator (fun z => -(phaseY D.P z) * dx f z + phaseX D.P z * dy f z) := funext fun z => by
      by_cases hz : z ∈ K
      · simp [hz]
      · by_cases hts : z ∈ tsupport f
        · have : z ∈ ⋃ i : Fin D.N, Metric.ball (D.zs i) (ρf i) := by by_contra hn; exact hz ⟨hts, hn⟩
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp this
          simp [hz, (hρf0 i z hi).1, (hρf0 i z hi).2]
        · have hev : f =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp hts
          have hx0 : dx f z = 0 := by rw [dx_eq_fderiv (hf.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp
          have hy0 : dy f z = 0 := by rw [dy_eq_fderiv (hf.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp
          simp [hz, hx0, hy0]
    rw [heq_i]
    have hc : ContinuousOn (fun z => -(phaseY D.P z) * dx f z + phaseX D.P z * dy f z) K := fun z hz => by
      have hznz : z ∉ Set.range D.zs := by
        rintro ⟨i, rfl⟩; exact hz.2 (Set.mem_iUnion.mpr ⟨i, Metric.mem_ball_self (hρf_pos i)⟩)
      have hPne := hP_ne_punc z ⟨hfs hz.1, hznz⟩
      exact (((phaseY_contDiffAt D.hP_cd hPne).continuousAt.neg.mul (contDiff_dx hf).continuous.continuousAt).add
        ((phaseX_contDiffAt D.hP_cd hPne).continuousAt.mul (contDiff_dy hf).continuous.continuousAt)).continuousWithinAt
    exact (hc.integrableOn_compact hKc).integrable_indicator hKc.isClosed.measurableSet
  have hiV : Integrable (fun z => -(phaseY D.P z) * dx V z + phaseX D.P z * dy V z) volume :=
    hpair_int V hV.1 hV.2.1 hV.2.2.1 fun i => by
      obtain ⟨ρ, hρ, hc⟩ := hV.2.2.2 i
      refine ⟨ρ, hρ, fun z hz => ?_⟩
      have hev : V =ᶠ[nhds z] fun _ => V (D.zs i) := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) hc
      exact ⟨by rw [dx_eq_fderiv (hV.1.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp,
             by rw [dy_eq_fderiv (hV.1.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp⟩
  have hiζ : ∀ i : Fin D.N, Integrable (fun z => -(phaseY D.P z) * dx (ζ i) z + phaseX D.P z * dy (ζ i) z) volume :=
    fun i => hpair_int (ζ i) (hζ_cd i)
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (D.zs i) (3 * r_f i / 4))
        fun z hz => by by_contra hn; exact hz (hζ_out i z (le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hn))))
      (fun z hz => by
        have hle : ‖z - D.zs i‖ ≤ r_f i := by
          by_contra hgt; push Not at hgt
          exact (notMem_tsupport_iff_eventuallyEq.mpr (Filter.eventually_of_mem
            ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds
              (show 3 * r_f i / 4 < ‖z - D.zs i‖ by linarith [hr_pos i]))
            fun w hw => hζ_out i w hw.le)) hz
        exact D.hball_sub i (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [hr_lt i, hr_pos i])))
      fun j => by
        by_cases hji : j = i
        · subst hji; refine ⟨r_f j / 2, half_pos (hr_pos j), fun z hz => ?_⟩
          have hev : ζ j =ᶠ[nhds z] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz)
              fun w hw => hζ_in j w (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw))
          exact ⟨by rw [dx_eq_fderiv ((hζ_cd j).differentiable smTop_ne_zero z), hev.fderiv_eq]; simp,
                 by rw [dy_eq_fderiv ((hζ_cd j).differentiable smTop_ne_zero z), hev.fderiv_eq]; simp⟩
        · refine ⟨r_f i / 2, half_pos (hr_pos i), fun z hz => ?_⟩
          have hgt : 3 * r_f i / 4 < ‖z - D.zs i‖ := by
            have h1 : ‖z - D.zs j‖ < r_f i / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
            have h2 := D.hsep i j (Ne.symm hji)
            have h3 := dist_triangle (D.zs i) z (D.zs j)
            rw [dist_comm (D.zs i) z, dist_eq_norm, dist_eq_norm, dist_eq_norm] at h3
            rw [dist_eq_norm] at h2
            linarith only [hr_lt i, hr_pos i, h2, h3, h1, D.hr_pos]
          have hev : ζ i =ᶠ[nhds z] 0 :=
            Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hgt)
              fun w hw => hζ_out i w hw.le
          exact ⟨by rw [dx_eq_fderiv ((hζ_cd i).differentiable smTop_ne_zero z), hev.fderiv_eq]; simp,
                 by rw [dy_eq_fderiv ((hζ_cd i).differentiable smTop_ne_zero z), hev.fderiv_eq]; simp⟩
  have hsum_int : Integrable (fun z => ∑ i : Fin D.N, V (D.zs i) *
      (-(phaseY D.P z) * dx (ζ i) z + phaseX D.P z * dy (ζ i) z)) volume := by
    have : ∀ s : Finset (Fin D.N), Integrable (fun z => ∑ i ∈ s, V (D.zs i) *
        (-(phaseY D.P z) * dx (ζ i) z + phaseX D.P z * dy (ζ i) z)) volume := fun s =>
      Finset.induction_on s (by simp) fun a s ha ih => by
        rw [show (fun z => ∑ i ∈ insert a s, V (D.zs i) * (-(phaseY D.P z) * dx (ζ i) z + phaseX D.P z * dy (ζ i) z)) =
          fun z => V (D.zs a) * (-(phaseY D.P z) * dx (ζ a) z + phaseX D.P z * dy (ζ a) z) +
            ∑ i ∈ s, V (D.zs i) * (-(phaseY D.P z) * dx (ζ i) z + phaseX D.P z * dy (ζ i) z) from
          funext fun _ => Finset.sum_insert ha]
        exact ((hiζ a).const_mul (V (D.zs a))).add ih
    exact this Finset.univ
  have hsplit : (fun z => -(phaseY D.P z) * dx g z + phaseX D.P z * dy g z) =
      fun z => (-(phaseY D.P z) * dx V z + phaseX D.P z * dy V z) -
        ∑ i : Fin D.N, V (D.zs i) * (-(phaseY D.P z) * dx (ζ i) z + phaseX D.P z * dy (ζ i) z) :=
    funext fun z => by
      rw [hdx_g, hdy_g]
      have : -(phaseY D.P z) * (dx V z - ∑ i, V (D.zs i) * dx (ζ i) z) +
          phaseX D.P z * (dy V z - ∑ i, V (D.zs i) * dy (ζ i) z) =
          (-(phaseY D.P z) * dx V z + phaseX D.P z * dy V z) -
          (-(phaseY D.P z) * ∑ i, V (D.zs i) * dx (ζ i) z + phaseX D.P z * ∑ i, V (D.zs i) * dy (ζ i) z) := by ring
      rw [this]; congr 1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit, integral_sub hiV hsum_int] at hcl0
  have hsum_eq : ∫ z, ∑ i : Fin D.N, V (D.zs i) *
      (-(phaseY D.P z) * dx (ζ i) z + phaseX D.P z * dy (ζ i) z) =
      ∑ i : Fin D.N, V (D.zs i) * ∫ z, (-(phaseY D.P z) * dx (ζ i) z + phaseX D.P z * dy (ζ i) z) := by
    have hind : ∀ s : Finset (Fin D.N),
        ∫ z, ∑ i ∈ s, V (D.zs i) * (-(phaseY D.P z) * dx (ζ i) z + phaseX D.P z * dy (ζ i) z) =
        ∑ i ∈ s, V (D.zs i) * ∫ z, (-(phaseY D.P z) * dx (ζ i) z + phaseX D.P z * dy (ζ i) z) := fun s =>
      Finset.induction_on s (by simp) fun a s ha ih => by
        have hia : Integrable (fun z => V (D.zs a) * (-(phaseY D.P z) * dx (ζ a) z + phaseX D.P z * dy (ζ a) z)) volume :=
          (hiζ a).const_mul _
        have his : Integrable (fun z => ∑ i ∈ s, V (D.zs i) * (-(phaseY D.P z) * dx (ζ i) z + phaseX D.P z * dy (ζ i) z)) volume :=
          Finset.induction_on s (by simp) fun b t hb iht => by
            rw [show (fun z => ∑ i ∈ insert b t, V (D.zs i) * (-(phaseY D.P z) * dx (ζ i) z + phaseX D.P z * dy (ζ i) z)) =
              fun z => V (D.zs b) * (-(phaseY D.P z) * dx (ζ b) z + phaseX D.P z * dy (ζ b) z) +
                ∑ i ∈ t, V (D.zs i) * (-(phaseY D.P z) * dx (ζ i) z + phaseX D.P z * dy (ζ i) z) from
              funext fun _ => Finset.sum_insert hb]
            exact ((hiζ b).const_mul (V (D.zs b))).add iht
        have hrew : (fun z => ∑ i ∈ insert a s, V (D.zs i) * (-(phaseY D.P z) * dx (ζ i) z + phaseX D.P z * dy (ζ i) z)) =
            fun z => V (D.zs a) * (-(phaseY D.P z) * dx (ζ a) z + phaseX D.P z * dy (ζ a) z) +
              ∑ i ∈ s, V (D.zs i) * (-(phaseY D.P z) * dx (ζ i) z + phaseX D.P z * dy (ζ i) z) :=
          funext fun _ => Finset.sum_insert ha
        rw [hrew, integral_add hia his, integral_const_mul, Finset.sum_insert ha, ih]
    exact hind Finset.univ
  rw [hsum_eq] at hcl0
  have hrestr : ∫ z in Ω, (-(phaseY D.P z) * dx V z + phaseX D.P z * dy V z) =
      ∫ z, (-(phaseY D.P z) * dx V z + phaseX D.P z * dy V z) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      have hev : V =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hm => hz (hV.2.2.1 hm)
      have hx0 : dx V z = 0 := by rw [dx_eq_fderiv (hV.1.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp
      have hy0 : dy V z = 0 := by rw [dy_eq_fderiv (hV.1.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp
      simp [hx0, hy0]
  rw [hrestr, sub_eq_zero.mp hcl0]
  simp_rw [hwind]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

private lemma dir1_energy_eq {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {k a s q H Hε B_star : ℂ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hC : CoeffsOk Ω k a s q H) (hHε : ContDiff ℝ smTop Hε)
    (hHε_eq : ∀ z, Hε z = H z + ε * a z * B_star z)
    (hB_star_c : ContinuousOn B_star (closure Ω))
    (D : WeightData Ω) (hDχ : D.χ = fun z => ((1 + ε) * a z)⁻¹)
    {A₁ A₂ : ℂ → ℝ} (hA₁ : ContDiff ℝ smTop A₁) (hA₂ : ContDiff ℝ smTop A₂)
    (hP_ne_ae : ∀ᵐ z ∂(volume.restrict Ω), D.P z ≠ 0)
    (hcov_id : ∀ z : ℂ, D.P z ≠ 0 →
      ‖covX (D.P, A₁, A₂) z‖ ^ 2 = dx (fun w => ‖D.P w‖) z ^ 2 + ‖D.P z‖ ^ 2 * (phaseX D.P z - A₁ z) ^ 2 ∧
      ‖covY (D.P, A₁, A₂) z‖ ^ 2 = dy (fun w => ‖D.P w‖) z ^ 2 + ‖D.P z‖ ^ 2 * (phaseY D.P z - A₂ z) ^ 2)
    (hc_kf2_x : Continuous (fun z => k z * ‖D.P z‖ ^ 2 * (phaseX D.P z - A₁ z)))
    (hc_kf2_y : Continuous (fun z => k z * ‖D.P z‖ ^ 2 * (phaseY D.P z - A₂ z))) :
    let U : Field := (D.P, A₁, A₂)
    let f : ℂ → ℝ := fun z => ‖D.P z‖
    let Y_U : ℂ → ℝ := fun z => (1 + ε) * a z * B U z - Hε z
    let θx : ℂ → ℝ := fun z => phaseX D.P z - A₁ z
    let θy : ℂ → ℝ := fun z => phaseY D.P z - A₂ z
    (1 / 2) * (∫ z in Ω, (k z * (dx f z ^ 2 + dy f z ^ 2) + s z / 4 * (q z - f z ^ 2) ^ 2 +
        ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2)) +
      (1 / 2) * (∫ z in Ω, (D.χ z * Y_U z ^ 2 + k z * f z ^ 2 * (θx z ^ 2 + θy z ^ 2))) =
    energy Ω k a s q H U + (ε / 2) * ∫ z in Ω, a z * (B U z - B_star z) ^ 2 := by
  intro U f Y_U θx θy
  have hU_ok : okS U := ⟨D.hP_cd, hA₁, hA₂⟩
  have ha_pos : ∀ z ∈ closure Ω, 0 < a z := fun z hz => (hC.2.2.2.2.2 z hz).2.1
  have hk_pos : ∀ z ∈ closure Ω, 0 < k z := fun z hz => (hC.2.2.2.2.2 z hz).1
  have hY_U_c : ContinuousOn Y_U (closure Ω) :=
    ((continuous_const.mul hC.2.1.continuous).mul (contDiff_B hU_ok).continuous).continuousOn.sub hHε.continuous.continuousOn
  let g1 : ℂ → ℝ := fun z => k z * (dx f z ^ 2 + dy f z ^ 2) + s z / 4 * (q z - f z ^ 2) ^ 2 +
    ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2
  let g2 : ℂ → ℝ := fun z => D.χ z * Y_U z ^ 2 + k z * f z ^ 2 * (θx z ^ 2 + θy z ^ 2)
  have hpt_eq : ∀ z ∈ Ω, D.P z ≠ 0 →
      (g1 z + g2 z) / 2 = dens k a s q H U z + (ε / 2) * (a z * (B U z - B_star z) ^ 2) := fun z hzΩ hPz => by
    have hcv := hcov_id z hPz
    have hap : a z ≠ 0 := (ha_pos z (subset_closure hzΩ)).ne'
    have he1 : 1 + ε ≠ 0 := by linarith only [hε]
    dsimp [g1, g2, dens, Y_U]; rw [hDχ, hHε_eq, hcv.1, hcv.2]
    field_simp [hap, he1]; ring
  have hdom : IntegrableOn (fun z => k z * (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2)) Ω volume :=
    (hC.1.continuous.mul ((contDiff_covX hU_ok).continuous.norm.pow 2 |>.add
      ((contDiff_covY hU_ok).continuous.norm.pow 2))).continuousOn.integrableOn_compact hΩ.2.2.1 |>.mono_set subset_closure
  have hf_grad_eq : ∀ z, D.P z ≠ 0 → ∀ dir : ℂ, fderiv ℝ f z dir =
      ((D.P z).re * fderiv ℝ (fun w => (D.P w).re) z dir + (D.P z).im * fderiv ℝ (fun w => (D.P w).im) z dir) / f z :=
    fun z hPz dir => by
      have hf_d : DifferentiableAt ℝ f z := (D.hP_cd.differentiable smTop_ne_zero z).norm ℝ hPz
      have h1 : HasFDerivAt (fun w => f w ^ 2) ((2 * f z) • fderiv ℝ f z) z := by
        simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using hf_d.hasFDerivAt.pow 2
      have h2 : HasFDerivAt (fun w => (D.P w).re ^ 2 + (D.P w).im ^ 2)
          ((2 * (D.P z).re) • fderiv ℝ (fun w => (D.P w).re) z +
           (2 * (D.P z).im) • fderiv ℝ (fun w => (D.P w).im) z) z := by
        have ha : HasFDerivAt (fun w => (D.P w).re ^ 2) ((2 * (D.P z).re) • fderiv ℝ (fun w => (D.P w).re) z) z := by
          simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using
            ((contDiff_re D.hP_cd).differentiable smTop_ne_zero z).hasFDerivAt.pow 2
        have hb : HasFDerivAt (fun w => (D.P w).im ^ 2) ((2 * (D.P z).im) • fderiv ℝ (fun w => (D.P w).im) z) z := by
          simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using
            ((contDiff_im D.hP_cd).differentiable smTop_ne_zero z).hasFDerivAt.pow 2
        exact ha.add hb
      have heq_fn : (fun w => f w ^ 2) = fun w => (D.P w).re ^ 2 + (D.P w).im ^ 2 := funext fun w => by
        dsimp [f]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      rw [heq_fn] at h1
      have hval := congrArg (fun L : ℂ →L[ℝ] ℝ => L dir) (h1.unique h2)
      simp only [smul_apply, add_apply, smul_eq_mul] at hval
      rw [eq_div_iff (norm_ne_zero_iff.mpr hPz)]
      linarith only [hval]
  have hm_dxf : AEStronglyMeasurable (dx f) (volume.restrict Ω) := by
    refine ((((contDiff_re D.hP_cd).continuous.mul (contDiff_dx (contDiff_re D.hP_cd)).continuous).add
      ((contDiff_im D.hP_cd).continuous.mul (contDiff_dx (contDiff_im D.hP_cd)).continuous)).measurable.div
      D.hP_cd.continuous.norm.measurable).aestronglyMeasurable.congr (hP_ne_ae.mono fun z hPz => ?_)
    have hf_d : DifferentiableAt ℝ f z := (D.hP_cd.differentiable smTop_ne_zero z).norm ℝ hPz
    simp only [Pi.div_apply, Pi.add_apply, Pi.mul_apply]
    rw [dx_eq_fderiv hf_d, hf_grad_eq z hPz 1,
      ← dx_eq_fderiv ((contDiff_re D.hP_cd).differentiable smTop_ne_zero z),
      ← dx_eq_fderiv ((contDiff_im D.hP_cd).differentiable smTop_ne_zero z)]
  have hm_dyf : AEStronglyMeasurable (dy f) (volume.restrict Ω) := by
    refine ((((contDiff_re D.hP_cd).continuous.mul (contDiff_dy (contDiff_re D.hP_cd)).continuous).add
      ((contDiff_im D.hP_cd).continuous.mul (contDiff_dy (contDiff_im D.hP_cd)).continuous)).measurable.div
      D.hP_cd.continuous.norm.measurable).aestronglyMeasurable.congr (hP_ne_ae.mono fun z hPz => ?_)
    have hf_d : DifferentiableAt ℝ f z := (D.hP_cd.differentiable smTop_ne_zero z).norm ℝ hPz
    simp only [Pi.div_apply, Pi.add_apply, Pi.mul_apply]
    rw [dy_eq_fderiv hf_d, hf_grad_eq z hPz Complex.I,
      ← dy_eq_fderiv ((contDiff_re D.hP_cd).differentiable smTop_ne_zero z),
      ← dy_eq_fderiv ((contDiff_im D.hP_cd).differentiable smTop_ne_zero z)]
  have hg1_int : IntegrableOn g1 Ω volume := by
    have hi_k : IntegrableOn (fun z => k z * (dx f z ^ 2 + dy f z ^ 2)) Ω volume := by
      refine hdom.mono' (hC.1.continuous.aestronglyMeasurable.mul ((hm_dxf.pow 2).add (hm_dyf.pow 2))) ?_
      filter_upwards [ae_restrict_mem hΩ.1.measurableSet, hP_ne_ae] with z hzΩ hPz
      have hcv := hcov_id z hPz
      rw [Real.norm_of_nonneg (mul_nonneg (hk_pos z (subset_closure hzΩ)).le (by positivity)), hcv.1, hcv.2]
      nlinarith only [hk_pos z (subset_closure hzΩ), sq_nonneg (f z * θx z), sq_nonneg (f z * θy z)]
    have hi_pot : IntegrableOn (fun z => s z / 4 * (q z - f z ^ 2) ^ 2) Ω volume :=
      ((hC.2.2.1.continuous.div_const 4).mul ((hC.2.2.2.1.continuous.sub (D.hP_cd.continuous.norm.pow 2)).pow 2)).continuousOn.integrableOn_compact hΩ.2.2.1 |>.mono_set subset_closure
    have hi_c : IntegrableOn (fun z => ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2) Ω volume :=
      ((continuousOn_const.mul hC.2.1.continuous.continuousOn).mul
        ((hB_star_c.sub (hC.2.2.2.2.1.continuous.continuousOn.div hC.2.1.continuous.continuousOn fun z hz => (ha_pos z hz).ne')).pow 2)).integrableOn_compact hΩ.2.2.1 |>.mono_set subset_closure
    exact (hi_k.add hi_pot).add hi_c
  have hg2_int : IntegrableOn g2 Ω volume := by
    have h0 : IntegrableOn (fun z => D.χ z * Y_U z ^ 2) Ω volume :=
      (D.hχ_cd.continuous.continuousOn.mul (hY_U_c.pow 2)).integrableOn_compact hΩ.2.2.1 |>.mono_set subset_closure
    have h12 : IntegrableOn (fun z => k z * f z ^ 2 * (θx z ^ 2 + θy z ^ 2)) Ω volume := by
      have hm12 : AEStronglyMeasurable (fun z => k z * f z ^ 2 * (θx z ^ 2 + θy z ^ 2)) (volume.restrict Ω) :=
        ((((hc_kf2_x.pow 2).add (hc_kf2_y.pow 2)).measurable.div
          (hC.1.continuous.mul (D.hP_cd.continuous.norm.pow 2)).measurable).aestronglyMeasurable).congr (by
            filter_upwards [ae_restrict_mem hΩ.1.measurableSet, hP_ne_ae] with z hzΩ hPz
            change ((k z * f z ^ 2 * θx z) ^ 2 + (k z * f z ^ 2 * θy z) ^ 2) / (k z * f z ^ 2) =
              k z * f z ^ 2 * (θx z ^ 2 + θy z ^ 2)
            field_simp [(hk_pos z (subset_closure hzΩ)).ne', pow_ne_zero 2 (norm_ne_zero_iff.mpr hPz)])
      refine hdom.mono' hm12 ?_
      filter_upwards [ae_restrict_mem hΩ.1.measurableSet, hP_ne_ae] with z hzΩ hPz
      have hcv := hcov_id z hPz
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hk_pos z (subset_closure hzΩ)).le (sq_nonneg _)) (by positivity)), hcv.1, hcv.2]
      nlinarith only [hk_pos z (subset_closure hzΩ), sq_nonneg (dx f z), sq_nonneg (dy f z)]
    exact h0.add h12
  have hsplit_e : energy Ω k a s q H U + (ε / 2) * ∫ z in Ω, a z * (B U z - B_star z) ^ 2 =
      ∫ z in Ω, (dens k a s q H U z + (ε / 2) * (a z * (B U z - B_star z) ^ 2)) := by
    unfold energy
    have h1 : IntegrableOn (dens k a s q H U) Ω volume :=
      (((hC.1.continuous.mul ((contDiff_covX hU_ok).continuous.norm.pow 2 |>.add ((contDiff_covY hU_ok).continuous.norm.pow 2))).continuousOn.add
        (((hC.2.1.continuous.mul (contDiff_B hU_ok).continuous).sub hC.2.2.2.2.1.continuous).pow 2 |>.continuousOn.div
          hC.2.1.continuous.continuousOn fun z hz => (ha_pos z hz).ne')).add
        ((hC.2.2.1.continuous.div_const 4).mul ((hC.2.2.2.1.continuous.sub (D.hP_cd.continuous.norm.pow 2)).pow 2)).continuousOn).div_const 2
        |>.integrableOn_compact hΩ.2.2.1 |>.mono_set subset_closure
    have h2 : IntegrableOn (fun z => a z * (B U z - B_star z) ^ 2) Ω volume :=
      (hC.2.1.continuous.continuousOn.mul (((contDiff_B hU_ok).continuous.continuousOn.sub hB_star_c).pow 2)).integrableOn_compact hΩ.2.2.1 |>.mono_set subset_closure
    rw [← integral_const_mul, ← integral_add h1 (h2.const_mul (ε / 2))]
  have hcomb_g : ((1 / 2) * ∫ z in Ω, g1 z) + ((1 / 2) * ∫ z in Ω, g2 z) =
      (1 / 2) * ((∫ z in Ω, g1 z) + ∫ z in Ω, g2 z) := by ring
  change ((1 / 2) * ∫ z in Ω, g1 z) + ((1 / 2) * ∫ z in Ω, g2 z) = _
  rw [hsplit_e, hcomb_g, ← integral_add hg1_int hg2_int, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hΩ.1.measurableSet, hP_ne_ae] with z hzΩ hPz
  have hp := hpt_eq z hzΩ hPz
  linarith only [hp]

/-! ### Direction 1 of `MK2`: every smooth field of fixed modulus `‖D.P‖` dominates `π ‖Y_ε‖²` -/

theorem fixed_mod_lower_bound {Ω : Set ℂ} (hΩ : SmoothDom Ω)
    {k a s q H Hε B_star : ℂ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hC : CoeffsOk Ω k a s q H) (hHε : ContDiff ℝ smTop Hε)
    (hHε_eq : ∀ z, Hε z = H z + ε * a z * B_star z)
    (hB_star_c : ContinuousOn B_star (closure Ω))
    (D : WeightData Ω) (hDk : D.k = k) (hDχ : D.χ = fun z => ((1 + ε) * a z)⁻¹)
    (uH : XSub hΩ D)
    (huH : ∀ V : XSub hΩ D, @inner ℝ (XSub hΩ D) _ uH V = ∫ z, Hε z * comp0 V.1 z ∂μχ D)
    (d : Fin D.N → ℤ)
    (hopt : ∀ d' : Fin D.N → ℤ,
      ‖(∑ i, (d i : ℝ) • Gvec hΩ D i) - uH‖ ^ 2 ≤ ‖(∑ i, (d' i : ℝ) • Gvec hΩ D i) - uH‖ ^ 2)
    {A₁ A₂ : ℂ → ℝ} (hA₁ : ContDiff ℝ smTop A₁) (hA₂ : ContDiff ℝ smTop A₂) :
    let U : Field := (D.P, A₁, A₂)
    let f : ℂ → ℝ := fun z => ‖D.P z‖
    let C_const : ℝ := (1 / 2) * ∫ z in Ω,
      (k z * (dx f z ^ 2 + dy f z ^ 2) + s z / 4 * (q z - f z ^ 2) ^ 2 +
        ε / (1 + ε) * a z * (B_star z - H z / a z) ^ 2)
    C_const + Real.pi * ‖(∑ i, (d i : ℝ) • Gvec hΩ D i) - uH‖ ^ 2 ≤
      energy Ω k a s q H U + (ε / 2) * ∫ z in Ω, a z * (B U z - B_star z) ^ 2 := by
  intro U f C_const
  let m : Fin D.N → ℤ := fun i => if 0 < jacDet D.P (D.zs i) then 1 else -1
  let Y_U : ℂ → ℝ := fun z => (1 + ε) * a z * B U z - Hε z
  let θx : ℂ → ℝ := fun z => phaseX D.P z - A₁ z
  let θy : ℂ → ℝ := fun z => phaseY D.P z - A₂ z
  let c1 : ℂ → ℝ := fun z => -(k z * f z ^ 2 * θy z)
  let c2 : ℂ → ℝ := fun z => k z * f z ^ 2 * θx z
  let Zf : Fin 3 × ℂ → ℝ := fun p => match p.1 with
    | 0 => Y_U p.2 | 1 => c1 p.2 | 2 => c2 p.2
  have hU_ok : okS U := ⟨D.hP_cd, hA₁, hA₂⟩
  have ha_pos : ∀ z ∈ closure Ω, 0 < a z := fun z hz => (hC.2.2.2.2.2 z hz).2.1
  have hk_pos : ∀ z ∈ closure Ω, 0 < k z := fun z hz => (hC.2.2.2.2.2 z hz).1
  -- Pointwise identity `‖covX U z‖² = dx f z ^ 2 + f z ^ 2 * θx z ^ 2` for `D.P z ≠ 0`
  have hcov_id : ∀ z : ℂ, D.P z ≠ 0 →
      ‖covX U z‖ ^ 2 = dx f z ^ 2 + f z ^ 2 * θx z ^ 2 ∧
      ‖covY U z‖ ^ 2 = dy f z ^ 2 + f z ^ 2 * θy z ^ 2 := fun z hPz => by
    have hns : (D.P z).re ^ 2 + (D.P z).im ^ 2 = f z ^ 2 := by
      dsimp [f]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have hns_pos : 0 < f z ^ 2 := by rw [← hns]; exact lt_of_le_of_ne (by positivity) (normSq_ne_zero_of_ne hPz).symm
    have hf_d : DifferentiableAt ℝ f z := (D.hP_cd.differentiable smTop_ne_zero z).norm ℝ hPz
    have hsq_d : ∀ (d_u d_v : ℝ),
        let u := (D.P z).re; let v := (D.P z).im
        ((u * d_u + v * d_v) / f z) ^ 2 + f z ^ 2 * ((u * d_v - v * d_u) / (u ^ 2 + v ^ 2)) ^ 2 = d_u ^ 2 + d_v ^ 2 := by
      intro d_u d_v u v; change ((u * d_u + v * d_v) / f z) ^ 2 + f z ^ 2 * ((u * d_v - v * d_u) / ((D.P z).re ^ 2 + (D.P z).im ^ 2)) ^ 2 = d_u ^ 2 + d_v ^ 2
      have hns' : u ^ 2 + v ^ 2 = f z ^ 2 := hns
      have hfn : f z ≠ 0 := norm_ne_zero_iff.mpr hPz
      rw [hns]; field_simp [hfn]
      linear_combination (d_u ^ 2 + d_v ^ 2) * hns'
    have hre_d : ∀ (dir : ℂ), (fderiv ℝ D.P z dir).re = fderiv ℝ (fun w => (D.P w).re) z dir := fun dir => by
      have := (Complex.reCLM.hasFDerivAt.comp z (D.hP_cd.differentiable smTop_ne_zero z).hasFDerivAt).fderiv
      exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L dir) this).symm
    have him_d : ∀ (dir : ℂ), (fderiv ℝ D.P z dir).im = fderiv ℝ (fun w => (D.P w).im) z dir := fun dir => by
      have := (Complex.imCLM.hasFDerivAt.comp z (D.hP_cd.differentiable smTop_ne_zero z).hasFDerivAt).fderiv
      exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L dir) this).symm
    have hf_dir : ∀ (dir : ℂ), fderiv ℝ f z dir =
        ((D.P z).re * fderiv ℝ (fun w => (D.P w).re) z dir + (D.P z).im * fderiv ℝ (fun w => (D.P w).im) z dir) / f z :=
      fun dir => by
        have h1 : HasFDerivAt (fun w => f w ^ 2) ((2 * f z) • fderiv ℝ f z) z := by
          simpa [pow_one] using hf_d.hasFDerivAt.pow 2
        have h2 : HasFDerivAt (fun w => (D.P w).re ^ 2 + (D.P w).im ^ 2)
            ((2 * (D.P z).re) • fderiv ℝ (fun w => (D.P w).re) z +
             (2 * (D.P z).im) • fderiv ℝ (fun w => (D.P w).im) z) z := by
          have ha : HasFDerivAt (fun w => (D.P w).re ^ 2) ((2 * (D.P z).re) • fderiv ℝ (fun w => (D.P w).re) z) z := by
            simpa [pow_one] using ((contDiff_re D.hP_cd).differentiable smTop_ne_zero z).hasFDerivAt.pow 2
          have hb : HasFDerivAt (fun w => (D.P w).im ^ 2) ((2 * (D.P z).im) • fderiv ℝ (fun w => (D.P w).im) z) z := by
            simpa [pow_one] using ((contDiff_im D.hP_cd).differentiable smTop_ne_zero z).hasFDerivAt.pow 2
          exact ha.add hb
        have heq_fn : (fun w => f w ^ 2) = fun w => (D.P w).re ^ 2 + (D.P w).im ^ 2 := funext fun w => by
          dsimp [f]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        rw [heq_fn] at h1
        have := congrArg (fun L : ℂ →L[ℝ] ℝ => L dir) (h1.unique h2)
        simp only [smul_apply, add_apply, smul_eq_mul] at this
        have hf_pos : f z ≠ 0 := norm_ne_zero_iff.mpr hPz
        field_simp [hf_pos]; linarith
    constructor
    · have hcx : covX U z = ⟨dx (fun w => (D.P w).re) z + A₁ z * (D.P z).im,
          dx (fun w => (D.P w).im) z - A₁ z * (D.P z).re⟩ := by
        dsimp [covX, U]; rw [deriv_x_eq_fderiv (D.hP_cd.differentiable smTop_ne_zero z)]
        apply Complex.ext <;> simp [hre_d, him_d, dx_eq_fderiv ((contDiff_re D.hP_cd).differentiable smTop_ne_zero z),
          dx_eq_fderiv ((contDiff_im D.hP_cd).differentiable smTop_ne_zero z)] <;> ring
      rw [hcx, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, dx_eq_fderiv hf_d, hf_dir,
          ← dx_eq_fderiv ((contDiff_re D.hP_cd).differentiable smTop_ne_zero z),
          ← dx_eq_fderiv ((contDiff_im D.hP_cd).differentiable smTop_ne_zero z)]
      dsimp [θx, phaseX]
      have := hsq_d (dx (fun w => (D.P w).re) z + A₁ z * (D.P z).im) (dx (fun w => (D.P w).im) z - A₁ z * (D.P z).re)
      have heq_t : ((D.P z).re * (dx (fun w => (D.P w).im) z - A₁ z * (D.P z).re) -
          (D.P z).im * (dx (fun w => (D.P w).re) z + A₁ z * (D.P z).im)) / ((D.P z).re ^ 2 + (D.P z).im ^ 2) =
          ((D.P z).re * dx (fun w => (D.P w).im) z - (D.P z).im * dx (fun w => (D.P w).re) z) /
            ((D.P z).re ^ 2 + (D.P z).im ^ 2) - A₁ z := by
        field_simp [normSq_ne_zero_of_ne hPz]; ring
      have heq_r : (D.P z).re * (dx (fun w => (D.P w).re) z + A₁ z * (D.P z).im) +
          (D.P z).im * (dx (fun w => (D.P w).im) z - A₁ z * (D.P z).re) =
          (D.P z).re * dx (fun w => (D.P w).re) z + (D.P z).im * dx (fun w => (D.P w).im) z := by ring
      dsimp only at this; rw [heq_t, heq_r] at this; linarith
    · have hcy : covY U z = ⟨dy (fun w => (D.P w).re) z + A₂ z * (D.P z).im,
          dy (fun w => (D.P w).im) z - A₂ z * (D.P z).re⟩ := by
        dsimp [covY, U]; rw [deriv_y_eq_fderiv (D.hP_cd.differentiable smTop_ne_zero z)]
        apply Complex.ext <;> simp [hre_d, him_d, dy_eq_fderiv ((contDiff_re D.hP_cd).differentiable smTop_ne_zero z),
          dy_eq_fderiv ((contDiff_im D.hP_cd).differentiable smTop_ne_zero z)] <;> ring
      rw [hcy, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, dy_eq_fderiv hf_d, hf_dir,
          ← dy_eq_fderiv ((contDiff_re D.hP_cd).differentiable smTop_ne_zero z),
          ← dy_eq_fderiv ((contDiff_im D.hP_cd).differentiable smTop_ne_zero z)]
      dsimp [θy, phaseY]
      have := hsq_d (dy (fun w => (D.P w).re) z + A₂ z * (D.P z).im) (dy (fun w => (D.P w).im) z - A₂ z * (D.P z).re)
      have heq_t : ((D.P z).re * (dy (fun w => (D.P w).im) z - A₂ z * (D.P z).re) -
          (D.P z).im * (dy (fun w => (D.P w).re) z + A₂ z * (D.P z).im)) / ((D.P z).re ^ 2 + (D.P z).im ^ 2) =
          ((D.P z).re * dy (fun w => (D.P w).im) z - (D.P z).im * dy (fun w => (D.P w).re) z) /
            ((D.P z).re ^ 2 + (D.P z).im ^ 2) - A₂ z := by
        field_simp [normSq_ne_zero_of_ne hPz]; ring
      have heq_r : (D.P z).re * (dy (fun w => (D.P w).re) z + A₂ z * (D.P z).im) +
          (D.P z).im * (dy (fun w => (D.P w).im) z - A₂ z * (D.P z).re) =
          (D.P z).re * dy (fun w => (D.P w).re) z + (D.P z).im * dy (fun w => (D.P w).im) z := by ring
      dsimp only at this; rw [heq_t, heq_r] at this; linarith
  -- Membership `Zf ∈ L²(μtot D)`!
  have hP_ne_ae : ∀ᵐ z ∂(volume.restrict Ω), D.P z ≠ 0 := by
    have hzero : volume (Set.range D.zs) = 0 := (Set.finite_range D.zs).measure_zero volume
    have hcompl : ∀ᵐ z ∂(volume.restrict Ω), z ∉ Set.range D.zs :=
      ae_iff.mpr (le_antisymm ((Measure.restrict_apply_le _ _).trans (by
        rw [show {a | ¬a ∉ Set.range D.zs} = Set.range D.zs from by ext; simp, hzero])) bot_le)
    filter_upwards [ae_restrict_mem hΩ.1.measurableSet, hcompl] with z hzΩ hznz
    by_cases hfar : ∀ i, D.r ≤ dist z (D.zs i)
    · exact norm_pos_iff.mp (lt_of_lt_of_le D.hc_f_pos (D.hP_far z (subset_closure hzΩ) hfar))
    · push Not at hfar; obtain ⟨i, hi⟩ := hfar
      have hlo := (D.hP_near i z (Metric.mem_closedBall.mpr hi.le)).1
      exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos D.hc_lo_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hznz ⟨i, h.symm⟩))) hlo)
  have hY_U_c : ContinuousOn Y_U (closure Ω) :=
    ((continuous_const.mul hC.2.1.continuous).mul (contDiff_B hU_ok).continuous).continuousOn.sub hHε.continuous.continuousOn
  have hY_l2 : MemLp Y_U 2 (μχ D) := by
    have : IsFiniteMeasure (μχ D) := isFiniteMeasure_μχ hΩ D
    obtain ⟨M, hM⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hY_U_c
    have hae_Ω : ∀ᵐ z ∂μχ D, z ∈ Ω := by
      unfold μχ; exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hΩ.1.measurableSet)
    exact MemLp.of_bound
      ((continuous_const.mul hC.2.1.continuous |>.mul (contDiff_B hU_ok).continuous).sub hHε.continuous).aestronglyMeasurable
      (max M 0) (hae_Ω.mono fun z hz => (hM z (subset_closure hz)).trans (le_max_left _ _))
  have hc_sq_w : ∀ z ∈ closure Ω, D.P z ≠ 0 →
      c1 z ^ 2 * wFun D z = k z * f z ^ 2 * θy z ^ 2 ∧
      c2 z ^ 2 * wFun D z = k z * f z ^ 2 * θx z ^ 2 := fun z hz hPz => by
    have hkn : k z ≠ 0 := (hk_pos z hz).ne'
    have hfn : f z ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hPz)
    dsimp [c1, c2, wFun]; rw [hDk]; constructor <;> (field_simp [hkn, hfn]; ring)
  have hc_kf2_x : Continuous (fun z => k z * f z ^ 2 * θx z) := by
    have heq : (fun z => k z * f z ^ 2 * θx z) = fun z =>
        k z * ((D.P z).re * dx (fun w => (D.P w).im) z - (D.P z).im * dx (fun w => (D.P w).re) z - f z ^ 2 * A₁ z) :=
      funext fun z => by
        dsimp [θx, phaseX]; by_cases hPz : D.P z = 0
        · simp [f, hPz]
        · have hns : (D.P z).re ^ 2 + (D.P z).im ^ 2 = f z ^ 2 := by
            dsimp [f]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
          have hf2 : f z ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hPz)
          rw [hns, mul_assoc, mul_sub, mul_div_cancel₀ _ hf2]
    rw [heq]
    exact hC.1.continuous.mul
      ((((contDiff_re D.hP_cd).continuous.mul (contDiff_dx (contDiff_im D.hP_cd)).continuous).sub
        ((contDiff_im D.hP_cd).continuous.mul (contDiff_dx (contDiff_re D.hP_cd)).continuous)).sub
        ((D.hP_cd.continuous.norm.pow 2).mul hA₁.continuous))
  have hc_kf2_y : Continuous (fun z => k z * f z ^ 2 * θy z) := by
    have heq : (fun z => k z * f z ^ 2 * θy z) = fun z =>
        k z * ((D.P z).re * dy (fun w => (D.P w).im) z - (D.P z).im * dy (fun w => (D.P w).re) z - f z ^ 2 * A₂ z) :=
      funext fun z => by
        dsimp [θy, phaseY]; by_cases hPz : D.P z = 0
        · simp [f, hPz]
        · have hns : (D.P z).re ^ 2 + (D.P z).im ^ 2 = f z ^ 2 := by
            dsimp [f]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
          have hf2 : f z ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hPz)
          rw [hns, mul_assoc, mul_sub, mul_div_cancel₀ _ hf2]
    rw [heq]
    exact hC.1.continuous.mul
      ((((contDiff_re D.hP_cd).continuous.mul (contDiff_dy (contDiff_im D.hP_cd)).continuous).sub
        ((contDiff_im D.hP_cd).continuous.mul (contDiff_dy (contDiff_re D.hP_cd)).continuous)).sub
        ((D.hP_cd.continuous.norm.pow 2).mul hA₂.continuous))
  have hkf2_bd : ∀ (i : Fin 2), ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closure Ω,
      k z * f z ^ 2 * (if i = 0 then θy z ^ 2 else θx z ^ 2) ≤ M := fun i => by
    obtain ⟨Mcov, hMcov⟩ := hΩ.2.2.1.exists_bound_of_continuousOn
      (hC.1.continuous.mul ((contDiff_covX hU_ok).continuous.norm.pow 2 |>.add
        ((contDiff_covY hU_ok).continuous.norm.pow 2))).continuousOn
    refine ⟨max Mcov 0, le_max_right _ _, fun z hz => ?_⟩
    by_cases hPz : D.P z = 0
    · simp [f, hPz]
    · have hcv := hcov_id z hPz
      have hk_nn := (hk_pos z hz).le
      have hbd : |k z * (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2)| ≤ max Mcov 0 :=
        (show |k z * (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2)| ≤ Mcov from by simpa [Real.norm_eq_abs] using hMcov z hz).trans (le_max_left _ _)
      have htot : k z * (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2) ≤ max Mcov 0 := (le_abs_self _).trans hbd
      fin_cases i
      · change k z * f z ^ 2 * θy z ^ 2 ≤ max Mcov 0; rw [hcv.2] at htot
        nlinarith only [htot, hk_nn, sq_nonneg ‖covX U z‖, sq_nonneg (dy f z)]
      · change k z * f z ^ 2 * θx z ^ 2 ≤ max Mcov 0; rw [hcv.1] at htot
        nlinarith only [htot, hk_nn, sq_nonneg ‖covY U z‖, sq_nonneg (dx f z)]
  have hc1_l2 : MemLp c1 2 (μw D) := by
    obtain ⟨M1, hM1_nn, hM1⟩ := hkf2_bd 0
    have hmeas : AEStronglyMeasurable c1 (μw D) := hc_kf2_y.neg.aestronglyMeasurable
    have hvolΩ : volume Ω < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) hΩ.2.2.1.measure_lt_top
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hmeas]
    have hlt : ∫⁻ z, ‖c1 z‖ₑ ^ (2 : ℝ) ∂μw D ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ * M1) * volume Ω := by
      have hmc1 : Measurable c1 := hc_kf2_y.neg.measurable
      unfold μw; rw [lintegral_withDensity_eq_lintegral_mul₀
        ((measurable_wFun D).const_mul _ |>.ennreal_ofReal).aemeasurable
        (hmc1.eNorm.aemeasurable.pow_const _)]
      calc ∫⁻ z in Ω, ENNReal.ofReal ((2 * Real.pi)⁻¹ * wFun D z) * ‖c1 z‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ _z in Ω, ENNReal.ofReal ((2 * Real.pi)⁻¹ * M1) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem hΩ.1.measurableSet, hP_ne_ae] with z hzΩ hPz
            have hw_nn : 0 ≤ wFun D z := inv_nonneg.mpr (mul_nonneg (by rw [hDk]; exact (hk_pos z (subset_closure hzΩ)).le) (sq_nonneg _))
            rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
                ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hcw := (hc_sq_w z (subset_closure hzΩ) hPz).1
            have hb := hM1 z (subset_closure hzΩ); simp at hb
            have hrw : ((↑(2 : ℕ) : ℝ) * Real.pi)⁻¹ * wFun D z * c1 z ^ 2 = (2 * Real.pi)⁻¹ * (c1 z ^ 2 * wFun D z) := by
              push_cast; ring
            rw [hrw, hcw]; push_cast
            exact mul_le_mul_of_nonneg_left hb (by positivity)
        _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * M1) * volume Ω := by simp
    exact lt_of_le_of_lt hlt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvolΩ)
  have hc2_l2 : MemLp c2 2 (μw D) := by
    obtain ⟨M2, hM2_nn, hM2⟩ := hkf2_bd 1
    have hmeas : AEStronglyMeasurable c2 (μw D) := hc_kf2_x.aestronglyMeasurable
    have hvolΩ : volume Ω < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) hΩ.2.2.1.measure_lt_top
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hmeas]
    have hlt : ∫⁻ z, ‖c2 z‖ₑ ^ (2 : ℝ) ∂μw D ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ * M2) * volume Ω := by
      unfold μw; rw [lintegral_withDensity_eq_lintegral_mul₀
        ((measurable_wFun D).const_mul _ |>.ennreal_ofReal).aemeasurable
        (hc_kf2_x.measurable.eNorm.aemeasurable.pow_const _)]
      calc ∫⁻ z in Ω, ENNReal.ofReal ((2 * Real.pi)⁻¹ * wFun D z) * ‖c2 z‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ _z in Ω, ENNReal.ofReal ((2 * Real.pi)⁻¹ * M2) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem hΩ.1.measurableSet, hP_ne_ae] with z hzΩ hPz
            have hw_nn : 0 ≤ wFun D z := inv_nonneg.mpr (mul_nonneg (by rw [hDk]; exact (hk_pos z (subset_closure hzΩ)).le) (sq_nonneg _))
            rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
                ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have hcw := (hc_sq_w z (subset_closure hzΩ) hPz).2
            have hb := hM2 z (subset_closure hzΩ); simp at hb
            have hrw : ((↑(2 : ℕ) : ℝ) * Real.pi)⁻¹ * wFun D z * c2 z ^ 2 = (2 * Real.pi)⁻¹ * (c2 z ^ 2 * wFun D z) := by
              push_cast; ring
            rw [hrw, hcw]; push_cast
            exact mul_le_mul_of_nonneg_left hb (by positivity)
        _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * M2) * volume Ω := by simp
    exact lt_of_le_of_lt hlt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvolΩ)
  have hZf_l2 : MemLp Zf 2 (μtot D) := by
    have hm0 : Measurable Y_U := ((continuous_const.mul hC.2.1.continuous).mul (contDiff_B hU_ok).continuous).sub hHε.continuous |>.measurable
    have hm1 : Measurable c1 := hc_kf2_y.neg.measurable
    have hm2 : Measurable c2 := hc_kf2_x.measurable
    have hmZ : Measurable Zf := fun s hs => by
      have hdecomp : Zf ⁻¹' s =
          ({0} ×ˢ (Y_U ⁻¹' s)) ∪ ({1} ×ˢ (c1 ⁻¹' s)) ∪ ({2} ×ˢ (c2 ⁻¹' s)) := by
        ext ⟨i, z⟩; fin_cases i <;> simp [Zf]
      rw [hdecomp]
      exact (((measurableSet_singleton _).prod (hm0 hs)).union ((measurableSet_singleton _).prod (hm1 hs))).union
        ((measurableSet_singleton _).prod (hm2 hs))
    have hZf_m : AEStronglyMeasurable Zf (μtot D) := hmZ.aestronglyMeasurable
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hZf_m]
    unfold μtot
    rw [lintegral_add_measure, lintegral_add_measure,
        lintegral_map' (hmZ.eNorm.aemeasurable.pow_const _) measurable_prodMk_left.aemeasurable,
        lintegral_map' (hmZ.eNorm.aemeasurable.pow_const _) measurable_prodMk_left.aemeasurable,
        lintegral_map' (hmZ.eNorm.aemeasurable.pow_const _) measurable_prodMk_left.aemeasurable]
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm0.aestronglyMeasurable).mp hY_l2
    · exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm1.aestronglyMeasurable).mp hc1_l2
    · exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm2.aestronglyMeasurable).mp hc2_l2
  let Z_U : HSpace D := hZf_l2.toLp Zf
  have hZ_coe : ∀ (i : Fin 3) (μ : Measure ℂ), μ.map (Prod.mk i) ≤ μtot D →
      (fun z => Z_U (i, z)) =ᵐ[μ] fun z => Zf (i, z) := fun i μ hle =>
    (QuasiMeasurePreserving.mk measurable_prodMk_left.aemeasurable hle.absolutelyContinuous).ae hZf_l2.coeFn_toLp
  have hZ0 : comp0 Z_U =ᵐ[μχ D] Y_U := hZ_coe 0 (μχ D) ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl))
  have hZ1 : comp1 Z_U =ᵐ[μw D] c1 := hZ_coe 1 (μw D) ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl))
  have hZ2 : comp2 Z_U =ᵐ[μw D] c2 := hZ_coe 2 (μw D) (Measure.le_add_left le_rfl)
  -- Check `⟪Z_U, embedTest V⟫ = ⟪∑ m_i Gvec_i - uH, embedTest V⟫` for every `IsTestFun D V`!
  let W_m : XSub hΩ D := (∑ i : Fin D.N, (m i : ℝ) • Gvec hΩ D i) - uH
  have hpair : ∀ (V : ℂ → ℝ) (hV : IsTestFun D V),
      @inner ℝ (HSpace D) _ Z_U (embedTest hΩ D V hV) =
      @inner ℝ (HSpace D) _ W_m.1 (embedTest hΩ D V hV) := fun V hV => by
    have hV_mem : embedTest hΩ D V hV ∈ XSub hΩ D :=
      Submodule.le_topologicalClosure _ (show embedTest hΩ D V hV ∈ testSub hΩ D from ⟨V, hV, rfl⟩)
    let Vsub : XSub hΩ D := ⟨embedTest hΩ D V hV, hV_mem⟩
    have hrhs : @inner ℝ (HSpace D) _ W_m.1 (embedTest hΩ D V hV) =
        (∑ i : Fin D.N, (m i : ℝ) * V (D.zs i)) - ∫ z, Hε z * V z ∂μχ D := by
      change @inner ℝ (XSub hΩ D) _ ((∑ i, (m i : ℝ) • Gvec hΩ D i) - uH) Vsub = _
      rw [inner_sub_left, huH]
      have h1 : @inner ℝ (XSub hΩ D) _ (∑ i : Fin D.N, (m i : ℝ) • Gvec hΩ D i) Vsub =
          ∑ i : Fin D.N, (m i : ℝ) * V (D.zs i) := by
        change @inner ℝ (HSpace D) _ ((∑ i : Fin D.N, (m i : ℝ) • Gvec hΩ D i).1) (embedTest hΩ D V hV) = _
        rw [show (∑ i : Fin D.N, (m i : ℝ) • Gvec hΩ D i).1 = ∑ i : Fin D.N, (m i : ℝ) • (Gvec hΩ D i).1 from
          by change (XSub hΩ D).subtype _ = _; rw [map_sum]; rfl, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_smul_left]; congr 1
        change @inner ℝ (XSub hΩ D) _ (Gvec hΩ D i) Vsub = V (D.zs i)
        rw [inner_Gvec]; exact evalCLM_embedTest hΩ D i hV
      rw [h1]; congr 1
      exact integral_congr_ae ((QuasiMeasurePreserving.mk measurable_prodMk_left.aemeasurable
        ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)).absolutelyContinuous).ae
        (memLp_packGrad hΩ D hV).coeFn_toLp |>.mono fun z hz => by
          change Hε z * (memLp_packGrad hΩ D hV).toLp (packGrad V) (0, z) = Hε z * V z
          rw [hz]; rfl)
    have hlhs : @inner ℝ (HSpace D) _ Z_U (embedTest hΩ D V hV) =
        (2 * Real.pi)⁻¹ * (∫ z in Ω, (-(phaseY D.P z) * dx V z + phaseX D.P z * dy V z)) -
        ∫ z, Hε z * V z ∂μχ D := by
      rw [inner_HSpace_eq_sum]
      have hE0 : comp0 (embedTest hΩ D V hV) =ᵐ[μχ D] V :=
        (QuasiMeasurePreserving.mk measurable_prodMk_left.aemeasurable
          ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)).absolutelyContinuous).ae
          (memLp_packGrad hΩ D hV).coeFn_toLp
      have hE1 : comp1 (embedTest hΩ D V hV) =ᵐ[μw D] dx V :=
        (QuasiMeasurePreserving.mk measurable_prodMk_left.aemeasurable
          ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)).absolutelyContinuous).ae
          (memLp_packGrad hΩ D hV).coeFn_toLp
      have hE2 : comp2 (embedTest hΩ D V hV) =ᵐ[μw D] dy V :=
        (QuasiMeasurePreserving.mk measurable_prodMk_left.aemeasurable
          (Measure.le_add_left le_rfl).absolutelyContinuous).ae
          (memLp_packGrad hΩ D hV).coeFn_toLp
      have ht0 : ∫ z, comp0 Z_U z * comp0 (embedTest hΩ D V hV) z ∂μχ D =
          (2 * Real.pi)⁻¹ * (∫ z in Ω, B U z * V z) - ∫ z, Hε z * V z ∂μχ D := by
        have hcongr0 : ∫ z, comp0 Z_U z * comp0 (embedTest hΩ D V hV) z ∂μχ D = ∫ z, Y_U z * V z ∂μχ D :=
          integral_congr_ae (hZ0.mp (hE0.mono fun z h1 h2 => by dsimp only; rw [h2, h1]))
        rw [hcongr0]
        have hiB : Integrable (fun z => ((1 + ε) * a z * B U z) * V z) (μχ D) := by
          have : IsFiniteMeasure (μχ D) := isFiniteMeasure_μχ hΩ D
          have hcB : Continuous (fun z => ((1 + ε) * a z * B U z) * V z) :=
            ((continuous_const.mul hC.2.1.continuous).mul (contDiff_B hU_ok).continuous).mul hV.1.continuous
          obtain ⟨MB, hMB⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hcB.continuousOn
          have hae_Ω : ∀ᵐ z ∂μχ D, z ∈ Ω := by
            unfold μχ; exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hΩ.1.measurableSet)
          exact Integrable.of_bound hcB.aestronglyMeasurable (max MB 0)
            (hae_Ω.mono fun z hz => (hMB z (subset_closure hz)).trans (le_max_left _ _))
        have hiH : Integrable (fun z => Hε z * V z) (μχ D) := by
          have : IsFiniteMeasure (μχ D) := isFiniteMeasure_μχ hΩ D
          have hcH : Continuous (fun z => Hε z * V z) := hHε.continuous.mul hV.1.continuous
          obtain ⟨MH, hMH⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hcH.continuousOn
          have hae_Ω : ∀ᵐ z ∂μχ D, z ∈ Ω := by
            unfold μχ; exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hΩ.1.measurableSet)
          exact Integrable.of_bound hcH.aestronglyMeasurable (max MH 0)
            (hae_Ω.mono fun z hz => (hMH z (subset_closure hz)).trans (le_max_left _ _))
        rw [show (fun z => Y_U z * V z) = fun z => ((1 + ε) * a z * B U z) * V z - Hε z * V z from
          funext fun _ => by dsimp [Y_U]; ring, integral_sub hiB hiH]
        have hB_eq : ∫ z, ((1 + ε) * a z * B U z) * V z ∂μχ D = (2 * Real.pi)⁻¹ * ∫ z in Ω, B U z * V z := by
          rw [integral_chi_mul_eq_μχ hΩ D]
          apply congrArg ((2 * Real.pi)⁻¹ * ·)
          refine setIntegral_congr_fun hΩ.1.measurableSet fun z hz => ?_
          rw [hDχ]; dsimp only
          have hpos : (1 + ε) * a z ≠ 0 := (mul_pos (by linarith only [hε]) (ha_pos z (subset_closure hz))).ne'
          have ha0 : a z ≠ 0 := (ha_pos z (subset_closure hz)).ne'
          field_simp [hpos, ha0]
        rw [hB_eq]
      have ht1 : ∫ z, comp1 Z_U z * comp1 (embedTest hΩ D V hV) z ∂μw D =
          (2 * Real.pi)⁻¹ * ∫ z in Ω, -(θy z) * dx V z := by
        have hcongr1 : ∫ z, comp1 Z_U z * comp1 (embedTest hΩ D V hV) z ∂μw D = ∫ z, c1 z * dx V z ∂μw D :=
          integral_congr_ae (hZ1.mp (hE1.mono fun z h1 h2 => by dsimp only; rw [h2, h1]))
        rw [hcongr1]
        unfold μw; rw [integral_withDensity_eq_integral_toReal_smul
          ((measurable_wFun D).const_mul _ |>.ennreal_ofReal)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem hΩ.1.measurableSet, hP_ne_ae] with z hzΩ hPz
        have hw_nn : 0 ≤ (2 * Real.pi)⁻¹ * wFun D z :=
          mul_nonneg (by positivity) (inv_nonneg.mpr (mul_nonneg (by rw [hDk]; exact (hk_pos z (subset_closure hzΩ)).le) (sq_nonneg _)))
        rw [smul_eq_mul, ENNReal.toReal_ofReal hw_nn]
        dsimp [c1, wFun]; rw [hDk]
        have hkn : k z ≠ 0 := (hk_pos z (subset_closure hzΩ)).ne'
        have hfn : f z ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hPz)
        field_simp [hkn, hfn]; ring
      have ht2 : ∫ z, comp2 Z_U z * comp2 (embedTest hΩ D V hV) z ∂μw D =
          (2 * Real.pi)⁻¹ * ∫ z in Ω, θx z * dy V z := by
        have hcongr2 : ∫ z, comp2 Z_U z * comp2 (embedTest hΩ D V hV) z ∂μw D = ∫ z, c2 z * dy V z ∂μw D :=
          integral_congr_ae (hZ2.mp (hE2.mono fun z h1 h2 => by dsimp only; rw [h2, h1]))
        rw [hcongr2]
        unfold μw; rw [integral_withDensity_eq_integral_toReal_smul
          ((measurable_wFun D).const_mul _ |>.ennreal_ofReal)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem hΩ.1.measurableSet, hP_ne_ae] with z hzΩ hPz
        have hw_nn : 0 ≤ (2 * Real.pi)⁻¹ * wFun D z :=
          mul_nonneg (by positivity) (inv_nonneg.mpr (mul_nonneg (by rw [hDk]; exact (hk_pos z (subset_closure hzΩ)).le) (sq_nonneg _)))
        rw [smul_eq_mul, ENNReal.toReal_ofReal hw_nn]
        dsimp [c2, wFun]; rw [hDk]
        have hkn : k z ≠ 0 := (hk_pos z (subset_closure hzΩ)).ne'
        have hfn : f z ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hPz)
        field_simp [hkn, hfn]; ring
      rw [ht0, ht1, ht2]
      have hBV : ∫ z in Ω, B U z * V z = ∫ z in Ω, (-(A₂ z) * dx V z + A₁ z * dy V z) := by
        have hfr0 : ∀ z ∈ frontier Ω, V z = 0 := fun z hz =>
          image_eq_zero_of_notMem_tsupport fun hm => hz.2 (by rw [hΩ.1.interior_eq]; exact hV.2.2.1 hm)
        have hiA2 : IntegrableOn (fun z => dx A₂ z * V z) Ω volume :=
          ((contDiff_dx hA₂).continuous.mul hV.1.continuous).continuousOn.integrableOn_compact hΩ.2.2.1 |>.mono_set subset_closure
        have hiA1 : IntegrableOn (fun z => dy A₁ z * V z) Ω volume :=
          ((contDiff_dy hA₁).continuous.mul hV.1.continuous).continuousOn.integrableOn_compact hΩ.2.2.1 |>.mono_set subset_closure
        have hiA2' : IntegrableOn (fun z => -(A₂ z * dx V z)) Ω volume :=
          (hA₂.continuous.mul (contDiff_dx hV.1).continuous).neg.continuousOn.integrableOn_compact hΩ.2.2.1 |>.mono_set subset_closure
        have hiA1' : IntegrableOn (fun z => A₁ z * dy V z) Ω volume :=
          (hA₁.continuous.mul (contDiff_dy hV.1).continuous).continuousOn.integrableOn_compact hΩ.2.2.1 |>.mono_set subset_closure
        calc ∫ z in Ω, B U z * V z
            = (∫ z in Ω, dx A₂ z * V z) - ∫ z in Ω, dy A₁ z * V z := by
                rw [← integral_sub hiA2 hiA1]; refine setIntegral_congr_fun hΩ.1.measurableSet fun _ _ => by dsimp [B]; ring
          _ = -(∫ z in Ω, A₂ z * dx V z) + ∫ z in Ω, A₁ z * dy V z := by
                have hix := integral_mul_dx_eq_neg hΩ hA₂ hV.1 (fun z hz => by rw [hfr0 z hz, mul_zero])
                have hiy := integral_mul_dy_eq_neg hΩ hA₁ hV.1 (fun z hz => by rw [hfr0 z hz, mul_zero])
                linarith only [hix, hiy]
          _ = ∫ z in Ω, (-(A₂ z) * dx V z + A₁ z * dy V z) := by
                rw [← integral_neg, ← integral_add hiA2' hiA1']; refine setIntegral_congr_fun hΩ.1.measurableSet fun _ _ => by ring
      have hphase_int : IntegrableOn (fun z => -(phaseY D.P z) * dx V z + phaseX D.P z * dy V z) Ω volume := by
        choose ρf hρf_pos hρf_c using hV.2.2.2
        let K := tsupport V \ ⋃ i : Fin D.N, Metric.ball (D.zs i) (ρf i)
        have hKc : IsCompact K := hV.2.1.isCompact.of_isClosed_subset
          ((isClosed_tsupport V).sdiff (isOpen_iUnion fun _ => Metric.isOpen_ball)) Set.sdiff_subset
        have hK_sub : K ⊆ Ω := fun z hz => hV.2.2.1 hz.1
        have heq_i : Set.EqOn (fun z => -(phaseY D.P z) * dx V z + phaseX D.P z * dy V z)
            (K.indicator (fun z => -(phaseY D.P z) * dx V z + phaseX D.P z * dy V z)) Ω := fun z _ => by
          by_cases hz : z ∈ K
          · simp [hz]
          · by_cases hts : z ∈ tsupport V
            · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (by by_contra hn; exact hz ⟨hts, hn⟩)
              have hev : V =ᶠ[nhds z] fun _ => V (D.zs i) := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hi) (hρf_c i)
              have hx0 : dx V z = 0 := by rw [dx_eq_fderiv (hV.1.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp
              have hy0 : dy V z = 0 := by rw [dy_eq_fderiv (hV.1.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp
              simp [hz, hx0, hy0]
            · have hev : V =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp hts
              have hx0 : dx V z = 0 := by rw [dx_eq_fderiv (hV.1.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp
              have hy0 : dy V z = 0 := by rw [dy_eq_fderiv (hV.1.differentiable smTop_ne_zero z), hev.fderiv_eq]; simp
              simp [hz, hx0, hy0]
        refine ((ContinuousOn.integrableOn_compact hKc fun z hz => ?_).integrable_indicator
          hKc.isClosed.measurableSet).integrableOn.congr_fun heq_i.symm hΩ.1.measurableSet
        have hPne : D.P z ≠ 0 := by
          by_cases hfar : ∀ i, D.r ≤ dist z (D.zs i)
          · exact norm_pos_iff.mp (lt_of_lt_of_le D.hc_f_pos (D.hP_far z (subset_closure (hK_sub hz)) hfar))
          · push Not at hfar; obtain ⟨i, hi⟩ := hfar
            have hne : z - D.zs i ≠ 0 := sub_ne_zero.mpr fun h => by
              subst h; exact hz.2 (Set.mem_iUnion.mpr ⟨i, Metric.mem_ball_self (hρf_pos i)⟩)
            exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos D.hc_lo_pos (norm_pos_iff.mpr hne)) (D.hP_near i z (Metric.mem_closedBall.mpr hi.le)).1)
        exact (((phaseY_contDiffAt D.hP_cd hPne).continuousAt.neg.mul (contDiff_dx hV.1).continuous.continuousAt).add
          ((phaseX_contDiffAt D.hP_cd hPne).continuousAt.mul (contDiff_dy hV.1).continuous.continuousAt)).continuousWithinAt
      have hA_int1 : IntegrableOn (fun z => -(A₂ z) * dx V z) Ω volume :=
        (hA₂.continuous.neg.mul (contDiff_dx hV.1).continuous).continuousOn.integrableOn_compact hΩ.2.2.1 |>.mono_set subset_closure
      have hA_int2 : IntegrableOn (fun z => A₁ z * dy V z) Ω volume :=
        (hA₁.continuous.mul (contDiff_dy hV.1).continuous).continuousOn.integrableOn_compact hΩ.2.2.1 |>.mono_set subset_closure
      have hθ1 : IntegrableOn (fun z => -(θy z) * dx V z) Ω volume := by
        have hp1 : IntegrableOn (fun z => -(phaseY D.P z) * dx V z) Ω volume := by
          choose ρf hρf_pos hρf_c using hV.2.2.2
          let K := tsupport V \ ⋃ i : Fin D.N, Metric.ball (D.zs i) (ρf i)
          have hKc : IsCompact K := hV.2.1.isCompact.of_isClosed_subset
            ((isClosed_tsupport V).sdiff (isOpen_iUnion fun _ => Metric.isOpen_ball)) Set.sdiff_subset
          have heq_i : Set.EqOn (fun z => -(phaseY D.P z) * dx V z) (K.indicator (fun z => -(phaseY D.P z) * dx V z)) Ω := fun z _ => by
            by_cases hz : z ∈ K
            · simp [hz]
            · by_cases hts : z ∈ tsupport V
              · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (by by_contra hn; exact hz ⟨hts, hn⟩)
                have hev : V =ᶠ[nhds z] fun _ => V (D.zs i) := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hi) (hρf_c i)
                simp [hz, dx_eq_fderiv (hV.1.differentiable smTop_ne_zero z), hev.fderiv_eq]
              · simp [hz, dx_eq_fderiv (hV.1.differentiable smTop_ne_zero z), (notMem_tsupport_iff_eventuallyEq.mp hts).fderiv_eq]
          refine ((ContinuousOn.integrableOn_compact hKc fun z hz => ?_).integrable_indicator
            hKc.isClosed.measurableSet).integrableOn.congr_fun heq_i.symm hΩ.1.measurableSet
          have hPne : D.P z ≠ 0 := by
            by_cases hfar : ∀ i, D.r ≤ dist z (D.zs i)
            · exact norm_pos_iff.mp (lt_of_lt_of_le D.hc_f_pos (D.hP_far z (subset_closure (hV.2.2.1 hz.1)) hfar))
            · push Not at hfar; obtain ⟨i, hi⟩ := hfar
              exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos D.hc_lo_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => by
                subst h; exact hz.2 (Set.mem_iUnion.mpr ⟨i, Metric.mem_ball_self (hρf_pos i)⟩)))) (D.hP_near i z (Metric.mem_closedBall.mpr hi.le)).1)
          exact ((phaseY_contDiffAt D.hP_cd hPne).continuousAt.neg.mul (contDiff_dx hV.1).continuous.continuousAt).continuousWithinAt
        exact (hp1.sub hA_int1).congr_fun (fun _ _ => by dsimp [θy]; ring) hΩ.1.measurableSet
      have hθ2 : IntegrableOn (fun z => θx z * dy V z) Ω volume := by
        have hp2 : IntegrableOn (fun z => phaseX D.P z * dy V z) Ω volume := by
          choose ρf hρf_pos hρf_c using hV.2.2.2
          let K := tsupport V \ ⋃ i : Fin D.N, Metric.ball (D.zs i) (ρf i)
          have hKc : IsCompact K := hV.2.1.isCompact.of_isClosed_subset
            ((isClosed_tsupport V).sdiff (isOpen_iUnion fun _ => Metric.isOpen_ball)) Set.sdiff_subset
          have heq_i : Set.EqOn (fun z => phaseX D.P z * dy V z) (K.indicator (fun z => phaseX D.P z * dy V z)) Ω := fun z _ => by
            by_cases hz : z ∈ K
            · simp [hz]
            · by_cases hts : z ∈ tsupport V
              · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (by by_contra hn; exact hz ⟨hts, hn⟩)
                have hev : V =ᶠ[nhds z] fun _ => V (D.zs i) := Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hi) (hρf_c i)
                simp [hz, dy_eq_fderiv (hV.1.differentiable smTop_ne_zero z), hev.fderiv_eq]
              · simp [hz, dy_eq_fderiv (hV.1.differentiable smTop_ne_zero z), (notMem_tsupport_iff_eventuallyEq.mp hts).fderiv_eq]
          refine ((ContinuousOn.integrableOn_compact hKc fun z hz => ?_).integrable_indicator
            hKc.isClosed.measurableSet).integrableOn.congr_fun heq_i.symm hΩ.1.measurableSet
          have hPne : D.P z ≠ 0 := by
            by_cases hfar : ∀ i, D.r ≤ dist z (D.zs i)
            · exact norm_pos_iff.mp (lt_of_lt_of_le D.hc_f_pos (D.hP_far z (subset_closure (hV.2.2.1 hz.1)) hfar))
            · push Not at hfar; obtain ⟨i, hi⟩ := hfar
              exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos D.hc_lo_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => by
                subst h; exact hz.2 (Set.mem_iUnion.mpr ⟨i, Metric.mem_ball_self (hρf_pos i)⟩)))) (D.hP_near i z (Metric.mem_closedBall.mpr hi.le)).1)
          exact ((phaseX_contDiffAt D.hP_cd hPne).continuousAt.mul (contDiff_dy hV.1).continuous.continuousAt).continuousWithinAt
        exact (hp2.sub hA_int2).congr_fun (fun _ _ => by dsimp [θx]; ring) hΩ.1.measurableSet
      have hA_int12 : IntegrableOn (fun z => -(A₂ z) * dx V z + A₁ z * dy V z) Ω volume := hA_int1.add hA_int2
      have hA_θ1 : IntegrableOn (fun z => (-(A₂ z) * dx V z + A₁ z * dy V z) + -(θy z) * dx V z) Ω volume := hA_int12.add hθ1
      have hcomb : (∫ z in Ω, (-(A₂ z) * dx V z + A₁ z * dy V z)) + (∫ z in Ω, -(θy z) * dx V z) +
          (∫ z in Ω, θx z * dy V z) = ∫ z in Ω, (-(phaseY D.P z) * dx V z + phaseX D.P z * dy V z) := by
        rw [← integral_add hA_int12 hθ1, ← integral_add hA_θ1 hθ2]
        refine setIntegral_congr_fun hΩ.1.measurableSet fun _ _ => by dsimp [θx, θy]; ring
      have hcomb' : (2 * Real.pi)⁻¹ * ((∫ z in Ω, B U z * V z) + (∫ z in Ω, -(θy z) * dx V z) +
          (∫ z in Ω, θx z * dy V z)) =
          (2 * Real.pi)⁻¹ * ∫ z in Ω, (-(phaseY D.P z) * dx V z + phaseX D.P z * dy V z) := by
        rw [hBV]; exact congrArg ((2 * Real.pi)⁻¹ * ·) hcomb
      rw [mul_add, mul_add] at hcomb'
      linarith only [hcomb']
    rw [hlhs, hrhs]
    have hmain : (2 * Real.pi)⁻¹ * (∫ z in Ω, (-(phaseY D.P z) * dx V z + phaseX D.P z * dy V z)) =
        ∑ i : Fin D.N, (m i : ℝ) * V (D.zs i) := by
      rw [vortex_pairing_eq_int hΩ D hV, inv_mul_cancel_left₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [m]; split_ifs <;> simp
    rw [hmain]
  -- Orthogonality `⟪Z_U - W_m, W_m⟫ = 0` ⇒ `‖W_m‖² ≤ ‖Z_U‖²`!
  have horth_all : ∀ x ∈ XSub hΩ D, @inner ℝ (HSpace D) _ (Z_U - W_m.1) x = 0 := fun x hx => by
    have hcl : IsClosed {y : HSpace D | @inner ℝ (HSpace D) _ (Z_U - W_m.1) y = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hsub : (testSub hΩ D : Set (HSpace D)) ⊆
        {y : HSpace D | @inner ℝ (HSpace D) _ (Z_U - W_m.1) y = 0} := by
      have hlin : testSub hΩ D ≤ (innerSL ℝ (Z_U - W_m.1)).ker := by
        rintro _ ⟨V, hV, rfl⟩
        change @inner ℝ (HSpace D) _ (Z_U - W_m.1) (embedTest hΩ D V hV) = 0
        rw [inner_sub_left, hpair V hV, sub_self]
      exact hlin
    exact closure_minimal hsub hcl hx
  have hWm_le_Z : ‖W_m‖ ^ 2 ≤ ‖Z_U‖ ^ 2 := by
    have h0 := horth_all W_m.1 W_m.2
    have hexp : ‖Z_U‖ ^ 2 = ‖W_m.1‖ ^ 2 + 2 * @inner ℝ (HSpace D) _ (Z_U - W_m.1) W_m.1 + ‖Z_U - W_m.1‖ ^ 2 := by
      have h1 := norm_add_sq_real W_m.1 (Z_U - W_m.1)
      rw [show W_m.1 + (Z_U - W_m.1) = Z_U by abel, real_inner_comm] at h1
      linarith
    rw [h0, mul_zero, add_zero] at hexp
    change ‖W_m.1‖ ^ 2 ≤ ‖Z_U‖ ^ 2; linarith [sq_nonneg ‖Z_U - W_m.1‖]
  have hd_le_Z : ‖(∑ i, (d i : ℝ) • Gvec hΩ D i) - uH‖ ^ 2 ≤ ‖Z_U‖ ^ 2 :=
    (hopt m).trans hWm_le_Z
  -- Expand `Real.pi * ‖Z_U‖²` and combine with `C_const`!
  have hZ_norm : Real.pi * ‖Z_U‖ ^ 2 = (1 / 2) * ∫ z in Ω,
      (D.χ z * Y_U z ^ 2 + k z * f z ^ 2 * (θx z ^ 2 + θy z ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq, inner_HSpace_eq_sum]
    have ht0 : ∫ z, comp0 Z_U z * comp0 Z_U z ∂μχ D = (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * Y_U z ^ 2 := by
      rw [integral_congr_ae (show (fun z => comp0 Z_U z * comp0 Z_U z) =ᵐ[μχ D] fun z => Y_U z ^ 2 from
          hZ0.mono fun z hz => by dsimp only; rw [hz, sq]),
          ← integral_chi_mul_eq_μχ hΩ D]
    have ht1 : ∫ z, comp1 Z_U z * comp1 Z_U z ∂μw D = (2 * Real.pi)⁻¹ * ∫ z in Ω, k z * f z ^ 2 * θy z ^ 2 := by
      rw [integral_congr_ae (show (fun z => comp1 Z_U z * comp1 Z_U z) =ᵐ[μw D] fun z => c1 z * c1 z from hZ1.mul hZ1)]
      unfold μw; rw [integral_withDensity_eq_integral_toReal_smul
        ((measurable_wFun D).const_mul _ |>.ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hΩ.1.measurableSet, hP_ne_ae] with z hzΩ hPz
      have hw_nn : 0 ≤ (2 * Real.pi)⁻¹ * wFun D z :=
        mul_nonneg (by positivity) (inv_nonneg.mpr (mul_nonneg (by rw [hDk]; exact (hk_pos z (subset_closure hzΩ)).le) (sq_nonneg _)))
      rw [smul_eq_mul, ENNReal.toReal_ofReal hw_nn]
      rw [← (hc_sq_w z (subset_closure hzΩ) hPz).1]; ring
    have ht2 : ∫ z, comp2 Z_U z * comp2 Z_U z ∂μw D = (2 * Real.pi)⁻¹ * ∫ z in Ω, k z * f z ^ 2 * θx z ^ 2 := by
      rw [integral_congr_ae (show (fun z => comp2 Z_U z * comp2 Z_U z) =ᵐ[μw D] fun z => c2 z * c2 z from hZ2.mul hZ2)]
      unfold μw; rw [integral_withDensity_eq_integral_toReal_smul
        ((measurable_wFun D).const_mul _ |>.ennreal_ofReal)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hΩ.1.measurableSet, hP_ne_ae] with z hzΩ hPz
      have hw_nn : 0 ≤ (2 * Real.pi)⁻¹ * wFun D z :=
        mul_nonneg (by positivity) (inv_nonneg.mpr (mul_nonneg (by rw [hDk]; exact (hk_pos z (subset_closure hzΩ)).le) (sq_nonneg _)))
      rw [smul_eq_mul, ENNReal.toReal_ofReal hw_nn]
      rw [← (hc_sq_w z (subset_closure hzΩ) hPz).2]; ring
    rw [ht0, ht1, ht2]
    have hi0 : IntegrableOn (fun z => D.χ z * Y_U z ^ 2) Ω volume :=
      (D.hχ_cd.continuous.continuousOn.mul (hY_U_c.pow 2)).integrableOn_compact hΩ.2.2.1 |>.mono_set subset_closure
    have hi1 : IntegrableOn (fun z => k z * f z ^ 2 * θy z ^ 2) Ω volume := by
      obtain ⟨M1, _, hM1⟩ := hkf2_bd 0
      refine (integrableOn_const (hs := hΩ.2.2.1.measure_lt_top.ne) (C := M1)).mono_set subset_closure |>.mono' ?_ ?_
      · refine (((hc_kf2_y.pow 2).measurable.div ((hC.1.continuous.mul (D.hP_cd.continuous.norm.pow 2)).measurable))).aestronglyMeasurable.congr
          (Filter.Eventually.of_forall fun z => by
            by_cases hPz : D.P z = 0
            · simp [f, hPz]
            · change (k z * f z ^ 2 * θy z) ^ 2 / (k z * f z ^ 2) = k z * f z ^ 2 * θy z ^ 2
              by_cases hk0 : k z = 0
              · simp [hk0]
              · field_simp [hk0, pow_ne_zero 2 (norm_ne_zero_iff.mpr hPz)])
      · filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with z hzΩ
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hk_pos z (subset_closure hzΩ)).le (sq_nonneg _)) (sq_nonneg _))]
        exact by simpa using hM1 z (subset_closure hzΩ)
    have hi2 : IntegrableOn (fun z => k z * f z ^ 2 * θx z ^ 2) Ω volume := by
      obtain ⟨M2, _, hM2⟩ := hkf2_bd 1
      refine (integrableOn_const (hs := hΩ.2.2.1.measure_lt_top.ne) (C := M2)).mono_set subset_closure |>.mono' ?_ ?_
      · refine (((hc_kf2_x.pow 2).measurable.div ((hC.1.continuous.mul (D.hP_cd.continuous.norm.pow 2)).measurable))).aestronglyMeasurable.congr
          (Filter.Eventually.of_forall fun z => by
            by_cases hPz : D.P z = 0
            · simp [f, hPz]
            · change (k z * f z ^ 2 * θx z) ^ 2 / (k z * f z ^ 2) = k z * f z ^ 2 * θx z ^ 2
              by_cases hk0 : k z = 0
              · simp [hk0]
              · field_simp [hk0, pow_ne_zero 2 (norm_ne_zero_iff.mpr hPz)])
      · filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with z hzΩ
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hk_pos z (subset_closure hzΩ)).le (sq_nonneg _)) (sq_nonneg _))]
        exact by simpa using hM2 z (subset_closure hzΩ)
    have hadd_eq : (∫ z in Ω, D.χ z * Y_U z ^ 2) + (∫ z in Ω, k z * f z ^ 2 * θy z ^ 2) +
        (∫ z in Ω, k z * f z ^ 2 * θx z ^ 2) =
        ∫ z in Ω, (D.χ z * Y_U z ^ 2 + k z * f z ^ 2 * (θx z ^ 2 + θy z ^ 2)) := by
      have hi01 : IntegrableOn (fun z => D.χ z * Y_U z ^ 2 + k z * f z ^ 2 * θy z ^ 2) Ω volume := hi0.add hi1
      have h01 := (integral_add hi0 hi1).symm
      have h012 := (integral_add hi01 hi2).symm
      have hcongr : (∫ z in Ω, ((D.χ z * Y_U z ^ 2 + k z * f z ^ 2 * θy z ^ 2) + k z * f z ^ 2 * θx z ^ 2)) =
          ∫ z in Ω, (D.χ z * Y_U z ^ 2 + k z * f z ^ 2 * (θx z ^ 2 + θy z ^ 2)) :=
        setIntegral_congr_fun hΩ.1.measurableSet fun z _ => by ring
      rw [h01, h012, hcongr]
    have hpi_fac : Real.pi * ((2 * Real.pi)⁻¹ * ∫ z in Ω, (D.χ z * Y_U z ^ 2 + k z * f z ^ 2 * (θx z ^ 2 + θy z ^ 2))) =
        (1 / 2) * ∫ z in Ω, (D.χ z * Y_U z ^ 2 + k z * f z ^ 2 * (θx z ^ 2 + θy z ^ 2)) := by
      rw [← mul_assoc]; congr 1; field_simp [Real.pi_ne_zero]
    rw [← hpi_fac, ← hadd_eq, mul_add, mul_add]; ring
  have henergy_eq : C_const + Real.pi * ‖Z_U‖ ^ 2 =
      energy Ω k a s q H U + (ε / 2) * ∫ z in Ω, a z * (B U z - B_star z) ^ 2 := by
    rw [hZ_norm]
    exact dir1_energy_eq hΩ hε hC hHε hHε_eq hB_star_c D hDχ hA₁ hA₂ hP_ne_ae hcov_id hc_kf2_x hc_kf2_y
  linarith only [henergy_eq, mul_le_mul_of_nonneg_left hd_le_Z Real.pi_pos.le]

end IntProj
end GeoFreeBdy
