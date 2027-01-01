import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.Defs
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.VortexInsert
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2BdyBoot

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy

/-- Smooth bounded identity on `[-5, 5]`, vanishing outside `(-6, 6)`, with `|cut6 x| ≤ 6`. -/
noncomputable def cut6 (x : ℝ) : ℝ :=
  x * (ramp (x + 6) * ramp (6 - x))

lemma cut6_cd : ContDiff ℝ smTop cut6 :=
  contDiff_id.mul ((contDiff_ramp.comp (contDiff_id.add contDiff_const)).mul
    (contDiff_ramp.comp (contDiff_const.sub contDiff_id)))

lemma cut6_eq {x : ℝ} (hx : |x| ≤ 5) : cut6 x = x := by
  have h := abs_le.mp hx
  dsimp [cut6]
  rw [ramp_one_of_ge_one (by linarith only [h.1]), ramp_one_of_ge_one (by linarith only [h.2])]
  ring

lemma cut6_abs_le (x : ℝ) : |cut6 x| ≤ 6 := by
  have h1 := ramp_mem_Icc (x + 6); have h2 := ramp_mem_Icc (6 - x)
  by_cases hx : 6 ≤ |x|
  · rcases le_or_gt 0 x with h | h
    · have : 6 ≤ x := by rwa [abs_of_nonneg h] at hx
      simp [cut6, ramp_zero_of_nonpos (show 6 - x ≤ 0 by linarith only [this])]
    · have : x ≤ -6 := by rw [abs_of_neg h] at hx; linarith only [hx]
      simp [cut6, ramp_zero_of_nonpos (show x + 6 ≤ 0 by linarith only [this])]
  · push Not at hx
    dsimp [cut6]; rw [abs_mul, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
    have hm : ramp (x + 6) * ramp (6 - x) ≤ 1 := (mul_le_of_le_one_left h2.1 h1.2).trans h2.2
    exact (mul_le_of_le_one_right (abs_nonneg x) hm).trans hx.le

/-- Smooth bounded identity on `[-1, 12]`, vanishing outside `(-2, 13)`, with `|cutT t| ≤ 13`. -/
noncomputable def cutT (t : ℝ) : ℝ :=
  t * (ramp (t + 2) * ramp (13 - t))

lemma cutT_cd : ContDiff ℝ smTop cutT :=
  contDiff_id.mul ((contDiff_ramp.comp (contDiff_id.add contDiff_const)).mul
    (contDiff_ramp.comp (contDiff_const.sub contDiff_id)))

lemma cutT_eq {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 12) : cutT t = t := by
  dsimp [cutT]
  rw [ramp_one_of_ge_one (by linarith only [ht1]), ramp_one_of_ge_one (by linarith only [ht2])]
  ring

lemma cutT_abs_le (t : ℝ) : |cutT t| ≤ 13 := by
  have h1 := ramp_mem_Icc (t + 2); have h2 := ramp_mem_Icc (13 - t)
  by_cases hl : t ≤ -2
  · simp [cutT, ramp_zero_of_nonpos (show t + 2 ≤ 0 by linarith only [hl])]
  · by_cases hr : 13 ≤ t
    · simp [cutT, ramp_zero_of_nonpos (show 13 - t ≤ 0 by linarith only [hr])]
    · push Not at hl hr
      dsimp [cutT]; rw [abs_mul, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
      have hm : ramp (t + 2) * ramp (13 - t) ≤ 1 := (mul_le_of_le_one_left h2.1 h1.2).trans h2.2
      have ha : |t| ≤ 13 := abs_le.mpr ⟨by linarith only [hl], hr.le⟩
      exact (mul_le_of_le_one_right (abs_nonneg t) hm).trans ha

/-- Helper: `HasDerivAt` for `∫ v in 0..τ, g (s, v)` with respect to `s`. -/
lemma hasDerivAt_int0_s {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ smTop g) (s₀ τ : ℝ) :
    HasDerivAt (fun s => ∫ v in (0 : ℝ)..τ, g (s, v)) (∫ v in (0 : ℝ)..τ, pds g (s₀, v)) s₀ := by
  have hgc : Continuous (pds g) := (pds_cd hg).continuous
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).prod
    (isCompact_uIcc (a := (0 : ℝ)) (b := τ))).exists_bound_of_continuousOn hgc.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s v => g (s, v)) (F' := fun s v => pds g (s, v))
    (s := Metric.ball s₀ 1) (x₀ := s₀) (a := 0) (b := τ) (bound := fun _ => M)
    (Metric.ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun s => (hg.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hg.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 τ)
    ((hgc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun v hv s hs => by
      have hs' : s ∈ Set.Icc (s₀ - 1) (s₀ + 1) := by
        have hd : |s - s₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        exact ⟨by linarith only [(abs_lt.mp hd).1], by linarith only [(abs_lt.mp hd).2]⟩
      exact hM (s, v) ⟨hs', Set.uIoc_subset_uIcc hv⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun v _ s _ =>
      ((hg.differentiable smTop_ne_zero (s, v)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s v))).congr_deriv
        (((hg.differentiable smTop_ne_zero (s, v)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s v))).deriv.symm))).2

/-- Helper: `HasDerivAt` for `∫ v in 0..τ, g (s, v)` with respect to `τ`. -/
lemma hasDerivAt_int0_t {g : ℝ × ℝ → ℝ} (hg : Continuous g) (s τ₀ : ℝ) :
    HasDerivAt (fun τ => ∫ v in (0 : ℝ)..τ, g (s, v)) (g (s, τ₀)) τ₀ := by
  have hc : Continuous (fun v => g (s, v)) := hg.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 τ₀)
    (hc.stronglyMeasurableAtFilter volume (𝓝 τ₀)) hc.continuousAt

/-- Smoothness of `p ↦ ∫ v in 0..p.2, g (p.1, v)` for `ContDiff ℝ smTop g`, proved by induction on `n`. -/
lemma contDiff_param_int_smTop {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ smTop g) :
    ContDiff ℝ smTop (fun p : ℝ × ℝ => ∫ v in (0 : ℝ)..p.2, g (p.1, v)) := by
  let I : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) := fun f p => ∫ v in (0 : ℝ)..p.2, f (p.1, v)
  have hI_cont : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → Continuous (I f) := fun {f} hf => by
    have heq : I f = fun p => p.2 * ∫ u in (0 : ℝ)..1, f (p.1, u * p.2) := funext fun p => by
      by_cases h0 : p.2 = 0
      · simp [I, h0]
      · have := intervalIntegral.integral_comp_mul_right (fun v => f (p.1, v)) (a := 0) (b := 1) h0
        simp only [zero_mul, one_mul, smul_eq_mul] at this
        dsimp [I]; rw [this, mul_inv_cancel_left₀ h0]
    rw [heq, continuous_iff_continuousAt]; intro p₀
    obtain ⟨M, hM⟩ := (((isCompact_Icc (a := p₀.1 - 1) (b := p₀.1 + 1)).prod
      (isCompact_Icc (a := p₀.2 - 1) (b := p₀.2 + 1))).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      ((continuous_snd.comp continuous_fst).mul (hf.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.mul (continuous_snd.comp continuous_fst))))).continuousOn
    refine (intervalIntegral.continuousAt_of_dominated_interval (μ := volume) (bound := fun _ => M)
      (Eventually.of_forall fun p => (continuous_const.mul (hf.comp (continuous_const.prodMk (continuous_id.mul continuous_const)))).aestronglyMeasurable)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ one_pos) fun p hp =>
        Eventually.of_forall fun u hu => hM (p, u) (by
          have hp1 : |p.1 - p₀.1| < 1 := lt_of_le_of_lt (le_max_left _ _) (by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hp)
          have hp2 : |p.2 - p₀.2| < 1 := lt_of_le_of_lt (le_max_right _ _) (by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hp)
          rw [Set.uIoc_of_le zero_le_one] at hu
          exact ⟨⟨⟨by linarith only [(abs_lt.mp hp1).1], by linarith only [(abs_lt.mp hp1).2]⟩,
                  ⟨by linarith only [(abs_lt.mp hp2).1], by linarith only [(abs_lt.mp hp2).2]⟩⟩,
                Set.Ioc_subset_Icc_self hu⟩))
      intervalIntegrable_const
      (Eventually.of_forall fun u _ => (continuous_snd.mul (hf.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)))).continuousAt)).congr
      (Eventually.of_forall fun p => by
        dsimp only
        rw [← intervalIntegral.integral_const_mul (μ := volume) p.2 (fun u => f (p.1, u * p.2))]
        rfl)
  have hI_fd : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ smTop f →
      ∀ p : ℝ × ℝ, HasFDerivAt (I f)
        ((I (pds f) p) • ContinuousLinearMap.fst ℝ ℝ ℝ + (f p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro f hf p
    have herr : ∀ q : ℝ × ℝ,
        I f q - I f p - (I (pds f) p * (q.1 - p.1) + f p * (q.2 - p.2)) =
          (I f (q.1, p.2) - I f (p.1, p.2) - I (pds f) p * (q.1 - p.1)) +
          (∫ v in p.2..q.2, (f (q.1, v) - f p)) := fun q => by
      have hsplit : I f q - I f (q.1, p.2) = ∫ v in p.2..q.2, f (q.1, v) := by
        dsimp [I]
        have := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := fun v => f (q.1, v))
          ((hf.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 p.2)
          ((hf.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable p.2 q.2)
        linarith only [this]
      have hsub : ∫ v in p.2..q.2, (f (q.1, v) - f p) = (∫ v in p.2..q.2, f (q.1, v)) - f p * (q.2 - p.2) := by
        rw [intervalIntegral.integral_sub (μ := volume)
              (f := fun v => f (q.1, v)) (g := fun _ => f p)
              ((hf.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable p.2 q.2)
              intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hsub, ← hsplit]; dsimp [I]; ring
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hc1 := hI_cont (pds_cd hf).continuous
    have hc2 := hf.continuous
    obtain ⟨δ₁, hδ₁, hδ₁p⟩ := Metric.continuousAt_iff.mp (hc1.continuousAt (x := p)) (c / 2) (half_pos hc)
    obtain ⟨δ₂, hδ₂, hδ₂p⟩ := Metric.continuousAt_iff.mp (hc2.continuousAt (x := p)) (c / 2) (half_pos hc)
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ × ℝ) (lt_min hδ₁ hδ₂)) fun h hh => ?_
    have hh_n : ‖h‖ < min δ₁ δ₂ := by simpa [Metric.mem_ball] using hh
    have hq_eq := herr (p + h)
    have hp1 : (p + h).1 - p.1 = h.1 := by simp
    have hp2 : (p + h).2 - p.2 = h.2 := by simp
    rw [hp1, hp2] at hq_eq
    change ‖I f (p + h) - I f p - (I (pds f) p * h.1 + f p * h.2)‖ ≤ c * ‖h‖
    rw [hq_eq]
    have ht1 : |I f ((p + h).1, p.2) - I f (p.1, p.2) - I (pds f) p * h.1| ≤ (c / 2) * |h.1| := by
      have hmvt : ∀ s ∈ Set.uIcc p.1 (p.1 + h.1),
          HasDerivAt (fun x => I f (x, p.2) - I (pds f) p * (x - p.1))
            (I (pds f) (s, p.2) - I (pds f) p) s := fun s _ =>
        (hasDerivAt_int0_s hf s p.2).sub (((hasDerivAt_id s).sub_const p.1).const_mul (I (pds f) p) |>.congr_deriv (by ring))
      have hbd : ∀ s ∈ Set.uIcc p.1 (p.1 + h.1), ‖I (pds f) (s, p.2) - I (pds f) p‖ ≤ c / 2 := fun s hs => by
        have hd : dist s p.1 ≤ |h.1| := by
          rw [Real.dist_eq]
          rcases le_or_gt 0 h.1 with hn | hn
          · rw [Set.uIcc_of_le (by linarith only [hn])] at hs
            rw [abs_of_nonneg (by linarith only [hs.1]), abs_of_nonneg hn]; linarith only [hs.2]
          · rw [Set.uIcc_of_ge (by linarith only [hn])] at hs
            rw [abs_of_nonpos (by linarith only [hs.2]), abs_of_neg hn]; linarith only [hs.1]
        have hdp : dist (s, p.2) p < δ₁ := by
          rw [Prod.dist_eq, max_lt_iff, dist_self]; exact ⟨lt_of_le_of_lt hd (lt_of_le_of_lt (le_max_left |h.1| |h.2|) (hh_n.trans_le (min_le_left _ _))), hδ₁⟩
        exact (hδ₁p hdp).le
      have hmvt_bd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun x => I f (x, p.2) - I (pds f) p * (x - p.1)) (s := Set.uIcc p.1 (p.1 + h.1))
        (fun s hs => (hmvt s hs).hasDerivWithinAt) hbd (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
      have hev1 : I f (p.1 + h.1, p.2) - I (pds f) p * (p.1 + h.1 - p.1) - (I f (p.1, p.2) - I (pds f) p * (p.1 - p.1)) =
          I f ((p + h).1, p.2) - I f (p.1, p.2) - I (pds f) p * h.1 := by simp [Prod.fst_add]; ring
      rw [← hev1]; simpa [Real.norm_eq_abs] using hmvt_bd
    have ht2 : |∫ v in p.2..(p + h).2, (f ((p + h).1, v) - f p)| ≤ (c / 2) * |h.2| := by
      calc |∫ v in p.2..(p + h).2, (f ((p + h).1, v) - f p)|
          ≤ (c / 2) * |(p + h).2 - p.2| := by
            have hbd2 : ∀ v ∈ Set.uIoc p.2 (p + h).2, ‖f ((p + h).1, v) - f p‖ ≤ c / 2 := fun v hv => by
              have hvd : |v - p.2| ≤ |h.2| := by
                rcases le_or_gt 0 h.2 with hn | hn
                · rw [Set.uIoc_of_le (show p.2 ≤ (p + h).2 by change p.2 ≤ p.2 + h.2; linarith only [hn])] at hv
                  rw [abs_of_nonneg (by linarith only [hv.1]), abs_of_nonneg hn]; linarith only [hv.2, hp2]
                · rw [Set.uIoc_of_ge (show (p + h).2 ≤ p.2 by change p.2 + h.2 ≤ p.2; linarith only [hn])] at hv
                  rw [abs_of_nonpos (by linarith only [hv.2]), abs_of_neg hn]; linarith only [hv.1, hp2]
              have hdp : dist ((p + h).1, v) p < δ₂ := by
                rw [Prod.dist_eq, max_lt_iff]
                exact ⟨lt_of_le_of_lt (by rw [Real.dist_eq, hp1]; exact le_max_left |h.1| |h.2|) (hh_n.trans_le (min_le_right _ _)),
                       lt_of_le_of_lt (by rwa [Real.dist_eq]) (lt_of_le_of_lt (le_max_right |h.1| |h.2|) (hh_n.trans_le (min_le_right _ _)))⟩
              have hlt := hδ₂p hdp
              rw [Real.dist_eq, ← Real.norm_eq_abs] at hlt
              exact hlt.le
            simpa [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_of_norm_le_const (f := fun v => f ((p + h).1, v) - f p) (C := c / 2) hbd2
        _ = (c / 2) * |h.2| := by rw [hp2]
    have hnorm : ‖(I f ((p + h).1, p.2) - I f (p.1, p.2) - I (pds f) p * h.1) +
        (∫ v in p.2..(p + h).2, (f ((p + h).1, v) - f p))‖ ≤
        |I f ((p + h).1, p.2) - I f (p.1, p.2) - I (pds f) p * h.1| +
        |∫ v in p.2..(p + h).2, (f ((p + h).1, v) - f p)| := by
      simpa [Real.norm_eq_abs] using abs_add_le _ _
    exact hnorm.trans (by
      have h1 : |h.1| ≤ ‖h‖ := le_max_left _ _
      have h2 : |h.2| ≤ ‖h‖ := le_max_right _ _
      nlinarith only [ht1, ht2, h1, h2, hc])
  have hI_n : ∀ n : ℕ, ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ smTop f → ContDiff ℝ (n : WithTop ℕ∞) (I f) := by
    intro n; induction n with
    | zero =>
      intro f hf; exact contDiff_zero.mpr (hI_cont hf.continuous)
    | succ n ih =>
      intro f hf
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_fderiv]
      refine ⟨fun p => (hI_fd hf p).differentiableAt, fun h => by simp at h, ?_⟩
      have hfd_eq : fderiv ℝ (I f) = fun p =>
          (I (pds f) p) • ContinuousLinearMap.fst ℝ ℝ ℝ + (f p) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
        funext fun p => (hI_fd hf p).fderiv
      rw [hfd_eq]
      exact ((ih (pds_cd hf)).smul contDiff_const).add ((hf.of_le (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤))).smul contDiff_const)
  exact contDiff_infty.mpr fun n => hI_n n hg

/-- 1D fundamental lemma of calculus of variations on `(a, b)`. -/
lemma fund_lemma_1d {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ φ : ℝ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
      ∫ s in a..b, f s * φ s = 0) :
    ∀ s ∈ Set.Icc a b, f s = 0 := by
  have hopen : ∀ s₀ ∈ Set.Ioo a b, f s₀ = 0 := fun s₀ hs₀ => by
    by_contra hne
    have hpos : 0 < |f s₀| := abs_pos.mpr hne
    obtain ⟨δ, hδ, hδp⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := s₀)) (|f s₀| / 2) (half_pos hpos)
    let r := min δ (min (s₀ - a) (b - s₀)) / 2
    have hr_pos : 0 < r := half_pos (lt_min hδ (lt_min (sub_pos.mpr hs₀.1) (sub_pos.mpr hs₀.2)))
    have hrδ : 2 * r ≤ δ := by dsimp [r]; linarith only [min_le_left δ (min (s₀ - a) (b - s₀))]
    have hr1 : 2 * r ≤ s₀ - a := by
      dsimp [r]; linarith only [(min_le_right δ (min (s₀ - a) (b - s₀))).trans (min_le_left (s₀ - a) (b - s₀))]
    have hr2 : 2 * r ≤ b - s₀ := by
      dsimp [r]; linarith only [(min_le_right δ (min (s₀ - a) (b - s₀))).trans (min_le_right (s₀ - a) (b - s₀))]
    let φ : ℝ → ℝ := fun s => ramp ((s - (s₀ - r)) / (r / 2)) * ramp (((s₀ + r) - s) / (r / 2))
    have hφ_cd : ContDiff ℝ smTop φ :=
      (contDiff_ramp.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (contDiff_ramp.comp ((contDiff_const.sub contDiff_id).div_const _))
    have hφ_ts : tsupport φ ⊆ Set.Icc (s₀ - r) (s₀ + r) :=
      closure_minimal (fun s hs => by
        by_contra hn; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hn
        rcases hn with h | h
        · exact hs (by
            dsimp [φ]
            rw [ramp_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (half_pos hr_pos).le), zero_mul])
        · exact hs (by
            dsimp [φ]
            rw [ramp_zero_of_nonpos (u := (s₀ + r - s) / (r / 2)) (div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (half_pos hr_pos).le), mul_zero]))
        isClosed_Icc
    have hφ_sub : tsupport φ ⊆ Set.Ioo a b := hφ_ts.trans fun s hs =>
      ⟨by linarith only [hs.1, hr1, hr_pos], by linarith only [hs.2, hr2, hr_pos]⟩
    have hφ_cs : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport φ).trans hφ_ts)
    have hI := h0 φ hφ_cd hφ_cs hφ_sub
    have hφ_nn : ∀ s, 0 ≤ φ s := fun s => mul_nonneg (ramp_mem_Icc _).1 (ramp_mem_Icc _).1
    have hφ_1 : ∀ s ∈ Set.Icc (s₀ - r / 2) (s₀ + r / 2), φ s = 1 := fun s hs => by
      dsimp [φ]
      rw [ramp_one_of_ge_one ((one_le_div (half_pos hr_pos)).mpr (by linarith only [hs.1])),
          ramp_one_of_ge_one ((one_le_div (half_pos hr_pos)).mpr (by linarith only [hs.2])), mul_one]
    have hbad : ∀ sg : ℝ, (∀ s ∈ Set.Icc (s₀ - r) (s₀ + r), |f s₀| / 2 ≤ sg * f s) → False := fun sg hbd => by
      have hzero : ∫ s in Set.Ioc a b, sg * (f s * φ s) = 0 := by
        rw [← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_const_mul, hI, mul_zero]
      have hint : IntegrableOn (fun s => sg * (f s * φ s)) (Set.Ioc a b) :=
        ((continuous_const.mul (hf.mul hφ_cd.continuous)).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hsub : Set.Icc (s₀ - r / 2) (s₀ + r / 2) ⊆ Set.Ioc a b := fun s hs =>
        ⟨by linarith only [hs.1, hr1, hr_pos], by linarith only [hs.2, hr2, hr_pos]⟩
      have hlo : r * (|f s₀| / 2) ≤ ∫ s in Set.Ioc a b, sg * (f s * φ s) := by
        calc r * (|f s₀| / 2)
            = (volume (Set.Icc (s₀ - r / 2) (s₀ + r / 2))).toReal * (|f s₀| / 2) := by
              rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hr_pos])]; ring
          _ = ∫ _s in Set.Icc (s₀ - r / 2) (s₀ + r / 2), |f s₀| / 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real]
          _ ≤ ∫ s in Set.Icc (s₀ - r / 2) (s₀ + r / 2), sg * (f s * φ s) :=
              setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
                (hint.mono_set hsub) measurableSet_Icc fun s hs => by
                  rw [hφ_1 s hs, mul_one]; exact hbd s ⟨by linarith only [hs.1, hr_pos], by linarith only [hs.2, hr_pos]⟩
          _ ≤ ∫ s in Set.Ioc a b, sg * (f s * φ s) :=
              setIntegral_mono_set hint (Eventually.of_forall fun s => by
                change 0 ≤ sg * (f s * φ s)
                by_cases hm : s ∈ Set.Icc (s₀ - r) (s₀ + r)
                · have h1 := mul_le_mul_of_nonneg_right (hbd s hm) (hφ_nn s)
                  have h2 := mul_nonneg (half_pos hpos).le (hφ_nn s)
                  linarith only [h1, h2]
                · have : φ s = 0 := by by_contra h'; exact hm (hφ_ts (subset_tsupport φ h'))
                  simp [this]) (Eventually.of_forall hsub)
      nlinarith only [hlo, hzero, hr_pos, hpos]
    rcases le_or_gt 0 (f s₀) with hs | hs
    · exact hbad 1 fun s hs' => by
        have hd : dist s s₀ < δ := by
          rw [Real.dist_eq]; exact ((abs_le (a := s - s₀) (b := r)).mpr ⟨by linarith only [hs'.1], by linarith only [hs'.2]⟩).trans_lt
            (by linarith only [hrδ, hr_pos])
        have hlt := hδp hd; rw [Real.dist_eq, abs_of_nonneg hs] at hlt; rw [abs_of_nonneg hs]
        linarith only [(abs_lt.mp hlt).1]
    · exact hbad (-1) fun s hs' => by
        have hd : dist s s₀ < δ := by
          rw [Real.dist_eq]; exact ((abs_le (a := s - s₀) (b := r)).mpr ⟨by linarith only [hs'.1], by linarith only [hs'.2]⟩).trans_lt
            (by linarith only [hrδ, hr_pos])
        have hlt := hδp hd; rw [Real.dist_eq, abs_of_neg hs] at hlt; rw [abs_of_neg hs]
        linarith only [(abs_lt.mp hlt).2]
  intro s hs
  exact closure_minimal (s := Set.Ioo a b) (t := {s | f s = 0}) hopen (isClosed_eq hf continuous_const) (by rwa [closure_Ioo hab.ne])

/-- 2D fundamental lemma of calculus of variations on `Ioo a b ×ˢ Ioo c d`. -/
lemma fund_lemma_2d {a b c d : ℝ} (hab : a < b) (hcd : c < d) {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (h0 : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b ×ˢ Set.Ioo c d →
      ∫ p in Set.Ioo a b ×ˢ Set.Ioo c d, F p * φ p = 0) :
    ∀ p ∈ Set.Icc a b ×ˢ Set.Icc c d, F p = 0 := by
  have hopen : ∀ p₀ ∈ Set.Ioo a b ×ˢ Set.Ioo c d, F p₀ = 0 := fun p₀ hp₀ => by
    by_contra hne
    have hpos : 0 < |F p₀| := abs_pos.mpr hne
    obtain ⟨δ, hδ, hδp⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := p₀)) (|F p₀| / 2) (half_pos hpos)
    let m₁ := min (p₀.1 - a) (b - p₀.1)
    let m₂ := min (p₀.2 - c) (d - p₀.2)
    let r := min δ (min m₁ m₂) / 2
    have hm₁_pos : 0 < m₁ := lt_min (sub_pos.mpr hp₀.1.1) (sub_pos.mpr hp₀.1.2)
    have hm₂_pos : 0 < m₂ := lt_min (sub_pos.mpr hp₀.2.1) (sub_pos.mpr hp₀.2.2)
    have hr_pos : 0 < r := half_pos (lt_min hδ (lt_min hm₁_pos hm₂_pos))
    have hrδ : 2 * r ≤ δ := by dsimp [r]; linarith only [min_le_left δ (min m₁ m₂)]
    have hrm : 2 * r ≤ min m₁ m₂ := by dsimp [r]; linarith only [min_le_right δ (min m₁ m₂)]
    have hr1 : 2 * r ≤ p₀.1 - a := hrm.trans ((min_le_left m₁ m₂).trans (min_le_left (p₀.1 - a) (b - p₀.1)))
    have hr2 : 2 * r ≤ b - p₀.1 := hrm.trans ((min_le_left m₁ m₂).trans (min_le_right (p₀.1 - a) (b - p₀.1)))
    have hr3 : 2 * r ≤ p₀.2 - c := hrm.trans ((min_le_right m₁ m₂).trans (min_le_left (p₀.2 - c) (d - p₀.2)))
    have hr4 : 2 * r ≤ d - p₀.2 := hrm.trans ((min_le_right m₁ m₂).trans (min_le_right (p₀.2 - c) (d - p₀.2)))
    let bx : ℝ → ℝ → ℝ := fun m s => ramp ((s - (m - r)) / (r / 2)) * ramp (((m + r) - s) / (r / 2))
    let φ : ℝ × ℝ → ℝ := fun p => bx p₀.1 p.1 * bx p₀.2 p.2
    have hbx_cd : ∀ m, ContDiff ℝ smTop (bx m) := fun m =>
      (contDiff_ramp.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (contDiff_ramp.comp ((contDiff_const.sub contDiff_id).div_const _))
    have hφ_cd : ContDiff ℝ smTop φ := ((hbx_cd p₀.1).comp contDiff_fst).mul ((hbx_cd p₀.2).comp contDiff_snd)
    let Kbig := Set.Icc (p₀.1 - r) (p₀.1 + r) ×ˢ Set.Icc (p₀.2 - r) (p₀.2 + r)
    let Ksm := Set.Icc (p₀.1 - r / 2) (p₀.1 + r / 2) ×ˢ Set.Icc (p₀.2 - r / 2) (p₀.2 + r / 2)
    have hφ_ts : tsupport φ ⊆ Kbig := closure_minimal (fun p hp => by
      by_contra hn
      rw [Set.mem_prod, not_and_or] at hn
      rcases hn with h | h
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
        rcases h with h | h
        · exact hp (by
            dsimp [φ, bx]
            rw [ramp_zero_of_nonpos (u := (p.1 - (p₀.1 - r)) / (r / 2)) (div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (half_pos hr_pos).le), zero_mul, zero_mul])
        · exact hp (by
            dsimp [φ, bx]
            rw [ramp_zero_of_nonpos (u := (p₀.1 + r - p.1) / (r / 2)) (div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (half_pos hr_pos).le), mul_zero, zero_mul])
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
        rcases h with h | h
        · exact hp (by
            dsimp [φ, bx]
            rw [ramp_zero_of_nonpos (u := (p.2 - (p₀.2 - r)) / (r / 2)) (div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (half_pos hr_pos).le), zero_mul, mul_zero])
        · exact hp (by
            dsimp [φ, bx]
            rw [ramp_zero_of_nonpos (u := (p₀.2 + r - p.2) / (r / 2)) (div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (half_pos hr_pos).le), mul_zero, mul_zero]))
      (isClosed_Icc.prod isClosed_Icc)
    have hφ_sub : tsupport φ ⊆ Set.Ioo a b ×ˢ Set.Ioo c d := hφ_ts.trans fun p hp =>
      ⟨⟨by linarith only [hp.1.1, hr1, hr_pos], by linarith only [hp.1.2, hr2, hr_pos]⟩,
       ⟨by linarith only [hp.2.1, hr3, hr_pos], by linarith only [hp.2.2, hr4, hr_pos]⟩⟩
    have hφ_cs : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) ((subset_tsupport φ).trans hφ_ts)
    have hI := h0 φ hφ_cd hφ_cs hφ_sub
    have hφ_nn : ∀ p, 0 ≤ φ p := fun p =>
      mul_nonneg (mul_nonneg (ramp_mem_Icc _).1 (ramp_mem_Icc _).1) (mul_nonneg (ramp_mem_Icc _).1 (ramp_mem_Icc _).1)
    have hφ_1 : ∀ p ∈ Ksm, φ p = 1 := fun p hp => by
      dsimp [φ, bx]
      rw [ramp_one_of_ge_one ((one_le_div (half_pos hr_pos)).mpr (by linarith only [hp.1.1])),
          ramp_one_of_ge_one ((one_le_div (half_pos hr_pos)).mpr (by linarith only [hp.1.2])),
          ramp_one_of_ge_one ((one_le_div (half_pos hr_pos)).mpr (by linarith only [hp.2.1])),
          ramp_one_of_ge_one ((one_le_div (half_pos hr_pos)).mpr (by linarith only [hp.2.2]))]; ring
    have hbad : ∀ sg : ℝ, (∀ p ∈ Kbig, |F p₀| / 2 ≤ sg * F p) → False := fun sg hbd => by
      have hzero : ∫ p in Set.Ioo a b ×ˢ Set.Ioo c d, sg * (F p * φ p) = 0 := by
        rw [integral_const_mul, hI, mul_zero]
      have hint : IntegrableOn (fun p => sg * (F p * φ p)) (Set.Ioo a b ×ˢ Set.Ioo c d) :=
        ((continuous_const.mul (hF.mul hφ_cd.continuous)).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
      have hsub : Ksm ⊆ Set.Ioo a b ×ˢ Set.Ioo c d := fun p hp =>
        ⟨⟨by linarith only [hp.1.1, hr1, hr_pos], by linarith only [hp.1.2, hr2, hr_pos]⟩,
         ⟨by linarith only [hp.2.1, hr3, hr_pos], by linarith only [hp.2.2, hr4, hr_pos]⟩⟩
      have hlo : r ^ 2 * (|F p₀| / 2) ≤ ∫ p in Set.Ioo a b ×ˢ Set.Ioo c d, sg * (F p * φ p) := by
        calc r ^ 2 * (|F p₀| / 2)
            = (volume Ksm).toReal * (|F p₀| / 2) := by
              rw [show volume Ksm = volume (Set.Icc (p₀.1 - r / 2) (p₀.1 + r / 2)) * volume (Set.Icc (p₀.2 - r / 2) (p₀.2 + r / 2)) from Measure.prod_prod _ _,
                  Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
                  ENNReal.toReal_ofReal (by linarith only [hr_pos]), ENNReal.toReal_ofReal (by linarith only [hr_pos])]; ring
          _ = ∫ _p in Ksm, |F p₀| / 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real]
          _ ≤ ∫ p in Ksm, sg * (F p * φ p) :=
              setIntegral_mono_on (integrableOn_const (by
                rw [show volume Ksm = _ from Measure.prod_prod _ _, Real.volume_Icc, Real.volume_Icc]
                exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
                (hint.mono_set hsub) (measurableSet_Icc.prod measurableSet_Icc) fun p hp => by
                  rw [hφ_1 p hp, mul_one]; exact hbd p ⟨⟨by linarith only [hp.1.1, hr_pos], by linarith only [hp.1.2, hr_pos]⟩,
                    ⟨by linarith only [hp.2.1, hr_pos], by linarith only [hp.2.2, hr_pos]⟩⟩
          _ ≤ ∫ p in Set.Ioo a b ×ˢ Set.Ioo c d, sg * (F p * φ p) :=
              setIntegral_mono_set hint (Eventually.of_forall fun p => by
                change 0 ≤ sg * (F p * φ p)
                by_cases hm : p ∈ Kbig
                · have h1 := mul_le_mul_of_nonneg_right (hbd p hm) (hφ_nn p)
                  have h2 := mul_nonneg (half_pos hpos).le (hφ_nn p)
                  linarith only [h1, h2]
                · have : φ p = 0 := by by_contra h'; exact hm (hφ_ts (subset_tsupport φ h'))
                  simp [this]) (Eventually.of_forall hsub)
      nlinarith only [hlo, hzero, sq_pos_of_pos hr_pos, hpos]
    rcases le_or_gt 0 (F p₀) with hp | hp
    · exact hbad 1 fun p hp' => by
        have hd : dist p p₀ < δ := by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
          exact ⟨((abs_le (a := p.1 - p₀.1) (b := r)).mpr ⟨by linarith only [hp'.1.1], by linarith only [hp'.1.2]⟩).trans_lt (by linarith only [hrδ, hr_pos]),
                 ((abs_le (a := p.2 - p₀.2) (b := r)).mpr ⟨by linarith only [hp'.2.1], by linarith only [hp'.2.2]⟩).trans_lt (by linarith only [hrδ, hr_pos])⟩
        have hlt := hδp hd; rw [Real.dist_eq, abs_of_nonneg hp] at hlt; rw [abs_of_nonneg hp]; linarith only [(abs_lt.mp hlt).1]
    · exact hbad (-1) fun p hp' => by
        have hd : dist p p₀ < δ := by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
          exact ⟨((abs_le (a := p.1 - p₀.1) (b := r)).mpr ⟨by linarith only [hp'.1.1], by linarith only [hp'.1.2]⟩).trans_lt (by linarith only [hrδ, hr_pos]),
                 ((abs_le (a := p.2 - p₀.2) (b := r)).mpr ⟨by linarith only [hp'.2.1], by linarith only [hp'.2.2]⟩).trans_lt (by linarith only [hrδ, hr_pos])⟩
        have hlt := hδp hd; rw [Real.dist_eq, abs_of_neg hp] at hlt; rw [abs_of_neg hp]; linarith only [(abs_lt.mp hlt).2]
  intro p hp
  exact closure_minimal (s := Set.Ioo a b ×ˢ Set.Ioo c d) (t := {p | F p = 0}) hopen (isClosed_eq hF continuous_const) (by
    rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne]; exact hp)


end GeoMovingDisc
