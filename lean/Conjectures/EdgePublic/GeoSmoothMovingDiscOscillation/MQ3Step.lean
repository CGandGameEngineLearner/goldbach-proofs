import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MQ3Gauge

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy GeoFreeBdy.IntReg

/-- Polar coordinate formula for a continuous function on an annulus `{s₁ < ‖w‖ ≤ s₂}` (`0 ≤ s₁ ≤ s₂`). -/
lemma mq3_polar_annulus {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) {f : ℂ → ℝ} (hf : Continuous f) :
    ∫ w in {w : ℂ | s₁ < ‖w‖ ∧ ‖w‖ ≤ s₂}, f w =
      ∫ ρ in s₁..s₂, ρ * ∫ θ in (-Real.pi)..Real.pi, f (Complex.polarCoord.symm (ρ, θ)) := by
  let A : Set ℂ := {w : ℂ | s₁ < ‖w‖ ∧ ‖w‖ ≤ s₂}
  have hAm : MeasurableSet A :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hpol := (Complex.integral_comp_polarCoord_symm (fun w : ℂ => A.indicator f w)).symm
  rw [← integral_indicator hAm, hpol]
  let R : Set (ℝ × ℝ) := Set.Ioc s₁ s₂ ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hpol_cont : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    have heq : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
        fun p => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) :=
      funext fun p => Complex.polarCoord_symm_apply p
    rw [heq]; fun_prop
  have hI_R : IntegrableOn (fun p : ℝ × ℝ => p.1 * f (Complex.polarCoord.symm p)) R := by
    refine ((continuous_fst.mul (hf.comp hpol_cont)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioo_subset_Icc_self)
  have h1 : (∫ p in polarCoord.target, p.1 • A.indicator f (Complex.polarCoord.symm p)) =
      ∫ p in R, p.1 * f (Complex.polarCoord.symm p) := by
    change (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • A.indicator f (Complex.polarCoord.symm p)) = _
    rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
        ← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    congr 1; ext ⟨ρ, θ⟩
    by_cases hρ : 0 < ρ ∧ θ ∈ Set.Ioo (-Real.pi) Real.pi
    · have hnorm : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
        simp [Complex.polarCoord_symm_apply, abs_of_pos hρ.1]
      rw [Set.indicator_of_mem (s := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) hρ]
      by_cases hR : s₁ < ρ ∧ ρ ≤ s₂
      · rw [Set.indicator_of_mem (s := R) (show (ρ, θ) ∈ R from ⟨hR, hρ.2⟩),
            Set.indicator_of_mem (s := A) (show Complex.polarCoord.symm (ρ, θ) ∈ A by rw [Set.mem_setOf_eq, hnorm]; exact hR),
            smul_eq_mul]
      · rw [Set.indicator_of_notMem (s := R) (fun hm : (ρ, θ) ∈ R => hR hm.1),
            Set.indicator_of_notMem (s := A) (fun hm => hR (by rwa [Set.mem_setOf_eq, hnorm] at hm)),
            smul_zero]
    · rw [Set.indicator_of_notMem (s := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) hρ,
          Set.indicator_of_notMem (s := R) (fun hm => hρ ⟨lt_of_le_of_lt hs₁ hm.1.1, hm.2⟩)]
  rw [h1]
  have hprod : volume.restrict R = (volume.restrict (Set.Ioc s₁ s₂)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) :=
    (Measure.prod_restrict (Set.Ioc s₁ s₂) (Set.Ioo (-Real.pi) Real.pi)).symm
  change ∫ p, p.1 * f (Complex.polarCoord.symm p) ∂(volume.restrict R) = _
  rw [hprod, integral_prod _ (by rwa [← hprod])]
  rw [intervalIntegral.integral_of_le hs]
  refine setIntegral_congr_fun measurableSet_Ioc fun ρ _ => ?_
  rw [integral_const_mul, intervalIntegral.integral_of_le (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  congr 1
  exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc

/-- Polar coordinate formula on a closed ball `closedBall 0 R` (`0 ≤ R`). -/
lemma mq3_polar_ball {R : ℝ} (hR : 0 ≤ R) {f : ℂ → ℝ} (hf : Continuous f) :
    ∫ w in Metric.closedBall (0 : ℂ) R, f w =
      ∫ ρ in (0 : ℝ)..R, ρ * ∫ θ in (-Real.pi)..Real.pi, f (Complex.polarCoord.symm (ρ, θ)) := by
  have heq : ∫ w in Metric.closedBall (0 : ℂ) R, f w = ∫ w in {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ ≤ R}, f w := by
    have hae : (Metric.closedBall (0 : ℂ) R : Set ℂ) =ᵐ[volume] {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ ≤ R} := by
      have hdiff : Metric.closedBall (0 : ℂ) R \ {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ ≤ R} ⊆ {(0 : ℂ)} := by
        intro w hw
        have h1 : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall] using hw.1
        have h2 : ¬ 0 < ‖w‖ := fun hp => hw.2 ⟨hp, h1⟩
        exact Set.mem_singleton_iff.mpr (norm_eq_zero.mp (le_antisymm (not_lt.mp h2) (norm_nonneg w)))
      have hsub : {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ ≤ R} ⊆ Metric.closedBall (0 : ℂ) R := fun w hw => by
        simpa [Metric.mem_closedBall] using hw.2
      rw [MeasureTheory.ae_eq_set]
      exact ⟨measure_mono_null hdiff (by simp), by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩
    exact MeasureTheory.setIntegral_congr_set hae
  rw [heq, mq3_polar_annulus le_rfl hR hf]

/-- Pigeonhole on `closedBall 0 (1/4)`: if `∫ F ≤ M`, some `α ∈ closedBall 0 (1/4)` satisfies `F α ≤ (16 / π) * M`. -/
lemma mq3_exists_le_avg {F : ℂ → ℝ} {M : ℝ} (hF : IntegrableOn F (Metric.closedBall (0 : ℂ) (1 / 4)))
    (hFM : ∫ α in Metric.closedBall (0 : ℂ) (1 / 4), F α ≤ M) :
    ∃ α ∈ Metric.closedBall (0 : ℂ) (1 / 4), F α ≤ (16 / Real.pi) * M := by
  by_contra hall; push Not at hall
  have hvol : (volume (Metric.closedBall (0 : ℂ) (1 / 4))).toReal = Real.pi / 16 := by
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4), ENNReal.coe_toReal]
    change (1 / 4 : ℝ) ^ 2 * Real.pi = Real.pi / 16; ring
  have hpos : 0 < (volume (Metric.closedBall (0 : ℂ) (1 / 4))).toReal := by rw [hvol]; positivity
  have hIc : IntegrableOn (fun _ : ℂ => (16 / Real.pi) * M) (Metric.closedBall (0 : ℂ) (1 / 4)) :=
    integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := (0 : ℂ)) (r := 1 / 4)).ne
  have hpos_d : 0 < ∫ α in Metric.closedBall (0 : ℂ) (1 / 4), (F α - (16 / Real.pi) * M) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_closedBall).mono fun α hα => (sub_pos.mpr (hall α hα)).le)
      (hF.sub hIc)]
    have hsub : Metric.closedBall (0 : ℂ) (1 / 4) ⊆ Function.support (fun α => F α - (16 / Real.pi) * M) :=
      fun α hα => (sub_pos.mpr (hall α hα)).ne'
    rw [Set.inter_eq_self_of_subset_right hsub]
    by_contra h0
    have hz : volume (Metric.closedBall (0 : ℂ) (1 / 4)) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
    rw [hz] at hpos; simp at hpos
  rw [integral_sub hF hIc, setIntegral_const, smul_eq_mul, Measure.real, hvol] at hpos_d
  have heq : Real.pi / 16 * ((16 / Real.pi) * M) = M := by field_simp [Real.pi_pos.ne']
  linarith only [hpos_d, heq, hFM]

/-- `L²` average of `‖p ρ - p t‖²` over `[r₁, t]` is bounded by `(t - r₁)² ∫_{r₁}^t ‖p'‖²`. -/
lemma mq3_diff_int_sq {r₁ t : ℝ} (h : r₁ ≤ t) {p p' : ℝ → ℂ}
    (hd : ∀ s ∈ Set.Icc r₁ t, HasDerivAt p (p' s) s)
    (hp'c : ContinuousOn p' (Set.Icc r₁ t)) :
    ∫ ρ in r₁..t, ‖p ρ - p t‖ ^ 2 ≤ (t - r₁) ^ 2 * ∫ s in r₁..t, ‖p' s‖ ^ 2 := by
  have hI2 : IntervalIntegrable (fun s => ‖p' s‖ ^ 2) volume r₁ t :=
    ((hp'c.norm).pow 2).intervalIntegrable_of_Icc h
  have hpt : ∀ ρ ∈ Set.Icc r₁ t, ‖p ρ - p t‖ ^ 2 ≤ (t - r₁) * ∫ s in r₁..t, ‖p' s‖ ^ 2 := fun ρ hρ => by
    have hI1 : IntervalIntegrable p' volume ρ t :=
      (hp'c.mono (Set.uIcc_subset_Icc hρ (Set.right_mem_Icc.mpr h))).intervalIntegrable
    have hftc : ∫ s in ρ..t, p' s = p t - p ρ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hd s (Set.uIcc_subset_Icc hρ (Set.right_mem_Icc.mpr h) hs)) hI1
    have hbd1 : ‖p ρ - p t‖ ≤ ∫ s in ρ..t, ‖p' s‖ := by
      rw [norm_sub_rev, ← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm hρ.2
    have hcs : (∫ s in ρ..t, ‖p' s‖) ^ 2 ≤ (t - ρ) * ∫ s in ρ..t, ‖p' s‖ ^ 2 := by
      by_cases hlen : ρ = t
      · subst hlen; simp
      · have hpos : 0 < t - ρ := sub_pos.mpr (lt_of_le_of_ne hρ.2 hlen)
        set avg := (∫ s in ρ..t, ‖p' s‖) / (t - ρ)
        have hI1n : IntervalIntegrable (fun s => ‖p' s‖) volume ρ t := hI1.norm
        have hI2n : IntervalIntegrable (fun s => ‖p' s‖ ^ 2) volume ρ t :=
          hI2.mono_set (by rw [Set.uIcc_of_le hρ.2, Set.uIcc_of_le h]; exact Set.Icc_subset_Icc hρ.1 le_rfl)
        have hnn : 0 ≤ ∫ s in ρ..t, (‖p' s‖ - avg) ^ 2 :=
          intervalIntegral.integral_nonneg hρ.2 fun _ _ => sq_nonneg _
        have hexp : ∫ s in ρ..t, (‖p' s‖ - avg) ^ 2 =
            (∫ s in ρ..t, ‖p' s‖ ^ 2) - 2 * avg * (∫ s in ρ..t, ‖p' s‖) + (t - ρ) * avg ^ 2 := by
          have hrew : (fun s => (‖p' s‖ - avg) ^ 2) = fun s => (‖p' s‖ ^ 2 - 2 * avg * ‖p' s‖) + avg ^ 2 :=
            funext fun s => by ring
          rw [hrew, intervalIntegral.integral_add (hI2n.sub (hI1n.const_mul _)) intervalIntegrable_const,
              intervalIntegral.integral_sub hI2n (hI1n.const_mul _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
        rw [hexp] at hnn
        have hcalc : (t - ρ) * avg ^ 2 - 2 * avg * (∫ s in ρ..t, ‖p' s‖) = -((∫ s in ρ..t, ‖p' s‖) ^ 2 / (t - ρ)) := by
          dsimp [avg]; field_simp [hpos.ne']; ring
        have hdiv : (∫ s in ρ..t, ‖p' s‖) ^ 2 / (t - ρ) ≤ ∫ s in ρ..t, ‖p' s‖ ^ 2 := by linarith only [hnn, hcalc]
        rwa [div_le_iff₀ hpos, mul_comm] at hdiv
    have hmono : ∫ s in ρ..t, ‖p' s‖ ^ 2 ≤ ∫ s in r₁..t, ‖p' s‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hρ.2, intervalIntegral.integral_of_le h]
      exact setIntegral_mono_set ((hp'c.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall fun s hs => ⟨lt_of_le_of_lt hρ.1 hs.1, hs.2⟩)
    calc ‖p ρ - p t‖ ^ 2 ≤ (∫ s in ρ..t, ‖p' s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbd1 2
      _ ≤ (t - ρ) * ∫ s in ρ..t, ‖p' s‖ ^ 2 := hcs
      _ ≤ (t - r₁) * ∫ s in r₁..t, ‖p' s‖ ^ 2 := mul_le_mul (by linarith only [hρ.1]) hmono
          (intervalIntegral.integral_nonneg hρ.2 fun _ _ => sq_nonneg _) (by linarith only [h])
  have hpc : ContinuousOn (fun ρ => p ρ - p t) (Set.Icc r₁ t) :=
    ContinuousOn.sub (fun s hs => ((hd s hs).continuousAt).continuousWithinAt.mono (Set.subset_univ _)) continuousOn_const
  calc ∫ ρ in r₁..t, ‖p ρ - p t‖ ^ 2
      ≤ ∫ _ρ in r₁..t, (t - r₁) * ∫ s in r₁..t, ‖p' s‖ ^ 2 :=
        intervalIntegral.integral_mono_on h ((hpc.norm.pow 2).intervalIntegrable_of_Icc h) intervalIntegrable_const hpt
    _ = (t - r₁) ^ 2 * ∫ s in r₁..t, ‖p' s‖ ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Choose a good radius `t ∈ [a + 5d/8, b]` controlling both the slice integral `f t`
    and the collar integral `∫_{t - 1/Q}^t f(s) ds`, whenever `d = b - a ≥ 16 / Q`. -/
lemma mq3_exists_good_radius {a b Q : ℝ} (hQ : 0 < Q) (hd : 16 / Q ≤ b - a)
    {f : ℝ → ℝ} (hf : Continuous f) (hfn : ∀ s, 0 ≤ f s) :
    ∃ t ∈ Set.Icc (a + 5 * (b - a) / 8) b,
      f t ≤ (16 / (3 * (b - a))) * (∫ s in (a + (b - a) / 2)..b, f s) ∧
      ∫ s in (t - 1 / Q)..t, f s ≤ (16 / (3 * (b - a) * Q)) * (∫ s in (a + (b - a) / 2)..b, f s) := by
  set d := b - a
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
  set l₀ := a + 5 * d / 8
  set l₁ := a + d / 2
  have hl_len : b - l₀ = 3 * d / 8 := by dsimp [l₀, d]; ring
  have hl_pos : 0 < b - l₀ := by rw [hl_len]; positivity
  have hl_le : l₀ ≤ b := by linarith only [hl_pos]
  let g : ℝ → ℝ := fun ρ => f ρ + Q * ∫ τ in (0 : ℝ)..(1 / Q), f (ρ - τ)
  have hg_cont : Continuous g := by
    have hsub_c : Continuous (fun ρ : ℝ => ∫ τ in Set.Ioc (0 : ℝ) (1 / Q), f (ρ - τ)) :=
      continuous_iff_continuousAt.mpr fun ρ₀ => by
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := ρ₀ - 1 - 1 / Q) (b := ρ₀ + 1)).exists_bound_of_continuousOn hf.continuousOn
        exact continuousAt_of_dominated (μ := volume.restrict (Set.Ioc 0 (1 / Q))) (bound := fun _ => M)
          (Eventually.of_forall fun ρ => (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Filter.eventually_of_mem (Metric.ball_mem_nhds ρ₀ one_pos) fun ρ hρ =>
            (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ => hM (ρ - τ) (by
              have h1 : |ρ - ρ₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hρ
              exact ⟨by linarith only [(abs_lt.mp h1).1, hτ.2], by linarith only [(abs_lt.mp h1).2, hτ.1]⟩))
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          (Eventually.of_forall fun τ => (hf.comp (continuous_id.sub continuous_const)).continuousAt)
    have hsub_c' : Continuous (fun ρ : ℝ => ∫ τ in (0 : ℝ)..(1 / Q), f (ρ - τ)) :=
      hsub_c.congr fun ρ => (intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / Q)).symm
    exact hf.add (continuous_const.mul hsub_c')
  have hI_f1 : ∫ ρ in l₀..b, f ρ ≤ ∫ s in l₁..b, f s := by
    rw [intervalIntegral.integral_of_le hl_le, intervalIntegral.integral_of_le (by dsimp [l₁, d]; linarith only [hd_pos])]
    exact setIntegral_mono_set (hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Eventually.of_forall hfn) (Eventually.of_forall fun s hs => ⟨by dsimp [l₀, l₁] at hs ⊢; linarith only [hs.1, hd_pos], hs.2⟩)
  have hI_f2 : ∫ ρ in l₀..b, (∫ τ in (0 : ℝ)..(1 / Q), f (ρ - τ)) ≤ (1 / Q) * ∫ s in l₁..b, f s := by
    have hprod_i : Integrable (fun p : ℝ × ℝ => f (p.1 - p.2))
        ((volume.restrict (Set.Ioc l₀ b)).prod (volume.restrict (Set.Ioc (0 : ℝ) (1 / Q)))) := by
      rw [Measure.prod_restrict]
      exact ((hf.comp (continuous_fst.sub continuous_snd)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hswap : ∫ ρ in l₀..b, ∫ τ in (0 : ℝ)..(1 / Q), f (ρ - τ) =
        ∫ τ in (0 : ℝ)..(1 / Q), ∫ ρ in l₀..b, f (ρ - τ) := by
      simp_rw [intervalIntegral.integral_of_le hl_le, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 1 / Q)]
      exact integral_integral_swap hprod_i
    rw [hswap]
    have hbd : ∀ τ ∈ Set.Icc (0 : ℝ) (1 / Q), ∫ ρ in l₀..b, f (ρ - τ) ≤ ∫ s in l₁..b, f s := fun τ hτ => by
      rw [intervalIntegral.integral_comp_sub_right f τ]
      rw [intervalIntegral.integral_of_le (by linarith only [hl_le]),
          intervalIntegral.integral_of_le (by dsimp [l₁, d]; linarith only [hd_pos])]
      exact setIntegral_mono_set (hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Eventually.of_forall hfn)
        (Eventually.of_forall fun s hs => ⟨by
          have hq : 1 / Q ≤ d / 16 := by
            rw [div_le_div_iff₀ hQ (by norm_num : (0 : ℝ) < 16)]
            have := (div_le_iff₀ hQ).mp hd; linarith only [this]
          dsimp [l₀, l₁] at hs ⊢; linarith only [hs.1, hτ.2, hq, hd_pos],
          by linarith only [hs.2, hτ.1]⟩)
    calc ∫ τ in (0 : ℝ)..(1 / Q), ∫ ρ in l₀..b, f (ρ - τ)
        ≤ ∫ _τ in (0 : ℝ)..(1 / Q), ∫ s in l₁..b, f s :=
          intervalIntegral.integral_mono_on (by positivity)
            ((by
              have hcont_τ : Continuous (fun τ => ∫ ρ in l₀..b, f (ρ - τ)) := by
                simp_rw [intervalIntegral.integral_of_le hl_le]
                obtain ⟨M, hM⟩ := (isCompact_Icc (a := l₀ - 1 / Q) (b := b)).exists_bound_of_continuousOn hf.continuousOn
                exact continuous_iff_continuousAt.mpr fun τ₀ => by
                  obtain ⟨M', hM'⟩ := (isCompact_Icc (a := l₀ - τ₀ - 1) (b := b - τ₀ + 1)).exists_bound_of_continuousOn hf.continuousOn
                  exact continuousAt_of_dominated (μ := volume.restrict (Set.Ioc l₀ b)) (bound := fun _ => M')
                    (Eventually.of_forall fun τ => (hf.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
                    (Filter.eventually_of_mem (Metric.ball_mem_nhds τ₀ one_pos) fun τ hτ =>
                      (ae_restrict_mem measurableSet_Ioc).mono fun ρ hρ => hM' (ρ - τ) (by
                        have h1 : |τ - τ₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hτ
                        exact ⟨by linarith only [(abs_lt.mp h1).2, hρ.1], by linarith only [(abs_lt.mp h1).1, hρ.2]⟩))
                    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
                    (Eventually.of_forall fun ρ => (hf.comp (continuous_const.sub continuous_id)).continuousAt)
              exact hcont_τ.intervalIntegrable _ _))
            intervalIntegrable_const hbd
      _ = (1 / Q) * ∫ s in l₁..b, f s := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hI_g : ∫ ρ in l₀..b, g ρ ≤ 2 * ∫ s in l₁..b, f s := by
    have hi_sub : IntervalIntegrable (fun ρ => Q * ∫ τ in (0 : ℝ)..(1 / Q), f (ρ - τ)) volume l₀ b :=
      ((hg_cont.sub hf).intervalIntegrable l₀ b).congr fun ρ _ => by dsimp [g]; ring
    have h1 := intervalIntegral.integral_add (f := f) (g := fun ρ => Q * ∫ τ in (0 : ℝ)..(1 / Q), f (ρ - τ))
      (hf.intervalIntegrable l₀ b) hi_sub
    have h2 := intervalIntegral.integral_const_mul (μ := volume) Q (fun ρ => ∫ τ in (0 : ℝ)..(1 / Q), f (ρ - τ)) (a := l₀) (b := b)
    have hmul : Q * ((1 / Q) * ∫ s in l₁..b, f s) = ∫ s in l₁..b, f s := by field_simp [hQ.ne']
    have h3 : Q * ∫ ρ in l₀..b, ∫ τ in (0 : ℝ)..(1 / Q), f (ρ - τ) ≤ ∫ s in l₁..b, f s := by
      have := mul_le_mul_of_nonneg_left hI_f2 hQ.le; linarith only [this, hmul]
    linarith only [h1, h2, hI_f1, h3]
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨l₀, Set.left_mem_Icc.mpr hl_le⟩ hg_cont.continuousOn
  have hgt : g t ≤ (16 / (3 * d)) * ∫ s in l₁..b, f s := by
    have h1 : (b - l₀) * g t ≤ ∫ ρ in l₀..b, g ρ := by
      calc (b - l₀) * g t = ∫ _ρ in l₀..b, g t := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ ∫ ρ in l₀..b, g ρ := intervalIntegral.integral_mono_on hl_le intervalIntegrable_const (hg_cont.intervalIntegrable l₀ b) hmin
    have h2 : (3 * d / 8) * g t ≤ 2 * ∫ s in l₁..b, f s := by rw [← hl_len]; linarith only [h1, hI_g]
    have h3 : g t ≤ 2 * (∫ s in l₁..b, f s) / (3 * d / 8) := by
      rwa [le_div_iff₀ (by positivity), mul_comm]
    refine h3.trans_eq ?_; field_simp [hd_pos.ne']; ring
  have hnn1 : 0 ≤ Q * ∫ τ in (0 : ℝ)..(1 / Q), f (t - τ) :=
    mul_nonneg hQ.le (intervalIntegral.integral_nonneg (by positivity) fun τ _ => hfn _)
  have hnn2 : 0 ≤ f t := hfn t
  have hsub_eq : ∫ s in (t - 1 / Q)..t, f s = ∫ τ in (0 : ℝ)..(1 / Q), f (t - τ) := by
    have h1 := intervalIntegral.integral_comp_sub_left f t (a := 0) (b := 1 / Q)
    rw [sub_zero] at h1; exact h1.symm
  refine ⟨t, ht, by dsimp [g] at hgt; linarith only [hgt, hnn1], ?_⟩
  rw [hsub_eq]
  have hq : Q * ∫ τ in (0 : ℝ)..(1 / Q), f (t - τ) ≤ (16 / (3 * d)) * ∫ s in l₁..b, f s := by
    dsimp [g] at hgt; linarith only [hgt, hnn2]
  have := mul_le_mul_of_nonneg_left hq (inv_pos.mpr hQ).le
  have hl : Q⁻¹ * (Q * ∫ τ in (0 : ℝ)..(1 / Q), f (t - τ)) = ∫ τ in (0 : ℝ)..(1 / Q), f (t - τ) := by
    field_simp [hQ.ne']
  have hr : Q⁻¹ * ((16 / (3 * d)) * ∫ s in l₁..b, f s) = (16 / (3 * d * Q)) * ∫ s in l₁..b, f s := by
    field_simp [hQ.ne', hd_pos.ne']
  linarith only [this, hl, hr]

end GeoMovingDisc
