import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1Sep
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1Compact
import Conjectures.EdgePublic.GeoMovingDiscOscillation.InteriorRegLinear

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators

namespace GeoMV1

open GeoFreeBdy

/-! ### Logarithmic radial cutoff and its Dirichlet energy -/

lemma exists_smoothTransition_deriv_bound :
    ∃ C_st : ℝ, 1 ≤ C_st ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C_st := by
  have hcd : ContDiff ℝ sm Real.smoothTransition := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcd.continuous_deriv one_le_smTop).continuousOn (s := Set.Icc (0 : ℝ) 1)
  refine ⟨max 1 B, le_max_left _ _, fun t => ?_⟩
  by_cases h0 : t < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds h0) fun s hs => Real.smoothTransition.zero_of_nonpos hs.le
    rw [hev.deriv_eq, deriv_const, abs_zero]; linarith [le_max_left (1 : ℝ) B]
  · by_cases h1 : 1 < t
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr h1)) fun s hs => Real.smoothTransition.one_of_one_le hs.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; linarith [le_max_left (1 : ℝ) B]
    · have h := hB t ⟨not_lt.mp h0, not_lt.mp h1⟩
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_right _ _)

private lemma mv1_log_cutoff_grad_bd {C_st R : ℝ} (hR : 2 ≤ R) (hCst : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C_st)
    (hlogR_pos : 0 < Real.log R)
    (g : ℂ → ℝ) (hg_def : g = fun z => 2 - Real.log (z.re ^ 2 + z.im ^ 2) / (2 * Real.log R))
    (η : ℂ → ℝ) (hη_def : η = fun z => Real.smoothTransition (g z))
    (hns : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2)
    (hη_one : ∀ z : ℂ, ‖z‖ ≤ R → η z = 1) (hη_zero : ∀ z : ℂ, R ^ 2 ≤ ‖z‖ → η z = 0) :
    ∀ z : ℂ,
      (‖z‖ < R ∨ R ^ 2 < ‖z‖ → dx η z = 0 ∧ dy η z = 0) ∧
      (R ≤ ‖z‖ → dx η z ^ 2 + dy η z ^ 2 ≤ 2 * C_st ^ 2 / (‖z‖ ^ 2 * Real.log R ^ 2)) := by
  subst hg_def; subst hη_def
  intro z; constructor
  · rintro (hlt | hgt)
    · have hev : ∀ᶠ w in 𝓝 z, Real.smoothTransition (2 - Real.log (w.re ^ 2 + w.im ^ 2) / (2 * Real.log R)) = 1 :=
        Filter.eventually_of_mem ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := R)).mem_nhds
          (by simpa [Metric.mem_ball, dist_zero_right] using hlt))
          fun w hw => hη_one w (by simpa [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < R).le
      exact ⟨by unfold dx; rw [((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
          (by
            have hcont : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := continuousAt_const.add Complex.continuous_ofReal.continuousAt
            exact hcont.tendsto.eventually (by rw [Complex.ofReal_zero, add_zero]; exact hev))).deriv],
        by unfold dy; rw [((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
          (by
            have hcont : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
              continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
            exact hcont.tendsto.eventually (by rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hev))).deriv]⟩
    · have hev : ∀ᶠ w in 𝓝 z, Real.smoothTransition (2 - Real.log (w.re ^ 2 + w.im ^ 2) / (2 * Real.log R)) = 0 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt)
          fun w hw => hη_zero w (le_of_lt hw)
      exact ⟨by unfold dx; rw [((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
          (by
            have hcont : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := continuousAt_const.add Complex.continuous_ofReal.continuousAt
            exact hcont.tendsto.eventually (by rw [Complex.ofReal_zero, add_zero]; exact hev))).deriv],
        by unfold dy; rw [((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
          (by
            have hcont : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
              continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
            exact hcont.tendsto.eventually (by rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hev))).deriv]⟩
  · intro hge
    have hpos : 0 < z.re ^ 2 + z.im ^ 2 := by rw [hns]; nlinarith
    have hnz : ‖z‖ ≠ 0 := by intro h; rw [h] at hge; linarith
    have hdx_g : HasDerivAt (fun t : ℝ => 2 - Real.log ((z + (t : ℂ)).re ^ 2 + (z + (t : ℂ)).im ^ 2) / (2 * Real.log R))
        (-z.re / (‖z‖ ^ 2 * Real.log R)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (z.re + t) ^ 2 + z.im ^ 2) (2 * z.re) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add z.re).pow 2).add_const _ |>.congr_deriv (by dsimp only [id]; ring)
      have h2 := ((Real.hasDerivAt_log (by simpa using hpos.ne')).comp 0 h1).div_const (2 * Real.log R)
      refine (h2.const_sub 2).congr_deriv ?_ |>.congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp)
      rw [show (z.re + 0) ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 by rw [add_zero, hns]]
      field_simp [hlogR_pos.ne', hnz]
    have hdy_g : HasDerivAt (fun t : ℝ => 2 - Real.log ((z + Complex.I * (t : ℂ)).re ^ 2 + (z + Complex.I * (t : ℂ)).im ^ 2) / (2 * Real.log R))
        (-z.im / (‖z‖ ^ 2 * Real.log R)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => z.re ^ 2 + (z.im + t) ^ 2) (2 * z.im) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add z.im).pow 2).const_add _ |>.congr_deriv (by dsimp only [id]; ring)
      have h2 := ((Real.hasDerivAt_log (by simpa using hpos.ne')).comp 0 h1).div_const (2 * Real.log R)
      refine (h2.const_sub 2).congr_deriv ?_ |>.congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp)
      rw [show z.re ^ 2 + (z.im + 0) ^ 2 = ‖z‖ ^ 2 by rw [add_zero, hns]]
      field_simp [hlogR_pos.ne', hnz]
    set g0 : ℝ := 2 - Real.log (z.re ^ 2 + z.im ^ 2) / (2 * Real.log R)
    have hst_diff : DifferentiableAt ℝ Real.smoothTransition g0 :=
      (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero g0
    have hst_d : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition g0) g0 := hst_diff.hasDerivAt
    have hdx_η : dx (fun w => Real.smoothTransition (2 - Real.log (w.re ^ 2 + w.im ^ 2) / (2 * Real.log R))) z =
        deriv Real.smoothTransition g0 * (-z.re / (‖z‖ ^ 2 * Real.log R)) := by
      have h0 : 2 - Real.log ((z + ((0 : ℝ) : ℂ)).re ^ 2 + (z + ((0 : ℝ) : ℂ)).im ^ 2) / (2 * Real.log R) = g0 := by
        simp [g0]
      have hd := (HasDerivAt.comp (0 : ℝ) (h0.symm ▸ hst_d) hdx_g).deriv
      rw [h0] at hd; exact hd
    have hdy_η : dy (fun w => Real.smoothTransition (2 - Real.log (w.re ^ 2 + w.im ^ 2) / (2 * Real.log R))) z =
        deriv Real.smoothTransition g0 * (-z.im / (‖z‖ ^ 2 * Real.log R)) := by
      have h0 : 2 - Real.log ((z + Complex.I * ((0 : ℝ) : ℂ)).re ^ 2 + (z + Complex.I * ((0 : ℝ) : ℂ)).im ^ 2) / (2 * Real.log R) = g0 := by
        simp [g0]
      have hd := (HasDerivAt.comp (0 : ℝ) (h0.symm ▸ hst_d) hdy_g).deriv
      rw [h0] at hd; exact hd
    rw [hdx_η, hdy_η]
    have hd_sq : deriv Real.smoothTransition g0 ^ 2 ≤ C_st ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCst g0) 2
    have hsum : (deriv Real.smoothTransition g0 * (-z.re / (‖z‖ ^ 2 * Real.log R))) ^ 2 +
        (deriv Real.smoothTransition g0 * (-z.im / (‖z‖ ^ 2 * Real.log R))) ^ 2 =
        deriv Real.smoothTransition g0 ^ 2 / (‖z‖ ^ 2 * Real.log R ^ 2) := by
      have hreim : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := hns z
      have hden : ‖z‖ ^ 2 * Real.log R ^ 2 ≠ 0 := by positivity
      calc _ = deriv Real.smoothTransition g0 ^ 2 * (z.re ^ 2 + z.im ^ 2) / (‖z‖ ^ 4 * Real.log R ^ 2) := by
            field_simp [hlogR_pos.ne', hnz]
        _ = deriv Real.smoothTransition g0 ^ 2 / (‖z‖ ^ 2 * Real.log R ^ 2) := by
            rw [hreim]; field_simp [hlogR_pos.ne', hnz]
    rw [hsum]
    calc _ ≤ C_st ^ 2 / (‖z‖ ^ 2 * Real.log R ^ 2) :=
          div_le_div_of_nonneg_right hd_sq (by positivity)
      _ ≤ 2 * C_st ^ 2 / (‖z‖ ^ 2 * Real.log R ^ 2) :=
          div_le_div_of_nonneg_right (by linarith [sq_nonneg C_st]) (by positivity)

/-- Smooth radial logarithmic cutoff `η_R`: `1` on `closedBall 0 R`, `0` outside `ball 0 (R^2)`,
    with Dirichlet energy `≤ C_log / log R` via dyadic annuli. -/
lemma exists_log_cutoff :
    ∃ C_log : ℝ, 0 < C_log ∧ ∀ R : ℝ, 2 ≤ R →
      ∃ η : ℂ → ℝ, ContDiff ℝ sm η ∧
        (∀ z : ℂ, 0 ≤ η z ∧ η z ≤ 1) ∧
        (∀ z : ℂ, ‖z‖ ≤ R → η z = 1) ∧
        (∀ z : ℂ, R ^ 2 ≤ ‖z‖ → η z = 0) ∧
        (∀ z : ℂ, dx η z ^ 2 + dy η z ^ 2 ≤ C_log) ∧
        (∫ z in Metric.ball (0 : ℂ) (R ^ 2), (dx η z ^ 2 + dy η z ^ 2)) ≤ C_log / Real.log R := by
  obtain ⟨C_st, hCst1, hCst⟩ := exists_smoothTransition_deriv_bound
  set C_log : ℝ := 16 * Real.pi * C_st ^ 2 * (1 / Real.log 2 + 1 / Real.log 2) + 8 * C_st ^ 2
  refine ⟨C_log, by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity, fun R hR => ?_⟩
  have hlogR_ge : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR_pos : 0 < Real.log R := lt_of_lt_of_le hlog2_pos hlogR_ge
  let g : ℂ → ℝ := fun z => 2 - Real.log (z.re ^ 2 + z.im ^ 2) / (2 * Real.log R)
  let η : ℂ → ℝ := fun z => Real.smoothTransition (g z)
  have hns : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hg_eq : ∀ z : ℂ, z ≠ 0 → g z = 2 - Real.log ‖z‖ / Real.log R := fun z hz => by
    dsimp [g]; rw [hns z, Real.log_pow]; push_cast; field_simp [hlogR_pos.ne']
  have hη_one : ∀ z : ℂ, ‖z‖ ≤ R → η z = 1 := fun z hz => by
    by_cases hz0 : z = 0
    · subst hz0; simp [η, g, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]
    · dsimp [η]; rw [hg_eq z hz0]
      refine Real.smoothTransition.one_of_one_le ?_
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hle : Real.log ‖z‖ / Real.log R ≤ 1 := by
        rw [div_le_one hlogR_pos]; exact Real.log_le_log hpos hz
      linarith
  have hη_zero : ∀ z : ℂ, R ^ 2 ≤ ‖z‖ → η z = 0 := fun z hz => by
    have hz0 : z ≠ 0 := fun h => by subst h; simp at hz; nlinarith
    dsimp [η]; rw [hg_eq z hz0]
    refine Real.smoothTransition.zero_of_nonpos ?_
    have hge : 2 ≤ Real.log ‖z‖ / Real.log R := by
      rw [le_div_iff₀ hlogR_pos]
      have : Real.log (R ^ 2) = 2 * Real.log R := by rw [Real.log_pow]; push_cast; ring
      rw [← this]; exact Real.log_le_log (by positivity) hz
    linarith
  have hη_cd : ContDiff ℝ sm η := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hlt : ‖z‖ < R
    · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := R)).mem_nhds
          (by simpa [Metric.mem_ball, dist_zero_right] using hlt))
          fun w hw => hη_one w (by simpa [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < R).le)
    · have hpos : 0 < z.re ^ 2 + z.im ^ 2 := by rw [hns]; nlinarith [not_lt.mp hlt]
      have hcd_ns : ContDiffAt ℝ sm (fun w : ℂ => w.re ^ 2 + w.im ^ 2) z :=
        ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).contDiffAt
      have hcd_g : ContDiffAt ℝ sm g z :=
        contDiffAt_const.sub ((Real.contDiffAt_log.mpr hpos.ne').comp z hcd_ns |>.div_const _)
      exact (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp z hcd_g
  have hgrad_bd := mv1_log_cutoff_grad_bd hR hCst hlogR_pos g rfl η rfl hns hη_one hη_zero
  refine ⟨η, hη_cd, fun z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    hη_one, hη_zero, ?_, ?_⟩
  · intro z
    by_cases hlt : ‖z‖ < R
    · obtain ⟨h1, h2⟩ := (hgrad_bd z).1 (Or.inl hlt); rw [h1, h2]; dsimp [C_log]
      have h0 : 0 ≤ C_st := by linarith
      have : 0 ≤ 16 * Real.pi * C_st ^ 2 * (1 / Real.log 2 + 1 / Real.log 2) + 8 * C_st ^ 2 := by positivity
      linarith
    · have hb := (hgrad_bd z).2 (not_lt.mp hlt)
      have hden : 1 ≤ ‖z‖ ^ 2 * Real.log R ^ 2 := by
        have h12 : Real.log 2 ≥ 1 / 2 := by
          have := Real.log_two_gt_d9; linarith
        have hprod : 1 ≤ ‖z‖ * Real.log R := by nlinarith [not_lt.mp hlt, hlogR_ge, hR]
        nlinarith [sq_nonneg (‖z‖ * Real.log R - 1)]
      have hle : 2 * C_st ^ 2 / (‖z‖ ^ 2 * Real.log R ^ 2) ≤ 2 * C_st ^ 2 :=
        div_le_self (by positivity) hden
      dsimp [C_log]
      have hpi : 0 ≤ 16 * Real.pi * C_st ^ 2 * (1 / Real.log 2 + 1 / Real.log 2) := by positivity
      linarith [sq_nonneg C_st]
  · -- Dyadic annulus decomposition over `0 ≤ k ≤ N`, `2^N ≥ R`!
    set N : ℕ := Nat.ceil (Real.log R / Real.log 2)
    have h2N : R ≤ (2 : ℝ) ^ N := by
      have h1 : Real.log R ≤ (N : ℝ) * Real.log 2 := by
        have := Nat.le_ceil (Real.log R / Real.log 2)
        exact (div_le_iff₀ hlog2_pos).mp this
      have h2 : Real.log R ≤ Real.log ((2 : ℝ) ^ N) := by rwa [Real.log_pow]
      exact (Real.log_le_log_iff (by linarith) (by positivity)).mp h2
    have hN_le : ((N + 1 : ℕ) : ℝ) ≤ Real.log R / Real.log 2 + 2 := by
      have := Nat.ceil_lt_add_one (div_nonneg hlogR_pos.le hlog2_pos.le)
      push_cast; linarith
    let A_k : ℕ → Set ℂ := fun k => {z : ℂ | (2 : ℝ) ^ k * R ≤ ‖z‖ ∧ ‖z‖ < (2 : ℝ) ^ (k + 1) * R}
    have hAk_meas : ∀ k, MeasurableSet (A_k k) := fun k =>
      (isClosed_le continuous_const continuous_norm).measurableSet.inter
        (isOpen_lt continuous_norm continuous_const).measurableSet
    have hAk_sub : ∀ k, A_k k ⊆ Metric.ball (0 : ℂ) ((2 : ℝ) ^ (k + 1) * R) := fun k z hz => by
      simpa [Metric.mem_ball, dist_zero_right] using hz.2
    have hcov : Metric.ball (0 : ℂ) (R ^ 2) ∩ {z : ℂ | R ≤ ‖z‖} ⊆ ⋃ k ∈ Finset.range (N + 1), A_k k := by
      intro z ⟨hz_b, hz_lo⟩
      have hz_hi : ‖z‖ < (2 : ℝ) ^ N * R := by
        have : ‖z‖ < R ^ 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz_b
        nlinarith [h2N]
      have hhex : ∃ k : ℕ, ‖z‖ < (2 : ℝ) ^ (k + 1) * R := ⟨N, by
        have : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1) := by rw [pow_succ]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ N by positivity]
        nlinarith⟩
      let k := Nat.find hhex
      have hk_hi : ‖z‖ < (2 : ℝ) ^ (k + 1) * R := Nat.find_spec hhex
      have hk_le : k ≤ N := by
        by_contra hgt; push Not at hgt
        have h1 := Nat.find_min hhex (show N < k by omega)
        have h2 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1) := by rw [pow_succ]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ N by positivity]
        exact h1 (by nlinarith)
      have hk_lo : (2 : ℝ) ^ k * R ≤ ‖z‖ := by
        cases hke : k with
        | zero => rw [pow_zero, one_mul]; exact hz_lo
        | succ k' => exact not_lt.mp (Nat.find_min hhex (by omega))
      exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), hk_lo, hk_hi⟩
    have hf_cd : ContDiff ℝ sm (fun z => dx η z ^ 2 + dy η z ^ 2) :=
      ((contDiff_dx hη_cd).pow 2).add ((contDiff_dy hη_cd).pow 2)
    have hf_int : IntegrableOn (fun z => dx η z ^ 2 + dy η z ^ 2) (Metric.ball (0 : ℂ) (R ^ 2)) :=
      ((cont_of_sm hf_cd).continuousOn.integrableOn_compact (isCompact_closedBall 0 (R ^ 2))).mono_set
        Metric.ball_subset_closedBall
    have heq_rest : ∫ z in Metric.ball (0 : ℂ) (R ^ 2), (dx η z ^ 2 + dy η z ^ 2) =
        ∫ z in Metric.ball (0 : ℂ) (R ^ 2) ∩ {z : ℂ | R ≤ ‖z‖}, (dx η z ^ 2 + dy η z ^ 2) := by
      have hdiff : ∫ z in Metric.ball (0 : ℂ) (R ^ 2), (dx η z ^ 2 + dy η z ^ 2) =
          (∫ z in Metric.ball (0 : ℂ) (R ^ 2) ∩ {z : ℂ | R ≤ ‖z‖}, (dx η z ^ 2 + dy η z ^ 2)) +
          (∫ z in Metric.ball (0 : ℂ) (R ^ 2) ∩ {z : ℂ | ‖z‖ < R}, (dx η z ^ 2 + dy η z ^ 2)) := by
        have hm1 : MeasurableSet (Metric.ball (0 : ℂ) (R ^ 2) ∩ {z : ℂ | R ≤ ‖z‖}) :=
          measurableSet_ball.inter (isClosed_le continuous_const continuous_norm).measurableSet
        have hm2 : MeasurableSet (Metric.ball (0 : ℂ) (R ^ 2) ∩ {z : ℂ | ‖z‖ < R}) :=
          measurableSet_ball.inter (isOpen_lt continuous_norm continuous_const).measurableSet
        have hdisj : Disjoint (Metric.ball (0 : ℂ) (R ^ 2) ∩ {z : ℂ | R ≤ ‖z‖})
            (Metric.ball (0 : ℂ) (R ^ 2) ∩ {z : ℂ | ‖z‖ < R}) :=
          Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr (show R ≤ _ from h1.2) (show _ < R from h2.2)
        have hun : Metric.ball (0 : ℂ) (R ^ 2) =
            (Metric.ball (0 : ℂ) (R ^ 2) ∩ {z : ℂ | R ≤ ‖z‖}) ∪
            (Metric.ball (0 : ℂ) (R ^ 2) ∩ {z : ℂ | ‖z‖ < R}) := by
          ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · intro hz; by_cases h : R ≤ ‖z‖; exact Or.inl ⟨hz, h⟩; exact Or.inr ⟨hz, not_le.mp h⟩
          · rintro (h | h) <;> exact h.1
        conv_lhs => rw [hun]
        exact setIntegral_union hdisj hm2 (hf_int.mono_set Set.inter_subset_left) (hf_int.mono_set Set.inter_subset_left)
      have hz0 : ∫ z in Metric.ball (0 : ℂ) (R ^ 2) ∩ {z : ℂ | ‖z‖ < R}, (dx η z ^ 2 + dy η z ^ 2) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun z hz => by
          obtain ⟨h1, h2⟩ := (hgrad_bd z).1 (Or.inl hz.2); rw [h1, h2]; ring
      rw [hdiff, hz0, add_zero]
    rw [heq_rest]
    have hfin_int : ∀ k, IntegrableOn (fun z => dx η z ^ 2 + dy η z ^ 2) (A_k k) := fun k =>
      ((cont_of_sm hf_cd).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 ((2 : ℝ) ^ (k + 1) * R))).mono_set ((hAk_sub k).trans Metric.ball_subset_closedBall)
    have hstep_sum : ∫ z in Metric.ball (0 : ℂ) (R ^ 2) ∩ {z : ℂ | R ≤ ‖z‖}, (dx η z ^ 2 + dy η z ^ 2) ≤
        ∑ k ∈ Finset.range (N + 1), ∫ z in A_k k, (dx η z ^ 2 + dy η z ^ 2) := by
      have hiU : IntegrableOn (fun z => dx η z ^ 2 + dy η z ^ 2) (⋃ k ∈ Finset.range (N + 1), A_k k) :=
        integrableOn_finset_iUnion.mpr fun k _ => hfin_int k
      refine (setIntegral_mono_set hiU (Eventually.of_forall fun _ => by positivity)
        (Eventually.of_forall hcov)).trans ?_
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range (N + 1)) : Set ℕ) A_k := by
        intro i _ j _ hij
        refine Set.disjoint_left.mpr fun z hi hj => ?_
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hle : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith [hi.2, hj.1]
        · have hle : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith [hj.2, hi.1]
      exact (integral_biUnion_finset (Finset.range (N + 1)) (fun k _ => hAk_meas k) hdisj
        (fun k _ => hfin_int k)).le
    have hAk_bd : ∀ k : ℕ, ∫ z in A_k k, (dx η z ^ 2 + dy η z ^ 2) ≤
        8 * Real.pi * C_st ^ 2 / Real.log R ^ 2 := fun k => by
      have hconst_le : ∀ z ∈ A_k k, dx η z ^ 2 + dy η z ^ 2 ≤
          2 * C_st ^ 2 / (((2 : ℝ) ^ k * R) ^ 2 * Real.log R ^ 2) := fun z hz => by
        have h1 : R ≤ ‖z‖ := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          nlinarith [hz.1]
        exact ((hgrad_bd z).2 h1).trans <|
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz.1 2) (by positivity))
      have hvol_le : (volume (A_k k)).toReal ≤ 4 * Real.pi * ((2 : ℝ) ^ k * R) ^ 2 := by
        have hle := measure_mono (μ := volume) (hAk_sub k)
        have hfin : volume (Metric.ball (0 : ℂ) ((2 : ℝ) ^ (k + 1) * R)) ≠ ⊤ := by
          rw [Complex.volume_ball]
          exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
        have hto := ENNReal.toReal_mono hfin hle
        rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal] at hto
        have hpi : (NNReal.pi : ℝ) = Real.pi := rfl
        rw [hpi, pow_succ] at hto
        ring_nf at hto ⊢; exact hto
      calc ∫ z in A_k k, (dx η z ^ 2 + dy η z ^ 2)
          ≤ ∫ _ in A_k k, (2 * C_st ^ 2 / (((2 : ℝ) ^ k * R) ^ 2 * Real.log R ^ 2)) :=
            setIntegral_mono_on (hfin_int k)
              (integrableOn_const (by
                have hfin : volume (Metric.ball (0 : ℂ) ((2 : ℝ) ^ (k + 1) * R)) ≠ ⊤ := by
                  rw [Complex.volume_ball]
                  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
                exact (lt_of_le_of_lt (measure_mono (hAk_sub k)) (lt_top_iff_ne_top.mpr hfin)).ne))
              (hAk_meas k) hconst_le
        _ = (volume (A_k k)).toReal * (2 * C_st ^ 2 / (((2 : ℝ) ^ k * R) ^ 2 * Real.log R ^ 2)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ ≤ (4 * Real.pi * ((2 : ℝ) ^ k * R) ^ 2) *
            (2 * C_st ^ 2 / (((2 : ℝ) ^ k * R) ^ 2 * Real.log R ^ 2)) :=
            mul_le_mul_of_nonneg_right hvol_le (by positivity)
        _ = 8 * Real.pi * C_st ^ 2 / Real.log R ^ 2 := by
            field_simp [(by positivity : ((2 : ℝ) ^ k * R) ≠ 0), hlogR_pos.ne']; ring
    calc _ ≤ ∑ _k ∈ Finset.range (N + 1), (8 * Real.pi * C_st ^ 2 / Real.log R ^ 2) :=
          hstep_sum.trans (Finset.sum_le_sum fun k _ => hAk_bd k)
      _ = ((N + 1 : ℕ) : ℝ) * (8 * Real.pi * C_st ^ 2 / Real.log R ^ 2) := by simp
      _ ≤ (Real.log R / Real.log 2 + 2) * (8 * Real.pi * C_st ^ 2 / Real.log R ^ 2) :=
          mul_le_mul_of_nonneg_right hN_le (by positivity)
      _ = (8 * Real.pi * C_st ^ 2 * (1 / Real.log 2 + 2 / Real.log R)) / Real.log R := by
          field_simp [hlogR_pos.ne', hlog2_pos.ne']
      _ ≤ C_log / Real.log R := by
          refine div_le_div_of_nonneg_right ?_ hlogR_pos.le
          have h2div : 2 / Real.log R ≤ 2 / Real.log 2 :=
            div_le_div_of_nonneg_left (by norm_num) hlog2_pos hlogR_ge
          dsimp [C_log]
          have hterm : 8 * Real.pi * C_st ^ 2 * (1 / Real.log 2 + 2 / Real.log R) ≤
              16 * Real.pi * C_st ^ 2 * (1 / Real.log 2 + 1 / Real.log 2) := by
            have h1 : 1 / Real.log 2 + 2 / Real.log R ≤ 2 * (1 / Real.log 2 + 1 / Real.log 2) := by
              have hinv : (2 : ℝ) / Real.log 2 = 2 * (1 / Real.log 2) := by ring
              have hpos_i : 0 ≤ 1 / Real.log 2 := by positivity
              linarith
            have h2 : 0 ≤ 8 * Real.pi * C_st ^ 2 := by positivity
            nlinarith
          linarith [sq_nonneg C_st]

/-! ### Main `MV2` theorem: no zero arcs for planar local minimizers -/

private lemma mv1_dxc_add {f g : ℂ → ℂ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g) (z : ℂ) :
    dxc (fun w => f w + g w) z = dxc f z + dxc g z := by
  have hl : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z
  have h1 := (diff_of_sm hf (z + ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have h2 := (diff_of_sm hg (z + ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  rw [Complex.ofReal_zero, add_zero, ← deriv_x_eq_fderiv (diff_of_sm hf z)] at h1
  rw [Complex.ofReal_zero, add_zero, ← deriv_x_eq_fderiv (diff_of_sm hg z)] at h2
  unfold dxc; exact (h1.add h2).deriv

private lemma mv1_dyc_add {f g : ℂ → ℂ} (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g) (z : ℂ) :
    dyc (fun w => f w + g w) z = dyc f z + dyc g z := by
  have hl : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add z
  have h1 := (diff_of_sm hf (z + Complex.I * ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have h2 := (diff_of_sm hg (z + Complex.I * ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  rw [Complex.ofReal_zero, mul_zero, add_zero, ← deriv_y_eq_fderiv (diff_of_sm hf z)] at h1
  rw [Complex.ofReal_zero, mul_zero, add_zero, ← deriv_y_eq_fderiv (diff_of_sm hg z)] at h2
  unfold dyc; exact (h1.add h2).deriv

private lemma mv1_cont_planar (b : ℝ) {w : ℂ → ℂ} (hw : ContDiff ℝ sm w) :
    Continuous (planarDens b w) := by
  have hcx : ContDiff ℝ sm (covX0 w) :=
    (contDiff_dxc hw).sub ((contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.neg.div_const 2))).mul hw)
  have hcy : ContDiff ℝ sm (covY0 w) :=
    (contDiff_dyc hw).sub ((contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.div_const 2))).mul hw)
  have hns : ∀ f : ℂ → ℂ, ContDiff ℝ sm f → Continuous (fun z => ‖f z‖ ^ 2) := fun f hf => by
    rw [show (fun z => ‖f z‖ ^ 2) = fun z => (f z).re ^ 2 + (f z).im ^ 2 from
      funext fun z => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
    exact (((Complex.reCLM.continuous.comp (cont_of_sm hf)).pow 2).add
      ((Complex.imCLM.continuous.comp (cont_of_sm hf)).pow 2))
  unfold planarDens
  exact (continuous_const.mul ((hns _ hcx).add (hns _ hcy))).add
    (((continuous_const.sub (hns _ hw)).pow 2).div_const 2)

private lemma mv1_int_planar (b R : ℝ) {w : ℂ → ℂ} (hw : ContDiff ℝ sm w) :
    IntegrableOn (planarDens b w) (Metric.ball (0 : ℂ) R) :=
  ((mv1_cont_planar b hw).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
    Metric.ball_subset_closedBall

private lemma mv1_int_L {u : ℂ → ℂ} {α : ℂ → ℝ} (hu : ContDiff ℝ sm u) (hα : ContDiff ℝ sm α) (R : ℝ) :
    IntegrableOn (fun z =>
      dx α z * (covX0 u z * starRingEnd ℂ (Complex.I * u z)).re +
      dy α z * (covY0 u z * starRingEnd ℂ (Complex.I * u z)).re)
      (Metric.ball (0 : ℂ) R) := by
  have hcx : ContDiff ℝ sm (covX0 u) :=
    (contDiff_dxc hu).sub ((contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.neg.div_const 2))).mul hu)
  have hcy : ContDiff ℝ sm (covY0 u) :=
    (contDiff_dyc hu).sub ((contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.div_const 2))).mul hu)
  have hcont : Continuous (fun z =>
      dx α z * (covX0 u z * starRingEnd ℂ (Complex.I * u z)).re +
      dy α z * (covY0 u z * starRingEnd ℂ (Complex.I * u z)).re) := by
    have hre_mul : ∀ f g : ℂ → ℂ, Continuous f → Continuous g →
        Continuous (fun z => (f z * starRingEnd ℂ (Complex.I * g z)).re) := fun f g hf hg => by
      have : (fun z => (f z * starRingEnd ℂ (Complex.I * g z)).re) =
          fun z => (f z).im * (g z).re - (f z).re * (g z).im :=
        funext fun z => by simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      rw [this]
      exact ((Complex.continuous_im.comp hf).mul (Complex.continuous_re.comp hg)).sub
        ((Complex.continuous_re.comp hf).mul (Complex.continuous_im.comp hg))
    exact ((cont_of_sm (contDiff_dx hα)).mul (hre_mul _ _ (cont_of_sm hcx) (cont_of_sm hu))).add
      ((cont_of_sm (contDiff_dy hα)).mul (hre_mul _ _ (cont_of_sm hcy) (cont_of_sm hu)))
  exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
    Metric.ball_subset_closedBall

private lemma mv1_int_Q {u : ℂ → ℂ} {α : ℂ → ℝ} (hu : ContDiff ℝ sm u) (hα : ContDiff ℝ sm α) (R : ℝ) :
    IntegrableOn (fun z => (dx α z ^ 2 + dy α z ^ 2) * ‖u z‖ ^ 2) (Metric.ball (0 : ℂ) R) := by
  have hcont : Continuous (fun z => (dx α z ^ 2 + dy α z ^ 2) * ‖u z‖ ^ 2) :=
    (((cont_of_sm (contDiff_dx hα)).pow 2).add ((cont_of_sm (contDiff_dy hα)).pow 2)).mul
      ((continuous_norm.comp (cont_of_sm hu)).pow 2)
  exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
    Metric.ball_subset_closedBall

private lemma mv1_sq_add_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  linarith [sq_nonneg (a - b)]

private lemma mv1_noarc_conv_bound {b C_st G : ℝ} (hb_pos : 0 < b) (hG1 : 1 ≤ G) (hCst1 : 1 ≤ C_st)
    {u ψ : ℂ → ℂ} {α_val χx χy : ℝ} {z : ℂ}
    (hdux : ‖dxc u z‖ ≤ G) (hduy : ‖dyc u z‖ ≤ G)
    (hχx : |χx| * ‖u z‖ ≤ 2 * C_st * G) (hχy : |χy| * ‖u z‖ ≤ 2 * C_st * G)
    (hu_bd : ‖u z‖ ≤ 1) (hψ_G : ‖ψ z‖ ≤ G) (hdxψ_G : ‖dxc ψ z‖ ≤ G) (hdyψ_G : ‖dyc ψ z‖ ≤ G)
    (hzn : ‖z‖ ≤ G)
    {vn : ℂ → ℂ} (hvn_val : vn z = Complex.exp (Complex.I * (α_val : ℂ)) * u z)
    (hx : dxc vn z = Complex.exp (Complex.I * (α_val : ℂ)) * (dxc u z + Complex.I * ((Real.pi * χx : ℝ) : ℂ) * u z))
    (hy : dyc vn z = Complex.exp (Complex.I * (α_val : ℂ)) * (dyc u z + Complex.I * ((Real.pi * χy : ℝ) : ℂ) * u z))
    (hdx_add : dxc (fun w => vn w + ψ w) z = dxc vn z + dxc ψ z)
    (hdy_add : dyc (fun w => vn w + ψ w) z = dyc vn z + dyc ψ z) :
    planarDens b (fun w => vn w + ψ w) z ≤
      b * (2 * (2 * G + 2 * Real.pi * C_st * G + G * G) ^ 2) + (1 + 4 * G ^ 2) ^ 2 / 2 := by
  let _ := hCst1
  have hA0x_G : |A0x z| ≤ G / 2 := by
    dsimp [A0x]; rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [(Complex.abs_im_le_norm z).trans hzn]
  have hA0y_G : |A0y z| ≤ G / 2 := by
    dsimp [A0y]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [(Complex.abs_re_le_norm z).trans hzn]
  have hv_G : ‖vn z + ψ z‖ ≤ 2 * G := by
    have hvn1 : ‖vn z‖ ≤ 1 := by
      rw [hvn_val, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]; exact hu_bd
    calc _ ≤ ‖vn z‖ + ‖ψ z‖ := norm_add_le _ _
      _ ≤ 1 + G := add_le_add hvn1 hψ_G
      _ ≤ 2 * G := by linarith
  have hcx_le : ‖covX0 (fun w => vn w + ψ w) z‖ ≤ 2 * G + 2 * Real.pi * C_st * G + G * G := by
    unfold covX0; rw [hdx_add, hx]
    have hdvn : ‖Complex.exp (Complex.I * (α_val : ℂ)) *
        (dxc u z + Complex.I * ((Real.pi * χx : ℝ) : ℂ) * u z)‖ ≤
        G + 2 * Real.pi * C_st * G := by
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
      refine (norm_add_le _ _).trans (add_le_add hdux ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos Real.pi_pos, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hχx Real.pi_pos.le).trans_eq (by ring)
    calc _ ≤ ‖_‖ + ‖dxc ψ z‖ + ‖Complex.I * (A0x z : ℂ) * (vn z + ψ z)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (G + 2 * Real.pi * C_st * G) + G + |A0x z| * ‖vn z + ψ z‖ := by
          refine add_le_add (add_le_add hdvn hdxψ_G) ?_
          simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * G + 2 * Real.pi * C_st * G + (G / 2) * (2 * G) := by
          have := mul_le_mul hA0x_G hv_G (norm_nonneg _) (by positivity); linarith
      _ = 2 * G + 2 * Real.pi * C_st * G + G * G := by ring
  have hcy_le : ‖covY0 (fun w => vn w + ψ w) z‖ ≤ 2 * G + 2 * Real.pi * C_st * G + G * G := by
    unfold covY0; rw [hdy_add, hy]
    have hdvn : ‖Complex.exp (Complex.I * (α_val : ℂ)) *
        (dyc u z + Complex.I * ((Real.pi * χy : ℝ) : ℂ) * u z)‖ ≤
        G + 2 * Real.pi * C_st * G := by
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
      refine (norm_add_le _ _).trans (add_le_add hduy ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos Real.pi_pos, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hχy Real.pi_pos.le).trans_eq (by ring)
    calc _ ≤ ‖_‖ + ‖dyc ψ z‖ + ‖Complex.I * (A0y z : ℂ) * (vn z + ψ z)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (G + 2 * Real.pi * C_st * G) + G + |A0y z| * ‖vn z + ψ z‖ := by
          refine add_le_add (add_le_add hdvn hdyψ_G) ?_
          simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * G + 2 * Real.pi * C_st * G + (G / 2) * (2 * G) := by
          have := mul_le_mul hA0y_G hv_G (norm_nonneg _) (by positivity); linarith
      _ = 2 * G + 2 * Real.pi * C_st * G + G * G := by ring
  have hpot : (1 - ‖vn z + ψ z‖ ^ 2) ^ 2 ≤ (1 + 4 * G ^ 2) ^ 2 := by
    have hle : ‖vn z + ψ z‖ ^ 2 ≤ 4 * G ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hv_G 2; linarith
    have h1 : |1 - ‖vn z + ψ z‖ ^ 2| ≤ 1 + 4 * G ^ 2 :=
      abs_le.mpr ⟨by linarith [sq_nonneg G], by linarith [sq_nonneg ‖vn z + ψ z‖, sq_nonneg G]⟩
    simpa [sq, sq_abs] using mul_self_le_mul_self (abs_nonneg _) h1
  have hcx_sq := pow_le_pow_left₀ (norm_nonneg _) hcx_le 2
  have hcy_sq := pow_le_pow_left₀ (norm_nonneg _) hcy_le 2
  unfold planarDens
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hcx_sq hcy_sq) hb_pos.le
  linarith

open scoped Classical in
private lemma mv1_noarc_conv_dens {b : ℝ} (hb_pos : 0 < b)
    {u : ℂ → ℂ} (hbd : ∀ z : ℂ, ‖u z‖ ≤ 1) (hu_cd : ContDiff ℝ sm u)
    {U₀ : Set ℂ} {C_st : ℝ} (hCst1 : 1 ≤ C_st)
    {R₀ R : ℝ} (hR₀ : 0 < R₀) (hRR0 : R₀ ≤ R)
    {η : ℂ → ℝ} (hη_one : ∀ z : ℂ, ‖z‖ ≤ R → η z = 1)
    {χ : ℝ → ℂ → ℝ} (hχ_cd : ∀ ε : ℝ, 0 < ε → ContDiff ℝ sm (χ ε))
    (hχ_grad_bd : ∀ (ε : ℝ) (hε : 0 < ε) (z : ℂ),
      (‖u z‖ < ε ∨ 2 * ε < ‖u z‖ ∨ z ∉ U₀ → dx (χ ε) z = 0 ∧ dy (χ ε) z = 0) ∧
      (dx (χ ε) z ^ 2 + dy (χ ε) z ^ 2) * ‖u z‖ ^ 2 ≤
        4 * C_st ^ 2 * (‖dxc u z‖ ^ 2 + ‖dyc u z‖ ^ 2))
    {uT uTx uTy : ℂ → ℂ}
    (huT_def : uT = fun z => if z ∈ U₀ then -u z else u z)
    (huTx_def : uTx = fun z => if z ∈ U₀ then -dxc u z else dxc u z)
    (huTy_def : uTy = fun z => if z ∈ U₀ then -dyc u z else dyc u z)
    (hχ_def : χ = fun ε z => if z ∈ U₀ then Real.smoothTransition (‖u z‖ / ε - 1) else 0)
    (hnull_u0 : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) R₀), u z ≠ 0)
    {εn : ℕ → ℝ} (hεn_def : εn = fun n : ℕ => 1 / ((n : ℝ) + 1)) (hεn_pos : ∀ n, 0 < εn n)
    {α : ℕ → ℂ → ℝ} (hα_def : α = fun n z => Real.pi * χ (εn n) z * η z)
    (hα_cd : ∀ n, ContDiff ℝ sm (α n))
    {v : ℕ → ℂ → ℂ} (hv_def : v = fun n z => Complex.exp (Complex.I * (α n z : ℂ)) * u z)
    (hv_cd : ∀ n, ContDiff ℝ sm (v n))
    (hcov_rot : ∀ (α' : ℂ → ℝ) (hα' : ContDiff ℝ sm α') (t : ℝ) (z : ℂ),
      let vt := fun w => Complex.exp (Complex.I * ((t * α' w : ℝ) : ℂ)) * u w
      covX0 vt z = Complex.exp (Complex.I * ((t * α' z : ℝ) : ℂ)) *
        (covX0 u z + Complex.I * ((t * dx α' z : ℝ) : ℂ) * u z) ∧
      covY0 vt z = Complex.exp (Complex.I * ((t * α' z : ℝ) : ℂ)) *
        (covY0 u z + Complex.I * ((t * dy α' z : ℝ) : ℂ) * u z))
    (ψ : ℂ → ℂ) (hψ : ContDiff ℝ sm ψ) :
    Tendsto (fun n : ℕ => ∫ z in Metric.ball (0 : ℂ) R₀, planarDens b (fun w => v n w + ψ w) z)
      atTop (𝓝 (∫ z in Metric.ball (0 : ℂ) R₀,
        (b * (‖uTx z + dxc ψ z - Complex.I * (A0x z : ℂ) * (uT z + ψ z)‖ ^ 2 +
              ‖uTy z + dyc ψ z - Complex.I * (A0y z : ℂ) * (uT z + ψ z)‖ ^ 2) +
          (1 - ‖uT z + ψ z‖ ^ 2) ^ 2 / 2))) := by
  let _ := hR₀
  have hvn_d : ∀ n z, z ∈ Metric.ball (0 : ℂ) R₀ →
      dxc (v n) z = Complex.exp (Complex.I * (α n z : ℂ)) *
        (dxc u z + Complex.I * ((Real.pi * dx (χ (εn n)) z : ℝ) : ℂ) * u z) ∧
      dyc (v n) z = Complex.exp (Complex.I * (α n z : ℂ)) *
        (dyc u z + Complex.I * ((Real.pi * dy (χ (εn n)) z : ℝ) : ℂ) * u z) := by
    intro n z hz
    have hη1_ev : η =ᶠ[𝓝 z] fun _ => 1 :=
      Filter.eventually_of_mem ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := R)).mem_nhds
        (Metric.ball_subset_ball hRR0 hz))
        fun w hw => hη_one w (by simpa [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < R).le
    have hα_ev : α n =ᶠ[𝓝 z] fun w => Real.pi * χ (εn n) w :=
      hη1_ev.mono fun w hw => by rw [hα_def]; simp [hw]
    have hdx_α : dx (α n) z = Real.pi * dx (χ (εn n)) z := by
      have hx_ev : (fun t : ℝ => α n (z + (t : ℂ))) =ᶠ[𝓝 0] fun t => Real.pi * χ (εn n) (z + (t : ℂ)) := by
        have hcont : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 :=
          continuousAt_const.add Complex.continuous_ofReal.continuousAt
        exact hcont.tendsto.eventually (by rw [Complex.ofReal_zero, add_zero]; exact hα_ev)
      unfold dx; rw [hx_ev.deriv_eq]
      have hd := ((hasDerivAt_x (hχ_cd (εn n) (hεn_pos n)) z 0).const_mul Real.pi).deriv
      simp at hd ⊢
    have hdy_α : dy (α n) z = Real.pi * dy (χ (εn n)) z := by
      have hy_ev : (fun t : ℝ => α n (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0]
          fun t => Real.pi * χ (εn n) (z + Complex.I * (t : ℂ)) := by
        have hcont : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
          continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
        exact hcont.tendsto.eventually (by rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hα_ev)
      unfold dy; rw [hy_ev.deriv_eq]
      have hd := ((hasDerivAt_y (hχ_cd (εn n) (hεn_pos n)) z 0).const_mul Real.pi).deriv
      simp at hd ⊢
    obtain ⟨hx, hy⟩ := hcov_rot (α n) (hα_cd n) 1 z
    have hvt_eq : (fun w => Complex.exp (Complex.I * (((1 * α n w : ℝ) : ℂ))) * u w) = v n :=
      funext fun w => by rw [hv_def]; simp
    rw [hvt_eq] at hx hy
    unfold covX0 at hx; unfold covY0 at hy
    have hvn_eq : v n z = Complex.exp (Complex.I * (α n z : ℂ)) * u z := by rw [hv_def]
    constructor
    · rw [hvn_eq, hdx_α] at hx; simp only [one_mul] at hx; linear_combination hx
    · rw [hvn_eq, hdy_α] at hy; simp only [one_mul] at hy; linear_combination hy
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
    (cont_of_sm ((((Complex.reCLM.contDiff.comp (contDiff_dxc hu_cd)).pow 2).add
      ((Complex.imCLM.contDiff.comp (contDiff_dxc hu_cd)).pow 2)).add
      (((Complex.reCLM.contDiff.comp (contDiff_dyc hu_cd)).pow 2).add
       ((Complex.imCLM.contDiff.comp (contDiff_dyc hu_cd)).pow 2)))).continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  obtain ⟨M3, hM3⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
    (cont_of_sm (contDiff_dxc hψ)).continuousOn
  obtain ⟨M4, hM4⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
    (cont_of_sm (contDiff_dyc hψ)).continuousOn
  set G := max M1 0 + max M2 0 + max M3 0 + max M4 0 + R₀ + 1
  set B_dom := b * (2 * (2 * G + 2 * Real.pi * C_st * G + G * G) ^ 2) + (1 + 4 * G ^ 2) ^ 2 / 2
  refine tendsto_integral_of_dominated_convergence
    (F := fun n z => planarDens b (fun w => v n w + ψ w) z)
    (fun _ => B_dom)
    (fun n => (mv1_cont_planar b ((hv_cd n).add hψ)).aestronglyMeasurable)
    (integrableOn_const (by
      rw [Complex.volume_ball]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top))
    (fun n => (ae_restrict_mem measurableSet_ball).mono fun z hz => by
      have hzc := Metric.ball_subset_closedBall hz
      have hzn : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hzc
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold planarDens; positivity)]
      obtain ⟨hx, hy⟩ := hvn_d n z hz
      have hdu_le : ‖dxc u z‖ ^ 2 + ‖dyc u z‖ ^ 2 ≤ max M1 0 := by
        have h := hM1 z hzc; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
        simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at h
        have heq : ‖dxc u z‖ ^ 2 + ‖dyc u z‖ ^ 2 =
            ((dxc u z).re ^ 2 + (dxc u z).im ^ 2) + ((dyc u z).re ^ 2 + (dyc u z).im ^ 2) := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
              Complex.normSq_apply, Complex.normSq_apply]; ring
        rw [heq]; exact h.trans (le_max_left _ _)
      have hG_ge1 : 1 ≤ G := by dsimp [G]; linarith [le_max_right M1 0, le_max_right M2 0, le_max_right M3 0, le_max_right M4 0]
      have hM1_G : max M1 0 ≤ G := by dsimp [G]; linarith [le_max_right M2 0, le_max_right M3 0, le_max_right M4 0]
      have hdxu_G : ‖dxc u z‖ ≤ G := by
        have : ‖dxc u z‖ ^ 2 ≤ G ^ 2 := by nlinarith [sq_nonneg ‖dyc u z‖]
        nlinarith [norm_nonneg (dxc u z)]
      have hdyu_G : ‖dyc u z‖ ≤ G := by
        have : ‖dyc u z‖ ^ 2 ≤ G ^ 2 := by nlinarith [sq_nonneg ‖dxc u z‖]
        nlinarith [norm_nonneg (dyc u z)]
      have hχ_bd := (hχ_grad_bd (εn n) (hεn_pos n) z).2
      have hdu_G2 : ‖dxc u z‖ ^ 2 + ‖dyc u z‖ ^ 2 ≤ G ^ 2 := by nlinarith
      have hχx_le : |dx (χ (εn n)) z| * ‖u z‖ ≤ 2 * C_st * G := by
        have hsq : (|dx (χ (εn n)) z| * ‖u z‖) ^ 2 ≤ (2 * C_st * G) ^ 2 := by
          rw [mul_pow, sq_abs]
          have hsub : dx (χ (εn n)) z ^ 2 * ‖u z‖ ^ 2 ≤ (dx (χ (εn n)) z ^ 2 + dy (χ (εn n)) z ^ 2) * ‖u z‖ ^ 2 := by
            nlinarith [sq_nonneg (dy (χ (εn n)) z), sq_nonneg ‖u z‖]
          calc _ ≤ 4 * C_st ^ 2 * (‖dxc u z‖ ^ 2 + ‖dyc u z‖ ^ 2) := hsub.trans hχ_bd
            _ ≤ 4 * C_st ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_left hdu_G2 (by positivity)
            _ = (2 * C_st * G) ^ 2 := by ring
        exact le_of_sq_le_sq hsq (by positivity)
      have hχy_le : |dy (χ (εn n)) z| * ‖u z‖ ≤ 2 * C_st * G := by
        have hsq : (|dy (χ (εn n)) z| * ‖u z‖) ^ 2 ≤ (2 * C_st * G) ^ 2 := by
          rw [mul_pow, sq_abs]
          have hsub : dy (χ (εn n)) z ^ 2 * ‖u z‖ ^ 2 ≤ (dx (χ (εn n)) z ^ 2 + dy (χ (εn n)) z ^ 2) * ‖u z‖ ^ 2 := by
            nlinarith [sq_nonneg (dx (χ (εn n)) z), sq_nonneg ‖u z‖]
          calc _ ≤ 4 * C_st ^ 2 * (‖dxc u z‖ ^ 2 + ‖dyc u z‖ ^ 2) := hsub.trans hχ_bd
            _ ≤ 4 * C_st ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_left hdu_G2 (by positivity)
            _ = (2 * C_st * G) ^ 2 := by ring
        exact le_of_sq_le_sq hsq (by positivity)
      have hψ_G : ‖ψ z‖ ≤ G := (hM2 z hzc).trans (by dsimp [G]; linarith [le_max_left M2 0, le_max_right M1 0, le_max_right M3 0, le_max_right M4 0])
      have hdxψ_G : ‖dxc ψ z‖ ≤ G := (hM3 z hzc).trans (by dsimp [G]; linarith [le_max_left M3 0, le_max_right M1 0, le_max_right M2 0, le_max_right M4 0])
      have hdyψ_G : ‖dyc ψ z‖ ≤ G := (hM4 z hzc).trans (by dsimp [G]; linarith [le_max_left M4 0, le_max_right M1 0, le_max_right M2 0, le_max_right M3 0])
      have hzn_G : ‖z‖ ≤ G := hzn.trans (by dsimp [G]; linarith [le_max_right M1 0, le_max_right M2 0, le_max_right M3 0, le_max_right M4 0])
      exact mv1_noarc_conv_bound hb_pos hG_ge1 hCst1 hdxu_G hdyu_G hχx_le hχy_le (hbd z)
        hψ_G hdxψ_G hdyψ_G hzn_G (by rw [hv_def]) hx hy (mv1_dxc_add (hv_cd n) hψ z) (mv1_dyc_add (hv_cd n) hψ z))
    ((hnull_u0.and (ae_restrict_mem measurableSet_ball)) |>.mono fun z ⟨hzu, hz⟩ => by
      have hpos : 0 < ‖u z‖ := norm_pos_iff.mpr hzu
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ‖u z‖)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hgt : 2 * εn n < ‖u z‖ := by
        rw [hεn_def]; dsimp only; rw [mul_one_div, div_lt_iff₀ (by positivity)]
        have h1 : 2 / ‖u z‖ < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 1))
        linarith [(div_lt_iff₀ hpos).mp h1]
      have hη1 : η z = 1 := hη_one z (by
        have : ‖z‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
        linarith)
      have hχ_val : χ (εn n) z = if z ∈ U₀ then 1 else 0 := by
        rw [hχ_def]; dsimp only
        by_cases hU : z ∈ U₀
        · rw [ite_eq_left hU, ite_eq_left hU]
          exact Real.smoothTransition.one_of_one_le (by
            have : 2 ≤ ‖u z‖ / εn n := by rw [le_div_iff₀ (hεn_pos n)]; linarith
            linarith)
        · rw [ite_eq_right hU, ite_eq_right hU]
      have hexp_val : Complex.exp (Complex.I * (α n z : ℂ)) = if z ∈ U₀ then -1 else 1 := by
        rw [hα_def]; dsimp only; rw [hχ_val, hη1]
        by_cases hU : z ∈ U₀
        · rw [ite_eq_left hU, ite_eq_left hU]; simp [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
        · rw [ite_eq_right hU, ite_eq_right hU]; simp
      have hvn_val : v n z = uT z := by
        rw [hv_def, huT_def]; dsimp only; rw [hexp_val]
        by_cases hU : z ∈ U₀ <;> simp [hU]
      obtain ⟨hχx0, hχy0⟩ := (hχ_grad_bd (εn n) (hεn_pos n) z).1 (Or.inr (Or.inl hgt))
      obtain ⟨hx, hy⟩ := hvn_d n z hz
      rw [hχx0] at hx; rw [hχy0] at hy; simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at hx hy
      rw [hexp_val] at hx hy
      have hdvnx : dxc (v n) z = uTx z := by
        rw [hx, huTx_def]; dsimp only; by_cases hU : z ∈ U₀ <;> simp [hU]
      have hdvny : dyc (v n) z = uTy z := by
        rw [hy, huTy_def]; dsimp only; by_cases hU : z ∈ U₀ <;> simp [hU]
      have hdx_add : dxc (fun w => v n w + ψ w) z = uTx z + dxc ψ z := by
        rw [mv1_dxc_add (hv_cd n) hψ z, hdvnx]
      have hdy_add : dyc (fun w => v n w + ψ w) z = uTy z + dyc ψ z := by
        rw [mv1_dyc_add (hv_cd n) hψ z, hdvny]
      unfold planarDens covX0 covY0; rw [hdx_add, hdy_add]; dsimp only; rw [hvn_val])

open scoped Classical in
/-- Discreteness of the zero set of any bounded planar GL local minimizer for `b ∈ (0, 1)`. -/
lemma mv1_noarc_phase_lim {b : ℝ} (hb_pos : 0 < b) (hb_lt : b < 1)
    {u : ℂ → ℂ} (hmin : IsPlanarLocalMin b u) (hbd : ∀ z : ℂ, ‖u z‖ ≤ 1)
    (hgl : SatisfiesEntireGL (1 / b) u)
    {U₀ : Set ℂ} (hU₀_open : IsOpen U₀)
    {C_st : ℝ} (hCst1 : 1 ≤ C_st)
    {C_log : ℝ} (hlog_cut : ∀ R : ℝ, 2 ≤ R →
      ∃ η : ℂ → ℝ, ContDiff ℝ sm η ∧
        (∀ z : ℂ, ‖z‖ ≤ R → η z = 1) ∧
        (∀ z : ℂ, R ^ 2 ≤ ‖z‖ → η z = 0) ∧
        (∀ z : ℂ, 0 ≤ η z ∧ η z ≤ 1) ∧
        (∀ z : ℂ, η z ≠ 0 → ‖z‖ ≤ R ^ 2) ∧
        (∫ z : ℂ, (dx η z ^ 2 + dy η z ^ 2)) ≤ C_log / Real.log R)
    {χ : ℝ → ℂ → ℝ} (hχ_cd : ∀ ε : ℝ, 0 < ε → ContDiff ℝ sm (χ ε))
    (hχ_grad_bd : ∀ (ε : ℝ) (hε : 0 < ε) (z : ℂ),
      (‖u z‖ < ε ∨ 2 * ε < ‖u z‖ ∨ z ∉ U₀ → dx (χ ε) z = 0 ∧ dy (χ ε) z = 0) ∧
      (dx (χ ε) z ^ 2 + dy (χ ε) z ^ 2) * ‖u z‖ ^ 2 ≤
        4 * C_st ^ 2 * (‖dxc u z‖ ^ 2 + ‖dyc u z‖ ^ 2))
    {uT uTx uTy : ℂ → ℂ}
    (huT_def : uT = fun z => if z ∈ U₀ then -u z else u z)
    (huTx_def : uTx = fun z => if z ∈ U₀ then -dxc u z else dxc u z)
    (huTy_def : uTy = fun z => if z ∈ U₀ then -dyc u z else dyc u z)
    (hχ_def : χ = fun ε z => if z ∈ U₀ then Real.smoothTransition (‖u z‖ / ε - 1) else 0)
    (hnull_u0 : ∀ R₀ : ℝ, ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) R₀), u z ≠ 0) :
    ∀ (R₀ : ℝ) (hR₀ : 0 < R₀),
      ∀ (φ : ℂ → ℂ), ContDiff ℝ sm φ → (∀ z, z ∉ Metric.ball (0 : ℂ) R₀ → φ z = 0) →
      (∫ z in Metric.ball (0 : ℂ) R₀,
        (b * (‖uTx z - Complex.I * (A0x z : ℂ) * uT z‖ ^ 2 + ‖uTy z - Complex.I * (A0y z : ℂ) * uT z‖ ^ 2) +
          (1 - ‖uT z‖ ^ 2) ^ 2 / 2)) ≤
      (∫ z in Metric.ball (0 : ℂ) R₀,
        (b * (‖uTx z + dxc φ z - Complex.I * (A0x z : ℂ) * (uT z + φ z)‖ ^ 2 +
              ‖uTy z + dyc φ z - Complex.I * (A0y z : ℂ) * (uT z + φ z)‖ ^ 2) +
          (1 - ‖uT z + φ z‖ ^ 2) ^ 2 / 2)) := by
  let _ := hb_pos; let _ := hb_lt; let _ := hbd; let _ := hU₀_open; let _ := hCst1
  intro R₀ hR₀ φ hφ_cd hφ_out
  have hR_ineq : ∀ R : ℝ, max R₀ 2 ≤ R →
      (∫ z in Metric.ball (0 : ℂ) R₀,
        (b * (‖uTx z - Complex.I * (A0x z : ℂ) * uT z‖ ^ 2 + ‖uTy z - Complex.I * (A0y z : ℂ) * uT z‖ ^ 2) +
          (1 - ‖uT z‖ ^ 2) ^ 2 / 2)) ≤
      (∫ z in Metric.ball (0 : ℂ) R₀,
        (b * (‖uTx z + dxc φ z - Complex.I * (A0x z : ℂ) * (uT z + φ z)‖ ^ 2 +
              ‖uTy z + dyc φ z - Complex.I * (A0y z : ℂ) * (uT z + φ z)‖ ^ 2) +
          (1 - ‖uT z + φ z‖ ^ 2) ^ 2 / 2)) + 2 * b * Real.pi ^ 2 * (C_log / Real.log R) := by
    intro R hR
    have hR2 : 2 ≤ R := le_trans (le_max_right _ _) hR
    have hRR0 : R₀ ≤ R := le_trans (le_max_left _ _) hR
    have hR_pos : 0 < R := by linarith
    have hR0_sub : Metric.ball (0 : ℂ) R₀ ⊆ Metric.ball (0 : ℂ) (R ^ 2) :=
      Metric.ball_subset_ball (by nlinarith)
    obtain ⟨η, hη_cd, hη_one, hη_zero, hη_01, hη_sup, hη_en⟩ := hlog_cut R hR2
    let εn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hεn_pos : ∀ n, 0 < εn n := fun n => by dsimp [εn]; positivity
    let α : ℕ → ℂ → ℝ := fun n z => Real.pi * χ (εn n) z * η z
    let v : ℕ → ℂ → ℂ := fun n z => Complex.exp (Complex.I * (α n z : ℂ)) * u z
    have hα_cd : ∀ n, ContDiff ℝ sm (α n) := fun n =>
      (contDiff_const.mul (hχ_cd (εn n) (hεn_pos n))).mul hη_cd
    have hα_out : ∀ n z, z ∉ Metric.ball (0 : ℂ) (R ^ 2) → α n z = 0 := fun n z hz => by
      have : R ^ 2 ≤ ‖z‖ := not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hz)
      simp [α, hη_zero z this]
    have hv_cd : ∀ n, ContDiff ℝ sm (v n) := fun n =>
      (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hα_cd n)))).mul hgl.1
    -- Step A: Energy cost of pure gauge rotation `v n` is `b * ∫ |∇(α n)|² ‖u‖²`!
    have hcov_rot : ∀ (α' : ℂ → ℝ) (hα' : ContDiff ℝ sm α') (t : ℝ) (z : ℂ),
        let vt := fun w => Complex.exp (Complex.I * ((t * α' w : ℝ) : ℂ)) * u w
        covX0 vt z = Complex.exp (Complex.I * ((t * α' z : ℝ) : ℂ)) *
          (covX0 u z + Complex.I * ((t * dx α' z : ℝ) : ℂ) * u z) ∧
        covY0 vt z = Complex.exp (Complex.I * ((t * α' z : ℝ) : ℂ)) *
          (covY0 u z + Complex.I * ((t * dy α' z : ℝ) : ℂ) * u z) := by
      intro α' hα' t z vt
      have he_x : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((t * α' (z + (s : ℂ)) : ℝ) : ℂ)))
          (Complex.exp (Complex.I * ((t * α' z : ℝ) : ℂ)) * (Complex.I * ((t * dx α' z : ℝ) : ℂ))) 0 := by
        have hr : HasDerivAt (fun s : ℝ => t * α' (z + (s : ℂ))) (t * dx α' z) 0 := by
          have := (hasDerivAt_x hα' z 0).const_mul t; simpa using this
        have he := (hr.ofReal_comp.const_mul Complex.I).cexp
        simpa using he
      have he_y : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((t * α' (z + Complex.I * (s : ℂ)) : ℝ) : ℂ)))
          (Complex.exp (Complex.I * ((t * α' z : ℝ) : ℂ)) * (Complex.I * ((t * dy α' z : ℝ) : ℂ))) 0 := by
        have hr : HasDerivAt (fun s : ℝ => t * α' (z + Complex.I * (s : ℂ))) (t * dy α' z) 0 := by
          have := (hasDerivAt_y hα' z 0).const_mul t; simpa using this
        have he := (hr.ofReal_comp.const_mul Complex.I).cexp
        simpa using he
      have hu_x : HasDerivAt (fun s : ℝ => u (z + (s : ℂ))) (dxc u z) 0 := by
        have hline : HasDerivAt (fun s : ℝ => z + (s : ℂ)) 1 0 :=
          (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z
        have hd := (diff_of_sm hgl.1 (z + ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
        rw [Complex.ofReal_zero, add_zero, ← deriv_x_eq_fderiv (diff_of_sm hgl.1 z)] at hd
        exact hd
      have hu_y : HasDerivAt (fun s : ℝ => u (z + Complex.I * (s : ℂ))) (dyc u z) 0 := by
        have hline : HasDerivAt (fun s : ℝ => z + Complex.I * (s : ℂ)) Complex.I 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add z
          simpa using this
        have hd := (diff_of_sm hgl.1 (z + Complex.I * ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
        rw [Complex.ofReal_zero, mul_zero, add_zero, ← deriv_y_eq_fderiv (diff_of_sm hgl.1 z)] at hd
        exact hd
      constructor
      · have hd := (he_x.mul hu_x).deriv
        simp only [Complex.ofReal_zero, add_zero] at hd
        have hd' : deriv (fun s : ℝ => Complex.exp (Complex.I * ↑(t * α' (z + ↑s))) * u (z + ↑s)) 0 =
            Complex.exp (Complex.I * ↑(t * α' z)) * (Complex.I * ↑(t * dx α' z)) * u z +
            Complex.exp (Complex.I * ↑(t * α' z)) * dxc u z := hd
        change deriv (fun s : ℝ => Complex.exp (Complex.I * ↑(t * α' (z + ↑s))) * u (z + ↑s)) 0 -
          Complex.I * ↑(A0x z) * (Complex.exp (Complex.I * ↑(t * α' z)) * u z) = _
        rw [hd']; unfold covX0; ring
      · have hd := (he_y.mul hu_y).deriv
        simp only [Complex.ofReal_zero, mul_zero, add_zero] at hd
        have hd' : deriv (fun s : ℝ => Complex.exp (Complex.I * ↑(t * α' (z + Complex.I * ↑s))) * u (z + Complex.I * ↑s)) 0 =
            Complex.exp (Complex.I * ↑(t * α' z)) * (Complex.I * ↑(t * dy α' z)) * u z +
            Complex.exp (Complex.I * ↑(t * α' z)) * dyc u z := hd
        change deriv (fun s : ℝ => Complex.exp (Complex.I * ↑(t * α' (z + Complex.I * ↑s))) * u (z + Complex.I * ↑s)) 0 -
          Complex.I * ↑(A0y z) * (Complex.exp (Complex.I * ↑(t * α' z)) * u z) = _
        rw [hd']; unfold covY0; ring
    have hv_cost : ∀ n : ℕ,
        (∫ z in Metric.ball (0 : ℂ) (R ^ 2), planarDens b (v n) z) -
        (∫ z in Metric.ball (0 : ℂ) (R ^ 2), planarDens b u z) =
        b * ∫ z in Metric.ball (0 : ℂ) (R ^ 2), (dx (α n) z ^ 2 + dy (α n) z ^ 2) * ‖u z‖ ^ 2 := by
      intro n
      have hlin0 : ∫ z in Metric.ball (0 : ℂ) (R ^ 2),
          (dx (α n) z * (covX0 u z * starRingEnd ℂ (Complex.I * u z)).re +
           dy (α n) z * (covY0 u z * starRingEnd ℂ (Complex.I * u z)).re) = 0 := by
        let L_val := ∫ z in Metric.ball (0 : ℂ) (R ^ 2),
          (dx (α n) z * (covX0 u z * starRingEnd ℂ (Complex.I * u z)).re +
           dy (α n) z * (covY0 u z * starRingEnd ℂ (Complex.I * u z)).re)
        let Q_val := ∫ z in Metric.ball (0 : ℂ) (R ^ 2),
          (dx (α n) z ^ 2 + dy (α n) z ^ 2) * ‖u z‖ ^ 2
        have hE_t : ∀ t : ℝ,
            0 ≤ 2 * b * t * L_val + b * t ^ 2 * Q_val := fun t => by
          let vt : ℂ → ℂ := fun w => Complex.exp (Complex.I * ((t * α n w : ℝ) : ℂ)) * u w
          have hvt_cd : ContDiff ℝ sm vt :=
            ((Complex.contDiff_exp.of_le smTop_le_top).comp (contDiff_const.mul
              (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hα_cd n))))).mul hgl.1
          have hmin_t := hmin.2 (R ^ 2) (by positivity) vt hvt_cd fun z hz => by
            simp [vt, hα_out n z hz]
          have hpt : ∀ z : ℂ, planarDens b vt z - planarDens b u z =
              2 * b * t * (dx (α n) z * (covX0 u z * starRingEnd ℂ (Complex.I * u z)).re +
                dy (α n) z * (covY0 u z * starRingEnd ℂ (Complex.I * u z)).re) +
              b * t ^ 2 * ((dx (α n) z ^ 2 + dy (α n) z ^ 2) * ‖u z‖ ^ 2) := fun z => by
            obtain ⟨hx, hy⟩ := hcov_rot (α n) (hα_cd n) t z
            have hnv : ‖vt z‖ = ‖u z‖ := by
              dsimp [vt]; rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
            have hnx : ‖covX0 vt z‖ ^ 2 = ‖covX0 u z‖ ^ 2 +
                2 * t * dx (α n) z * (covX0 u z * starRingEnd ℂ (Complex.I * u z)).re +
                t ^ 2 * dx (α n) z ^ 2 * ‖u z‖ ^ 2 := by
              rw [hx, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
                  ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
              simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
                Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
                Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
              ring
            have hny : ‖covY0 vt z‖ ^ 2 = ‖covY0 u z‖ ^ 2 +
                2 * t * dy (α n) z * (covY0 u z * starRingEnd ℂ (Complex.I * u z)).re +
                t ^ 2 * dy (α n) z ^ 2 * ‖u z‖ ^ 2 := by
              rw [hy, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
                  ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
              simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
                Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
                Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
              ring
            unfold planarDens; rw [hnx, hny, hnv]; ring
          have hi_vt : IntegrableOn (planarDens b vt) (Metric.ball (0 : ℂ) (R ^ 2)) :=
            mv1_int_planar b (R ^ 2) hvt_cd
          have hi_u : IntegrableOn (planarDens b u) (Metric.ball (0 : ℂ) (R ^ 2)) :=
            mv1_int_planar b (R ^ 2) hgl.1
          have hQ_int : IntegrableOn (fun z => (dx (α n) z ^ 2 + dy (α n) z ^ 2) * ‖u z‖ ^ 2)
              (Metric.ball (0 : ℂ) (R ^ 2)) := mv1_int_Q hgl.1 (hα_cd n) (R ^ 2)
          have hL_int : IntegrableOn (fun z =>
              dx (α n) z * (covX0 u z * starRingEnd ℂ (Complex.I * u z)).re +
              dy (α n) z * (covY0 u z * starRingEnd ℂ (Complex.I * u z)).re)
              (Metric.ball (0 : ℂ) (R ^ 2)) := mv1_int_L hgl.1 (hα_cd n) (R ^ 2)
          have hsub := integral_sub hi_vt hi_u
          have hsub_nn : 0 ≤ (∫ z in Metric.ball (0 : ℂ) (R ^ 2), planarDens b vt z) -
              (∫ z in Metric.ball (0 : ℂ) (R ^ 2), planarDens b u z) := sub_nonneg.mpr hmin_t
          rw [← hsub, show (fun z => planarDens b vt z - planarDens b u z) = _ from funext hpt,
              integral_add (hL_int.const_mul (2 * b * t)) (hQ_int.const_mul (b * t ^ 2)),
              integral_const_mul, integral_const_mul] at hsub_nn
          exact hsub_nn
        -- If `L_val ≠ 0`, pick small `t` of opposite sign to make `2 b t L + b t^2 Q < 0`!
        by_contra hLne
        have hQnn : 0 ≤ Q_val := setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
        set t := -L_val / (Q_val + 1)
        have h1 := hE_t t
        have hlt : 2 * b * t * L_val + b * t ^ 2 * Q_val < 0 := by
          have heq : 2 * b * t * L_val + b * t ^ 2 * Q_val =
              -(b * L_val ^ 2 * (Q_val + 2)) / (Q_val + 1) ^ 2 := by
            dsimp [t]; field_simp [(by linarith : Q_val + 1 ≠ 0)]; ring
          rw [heq]; exact div_neg_of_neg_of_pos
            (neg_lt_zero.mpr (mul_pos (mul_pos hb_pos (sq_pos_of_ne_zero hLne)) (by linarith)))
            (by positivity)
        linarith
      -- Now evaluate at `t = 1`!
      have hpt1 : ∀ z : ℂ, planarDens b (v n) z - planarDens b u z =
          2 * b * (dx (α n) z * (covX0 u z * starRingEnd ℂ (Complex.I * u z)).re +
            dy (α n) z * (covY0 u z * starRingEnd ℂ (Complex.I * u z)).re) +
          b * ((dx (α n) z ^ 2 + dy (α n) z ^ 2) * ‖u z‖ ^ 2) := fun z => by
        obtain ⟨hx, hy⟩ := hcov_rot (α n) (hα_cd n) 1 z
        have hnv : ‖v n z‖ = ‖u z‖ := by
          dsimp [v]; rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
        have hnx : ‖covX0 (v n) z‖ ^ 2 = ‖covX0 u z‖ ^ 2 +
            2 * dx (α n) z * (covX0 u z * starRingEnd ℂ (Complex.I * u z)).re +
            dx (α n) z ^ 2 * ‖u z‖ ^ 2 := by
          have hvt_eq : (fun w => Complex.exp (Complex.I * (((1 * α n w : ℝ) : ℂ))) * u w) = v n :=
            funext fun w => by simp [v]
          rw [hvt_eq] at hx
          rw [hx, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
              ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          simp only [one_mul, Complex.normSq_apply, Complex.add_re, Complex.add_im,
            Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
          ring
        have hny : ‖covY0 (v n) z‖ ^ 2 = ‖covY0 u z‖ ^ 2 +
            2 * dy (α n) z * (covY0 u z * starRingEnd ℂ (Complex.I * u z)).re +
            dy (α n) z ^ 2 * ‖u z‖ ^ 2 := by
          have hvt_eq : (fun w => Complex.exp (Complex.I * (((1 * α n w : ℝ) : ℂ))) * u w) = v n :=
            funext fun w => by simp [v]
          rw [hvt_eq] at hy
          rw [hy, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
              ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          simp only [one_mul, Complex.normSq_apply, Complex.add_re, Complex.add_im,
            Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
          ring
        unfold planarDens; rw [hnx, hny, hnv]; ring
      have hQ_int : IntegrableOn (fun z => (dx (α n) z ^ 2 + dy (α n) z ^ 2) * ‖u z‖ ^ 2)
          (Metric.ball (0 : ℂ) (R ^ 2)) := mv1_int_Q hgl.1 (hα_cd n) (R ^ 2)
      have hL_int : IntegrableOn (fun z =>
          dx (α n) z * (covX0 u z * starRingEnd ℂ (Complex.I * u z)).re +
          dy (α n) z * (covY0 u z * starRingEnd ℂ (Complex.I * u z)).re)
          (Metric.ball (0 : ℂ) (R ^ 2)) := mv1_int_L hgl.1 (hα_cd n) (R ^ 2)
      have hi_vn : IntegrableOn (planarDens b (v n)) (Metric.ball (0 : ℂ) (R ^ 2)) :=
        mv1_int_planar b (R ^ 2) (hv_cd n)
      have hi_u : IntegrableOn (planarDens b u) (Metric.ball (0 : ℂ) (R ^ 2)) :=
        mv1_int_planar b (R ^ 2) hgl.1
      rw [← integral_sub hi_vn hi_u, funext hpt1,
          integral_add (hL_int.const_mul (2 * b)) (hQ_int.const_mul b),
          integral_const_mul, integral_const_mul, hlin0, mul_zero, zero_add]
    -- Direct limsup bound using `dominated convergence` on `χ` gradient:
    have hchi_lim : Tendsto (fun n : ℕ => ∫ z in Metric.ball (0 : ℂ) (R ^ 2),
        (dx (χ (εn n)) z ^ 2 + dy (χ (εn n)) z ^ 2) * ‖u z‖ ^ 2) atTop (𝓝 0) := by
      obtain ⟨M_du, hMdu⟩ := (isCompact_closedBall (0 : ℂ) (R ^ 2)).exists_bound_of_continuousOn
        (cont_of_sm (((Complex.reCLM.contDiff.comp (contDiff_dxc hgl.1)).pow 2).add
          ((Complex.imCLM.contDiff.comp (contDiff_dxc hgl.1)).pow 2) |>.add
          (((Complex.reCLM.contDiff.comp (contDiff_dyc hgl.1)).pow 2).add
           ((Complex.imCLM.contDiff.comp (contDiff_dyc hgl.1)).pow 2)))).continuousOn
      set B_du : ℝ := max M_du 0
      have hlim_zero : (∫ _ in Metric.ball (0 : ℂ) (R ^ 2), (0 : ℝ)) = 0 := by simp
      rw [← hlim_zero]
      refine tendsto_integral_of_dominated_convergence
        (F := fun n z => (dx (χ (εn n)) z ^ 2 + dy (χ (εn n)) z ^ 2) * ‖u z‖ ^ 2)
        (f := fun _ => (0 : ℝ))
        (fun _ => 4 * C_st ^ 2 * B_du)
        (fun n => (cont_of_sm ((((contDiff_dx (hχ_cd (εn n) (hεn_pos n))).pow 2).add
          ((contDiff_dy (hχ_cd (εn n) (hεn_pos n))).pow 2)).mul
          (((Complex.reCLM.contDiff.comp hgl.1).pow 2).add
           ((Complex.imCLM.contDiff.comp hgl.1).pow 2)))).aestronglyMeasurable.congr
          (Eventually.of_forall fun z => by
            dsimp only
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]; ring))
        (integrableOn_const (by
          rw [Complex.volume_ball]
          exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top))
        (fun n => (ae_restrict_mem measurableSet_ball).mono fun z hz => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h1 := (hχ_grad_bd (εn n) (hεn_pos n) z).2
          have h2 := hMdu z (Metric.ball_subset_closedBall hz)
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h2
          simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at h2
          have heq : ‖dxc u z‖ ^ 2 + ‖dyc u z‖ ^ 2 =
              ((dxc u z).re ^ 2 + (dxc u z).im ^ 2) + ((dyc u z).re ^ 2 + (dyc u z).im ^ 2) := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
                Complex.normSq_apply, Complex.normSq_apply]; ring
          exact h1.trans (mul_le_mul_of_nonneg_left (by rw [heq]; exact h2.trans (le_max_left _ _)) (by positivity)))
        ((hnull_u0 (R ^ 2)).mono fun z hzu => by
          have hpos : 0 < ‖u z‖ := norm_pos_iff.mpr hzu
          obtain ⟨N, hN⟩ := exists_nat_gt (2 / ‖u z‖)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          have hgt : 2 * εn n < ‖u z‖ := by
            dsimp [εn]; rw [mul_one_div, div_lt_iff₀ (by positivity)]
            have h1 : 2 / ‖u z‖ < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 1))
            have h2 := (div_lt_iff₀ hpos).mp h1; linarith
          obtain ⟨h1, h2⟩ := (hχ_grad_bd (εn n) (hεn_pos n) z).1 (Or.inr (Or.inl hgt))
          rw [h1, h2]; ring)
    -- Compare `E_{B_{R₀}}(v n) ≤ E_{B_{R₀}}(v n + φ) + cost(v n)`!
    have hmin_v : ∀ n : ℕ,
        (∫ z in Metric.ball (0 : ℂ) R₀, planarDens b (v n) z) ≤
        (∫ z in Metric.ball (0 : ℂ) R₀, planarDens b (fun z => v n z + φ z) z) +
        2 * b * Real.pi ^ 2 * ((∫ z in Metric.ball (0 : ℂ) (R ^ 2),
          (dx (χ (εn n)) z ^ 2 + dy (χ (εn n)) z ^ 2) * ‖u z‖ ^ 2) + C_log / Real.log R) := by
      intro n
      have hcomp := hmin.2 (R ^ 2) (by positivity) (fun z => v n z + φ z) ((hv_cd n).add hφ_cd)
        fun z hz => by
          have hφ0 : φ z = 0 := hφ_out z (fun h => hz (hR0_sub h))
          simp [v, hα_out n z hz, hφ0]
      -- Split `ball 0 (R^2)` into `ball 0 R₀` and complement where `φ = 0`!
      have hsplit : ∀ w : ℂ → ℂ, ContDiff ℝ sm w →
          (∫ z in Metric.ball (0 : ℂ) (R ^ 2), planarDens b w z) =
          (∫ z in Metric.ball (0 : ℂ) R₀, planarDens b w z) +
          (∫ z in Metric.ball (0 : ℂ) (R ^ 2) \ Metric.ball (0 : ℂ) R₀, planarDens b w z) := by
        intro w hw
        have hci : IntegrableOn (planarDens b w) (Metric.ball (0 : ℂ) (R ^ 2)) :=
          mv1_int_planar b (R ^ 2) hw
        have hun : Metric.ball (0 : ℂ) (R ^ 2) = Metric.ball (0 : ℂ) R₀ ∪
            (Metric.ball (0 : ℂ) (R ^ 2) \ Metric.ball (0 : ℂ) R₀) :=
          (Set.union_sdiff_cancel hR0_sub).symm
        conv_lhs => rw [hun]
        exact setIntegral_union disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
          (hci.mono_set hR0_sub) (hci.mono_set Set.sdiff_subset)
      have htail_eq : ∫ z in Metric.ball (0 : ℂ) (R ^ 2) \ Metric.ball (0 : ℂ) R₀,
          planarDens b (fun w => v n w + φ w) z =
          ∫ z in Metric.ball (0 : ℂ) (R ^ 2) \ Metric.ball (0 : ℂ) R₀, planarDens b (v n) z := by
        refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun z hz => ?_
        have hφ_z : φ z = 0 := hφ_out z hz.2
        have hdx_φ : dxc φ z = 0 := by
          have hnb : (Metric.closedBall (0 : ℂ) R₀)ᶜ ∈ 𝓝 z → True := fun _ => trivial
          by_cases hgt : R₀ < ‖z‖
          · have hev : (fun t : ℝ => φ (z + (t : ℂ))) =ᶠ[𝓝 0] fun _ => 0 :=
              ((continuousAt_const.add Complex.continuous_ofReal.continuousAt).tendsto.eventually
                ((isOpen_lt continuous_const continuous_norm).mem_nhds (by simpa using hgt))).mono fun t ht =>
                hφ_out _ (by simpa [Metric.mem_ball, dist_zero_right] using not_lt.mpr ht.le)
            unfold dxc; rw [hev.deriv_eq, deriv_const]
          · have heq : ‖z‖ = R₀ := le_antisymm (not_lt.mp hgt)
              (not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hz.2))
            -- `φ = 0` on the ray `t ↦ z + t` for one sign; by continuity of `dxc φ`, `dxc φ z = 0`!
            have hcl_z : z ∈ closure (Metric.ball (0 : ℂ) R₀)ᶜ := subset_closure hz.2
            have hzero_out : ∀ w, R₀ < ‖w‖ → dxc φ w = 0 := fun w hw => by
              have hev : (fun t : ℝ => φ (w + (t : ℂ))) =ᶠ[𝓝 0] fun _ => 0 :=
                ((continuousAt_const.add Complex.continuous_ofReal.continuousAt).tendsto.eventually
                  ((isOpen_lt continuous_const continuous_norm).mem_nhds (by simpa using hw))).mono fun t ht =>
                  hφ_out _ (by simpa [Metric.mem_ball, dist_zero_right] using not_lt.mpr ht.le)
              unfold dxc; rw [hev.deriv_eq, deriv_const]
            by_contra hne_d
            have hpos_d : 0 < ‖dxc φ z‖ := norm_pos_iff.mpr hne_d
            obtain ⟨δ, hδ, hbd_d⟩ := Metric.continuousAt_iff.mp (contDiff_dxc hφ_cd).continuous.continuousAt _ hpos_d
            set w : ℂ := ((R₀ + δ / 2) / R₀ : ℝ) • z
            have hw_d : dist w z < δ := by
              rw [dist_eq_norm, show w - z = ((δ / 2 / R₀ : ℝ) : ℂ) * z by
                dsimp [w]; push_cast; field_simp [hR₀.ne']; ring,
                norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), heq]
              field_simp [hR₀.ne']; linarith
            have hw_gt : R₀ < ‖w‖ := by
              dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), heq]
              field_simp [hR₀.ne']; linarith
            have := hbd_d hw_d; rw [hzero_out w hw_gt, dist_zero_left] at this; linarith
        have hdy_φ : dyc φ z = 0 := by
          by_cases hgt : R₀ < ‖z‖
          · have hev : (fun t : ℝ => φ (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => 0 :=
              ((continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)).tendsto.eventually
                ((isOpen_lt continuous_const continuous_norm).mem_nhds (by simpa using hgt))).mono fun t ht =>
                hφ_out _ (by simpa [Metric.mem_ball, dist_zero_right] using not_lt.mpr ht.le)
            unfold dyc; rw [hev.deriv_eq, deriv_const]
          · have heq : ‖z‖ = R₀ := le_antisymm (not_lt.mp hgt)
              (not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hz.2))
            have hzero_out : ∀ w, R₀ < ‖w‖ → dyc φ w = 0 := fun w hw => by
              have hev : (fun t : ℝ => φ (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => 0 :=
                ((continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)).tendsto.eventually
                  ((isOpen_lt continuous_const continuous_norm).mem_nhds (by simpa using hw))).mono fun t ht =>
                  hφ_out _ (by simpa [Metric.mem_ball, dist_zero_right] using not_lt.mpr ht.le)
              unfold dyc; rw [hev.deriv_eq, deriv_const]
            by_contra hne_d
            have hpos_d : 0 < ‖dyc φ z‖ := norm_pos_iff.mpr hne_d
            obtain ⟨δ, hδ, hbd_d⟩ := Metric.continuousAt_iff.mp (contDiff_dyc hφ_cd).continuous.continuousAt _ hpos_d
            set w : ℂ := ((R₀ + δ / 2) / R₀ : ℝ) • z
            have hw_d : dist w z < δ := by
              rw [dist_eq_norm, show w - z = ((δ / 2 / R₀ : ℝ) : ℂ) * z by
                dsimp [w]; push_cast; field_simp [hR₀.ne']; ring,
                norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), heq]
              field_simp [hR₀.ne']; linarith
            have hw_gt : R₀ < ‖w‖ := by
              dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), heq]
              field_simp [hR₀.ne']; linarith
            have := hbd_d hw_d; rw [hzero_out w hw_gt, dist_zero_left] at this; linarith
        have hdx_add : dxc (fun w => v n w + φ w) z = dxc (v n) z := by
          rw [mv1_dxc_add (hv_cd n) hφ_cd z, hdx_φ, add_zero]
        have hdy_add : dyc (fun w => v n w + φ w) z = dyc (v n) z := by
          rw [mv1_dyc_add (hv_cd n) hφ_cd z, hdy_φ, add_zero]
        unfold planarDens covX0 covY0; rw [hdx_add, hdy_add]; dsimp only; rw [hφ_z, add_zero]
      have hcost_bd : b * ∫ z in Metric.ball (0 : ℂ) (R ^ 2),
          (dx (α n) z ^ 2 + dy (α n) z ^ 2) * ‖u z‖ ^ 2 ≤
          2 * b * Real.pi ^ 2 * ((∫ z in Metric.ball (0 : ℂ) (R ^ 2),
            (dx (χ (εn n)) z ^ 2 + dy (χ (εn n)) z ^ 2) * ‖u z‖ ^ 2) + C_log / Real.log R) := by
        have hpt_α : ∀ z : ℂ, (dx (α n) z ^ 2 + dy (α n) z ^ 2) * ‖u z‖ ^ 2 ≤
            2 * Real.pi ^ 2 * ((dx (χ (εn n)) z ^ 2 + dy (χ (εn n)) z ^ 2) * ‖u z‖ ^ 2 +
              (dx η z ^ 2 + dy η z ^ 2)) := fun z => by
          have hx := dx_mul' (hχ_cd (εn n) (hεn_pos n)) hη_cd z
          have hy := dy_mul' (hχ_cd (εn n) (hεn_pos n)) hη_cd z
          have hda_x : dx (α n) z = Real.pi * (dx (χ (εn n)) z * η z + χ (εn n) z * dx η z) := by
            have : α n = fun w => Real.pi * (χ (εn n) w * η w) := funext fun w => by dsimp [α]; ring
            rw [this, show dx (fun w => Real.pi * (χ (εn n) w * η w)) z =
              Real.pi * dx (fun w => χ (εn n) w * η w) z from by
                unfold dx; exact ((hasDerivAt_x ((hχ_cd (εn n) (hεn_pos n)).mul hη_cd) z 0).const_mul Real.pi).deriv |>
                  fun h => by simp at h ⊢, hx]
          have hda_y : dy (α n) z = Real.pi * (dy (χ (εn n)) z * η z + χ (εn n) z * dy η z) := by
            have : α n = fun w => Real.pi * (χ (εn n) w * η w) := funext fun w => by dsimp [α]; ring
            rw [this, show dy (fun w => Real.pi * (χ (εn n) w * η w)) z =
              Real.pi * dy (fun w => χ (εn n) w * η w) z from by
                unfold dy; exact ((hasDerivAt_y ((hχ_cd (εn n) (hεn_pos n)).mul hη_cd) z 0).const_mul Real.pi).deriv |>
                  fun h => by simp at h ⊢, hy]
          have hη_sq : η z ^ 2 ≤ 1 := by nlinarith [(hη_01 z).1, (hη_01 z).2]
          have hχ_sq : χ (εn n) z ^ 2 ≤ 1 := by
            rw [hχ_def]; dsimp only
            by_cases hU : z ∈ U₀
            · rw [ite_eq_left hU]; nlinarith [Real.smoothTransition.nonneg (‖u z‖ / εn n - 1),
                                              Real.smoothTransition.le_one (‖u z‖ / εn n - 1)]
            · rw [ite_eq_right hU]; norm_num
          have hu_sq : ‖u z‖ ^ 2 ≤ 1 := by nlinarith [hbd z, norm_nonneg (u z)]
          rw [hda_x, hda_y]
          set ax := dx (χ (εn n)) z; set ay := dy (χ (εn n)) z
          set bx := dx η z; set by' := dy η z
          have h1 : (ax * η z + χ (εn n) z * bx) ^ 2 ≤ 2 * ax ^ 2 + 2 * bx ^ 2 := by
            have ha : (ax * η z) ^ 2 ≤ ax ^ 2 := by
              rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) hη_sq
            have hb : (χ (εn n) z * bx) ^ 2 ≤ bx ^ 2 := by
              rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hχ_sq
            calc _ ≤ 2 * (ax * η z) ^ 2 + 2 * (χ (εn n) z * bx) ^ 2 := mv1_sq_add_le _ _
              _ ≤ 2 * ax ^ 2 + 2 * bx ^ 2 := by linarith
          have h2 : (ay * η z + χ (εn n) z * by') ^ 2 ≤ 2 * ay ^ 2 + 2 * by' ^ 2 := by
            have ha : (ay * η z) ^ 2 ≤ ay ^ 2 := by
              rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) hη_sq
            have hb : (χ (εn n) z * by') ^ 2 ≤ by' ^ 2 := by
              rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hχ_sq
            calc _ ≤ 2 * (ay * η z) ^ 2 + 2 * (χ (εn n) z * by') ^ 2 := mv1_sq_add_le _ _
              _ ≤ 2 * ay ^ 2 + 2 * by' ^ 2 := by linarith
          have h3 : ((Real.pi * (ax * η z + χ (εn n) z * bx)) ^ 2 +
              (Real.pi * (ay * η z + χ (εn n) z * by')) ^ 2) ≤
              2 * Real.pi ^ 2 * ((ax ^ 2 + ay ^ 2) + (bx ^ 2 + by' ^ 2)) := by
            rw [mul_pow, mul_pow, ← mul_add]
            calc Real.pi ^ 2 * ((ax * η z + χ (εn n) z * bx) ^ 2 + (ay * η z + χ (εn n) z * by') ^ 2)
                ≤ Real.pi ^ 2 * ((2 * ax ^ 2 + 2 * bx ^ 2) + (2 * ay ^ 2 + 2 * by' ^ 2)) :=
                  mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg _)
              _ = 2 * Real.pi ^ 2 * ((ax ^ 2 + ay ^ 2) + (bx ^ 2 + by' ^ 2)) := by ring
          calc _ ≤ 2 * Real.pi ^ 2 * ((ax ^ 2 + ay ^ 2) + (bx ^ 2 + by' ^ 2)) * ‖u z‖ ^ 2 :=
                mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
            _ = 2 * Real.pi ^ 2 * ((ax ^ 2 + ay ^ 2) * ‖u z‖ ^ 2 + (bx ^ 2 + by' ^ 2) * ‖u z‖ ^ 2) := by ring
            _ ≤ 2 * Real.pi ^ 2 * ((ax ^ 2 + ay ^ 2) * ‖u z‖ ^ 2 + (bx ^ 2 + by' ^ 2)) := by
                refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
                exact mul_le_of_le_one_right (by positivity) hu_sq
        have hi1 : IntegrableOn (fun z => (dx (α n) z ^ 2 + dy (α n) z ^ 2) * ‖u z‖ ^ 2)
            (Metric.ball (0 : ℂ) (R ^ 2)) := mv1_int_Q hgl.1 (hα_cd n) (R ^ 2)
        have hi2 : IntegrableOn (fun z => (dx (χ (εn n)) z ^ 2 + dy (χ (εn n)) z ^ 2) * ‖u z‖ ^ 2)
            (Metric.ball (0 : ℂ) (R ^ 2)) := mv1_int_Q hgl.1 (hχ_cd (εn n) (hεn_pos n)) (R ^ 2)
        have hi3_all : Integrable (fun z => dx η z ^ 2 + dy η z ^ 2) := by
          have hsupp : HasCompactSupport (fun z => dx η z ^ 2 + dy η z ^ 2) :=
            HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (R ^ 2)) fun z hz => by
              by_contra hnot
              have hgt : R ^ 2 < ‖z‖ := not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hnot)
              have hev : ∀ᶠ w in 𝓝 z, η w = 0 :=
                Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt)
                  fun w hw => hη_zero w hw.le
              have hx0 : dx η z = 0 := by
                have hcx : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := continuousAt_const.add Complex.continuous_ofReal.continuousAt
                have hev' : ∀ᶠ w in 𝓝 (z + ((0 : ℝ) : ℂ)), η w = 0 := by rwa [Complex.ofReal_zero, add_zero]
                have hte : (fun t : ℝ => η (z + (t : ℂ))) =ᶠ[𝓝 0] fun _ => 0 := hcx.tendsto.eventually hev'
                unfold dx; rw [hte.deriv_eq, deriv_const]
              have hy0 : dy η z = 0 := by
                have hcy : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
                  continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
                have hev' : ∀ᶠ w in 𝓝 (z + Complex.I * ((0 : ℝ) : ℂ)), η w = 0 := by
                  rwa [Complex.ofReal_zero, mul_zero, add_zero]
                have hte : (fun t : ℝ => η (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => 0 := hcy.tendsto.eventually hev'
                unfold dy; rw [hte.deriv_eq, deriv_const]
              exact hz (by simp [hx0, hy0])
          exact (cont_of_sm (((contDiff_dx hη_cd).pow 2).add ((contDiff_dy hη_cd).pow 2))).integrable_of_hasCompactSupport hsupp
        have hi3 : IntegrableOn (fun z => dx η z ^ 2 + dy η z ^ 2) (Metric.ball (0 : ℂ) (R ^ 2)) :=
          hi3_all.integrableOn
        have hm := setIntegral_mono_on hi1 ((hi2.add hi3).const_mul (2 * Real.pi ^ 2)) measurableSet_ball
          fun z _ => hpt_α z
        rw [integral_const_mul] at hm
        change (∫ z in Metric.ball (0 : ℂ) (R ^ 2), (dx (α n) z ^ 2 + dy (α n) z ^ 2) * ‖u z‖ ^ 2) ≤
          2 * Real.pi ^ 2 * ∫ z in Metric.ball (0 : ℂ) (R ^ 2),
            ((dx (χ (εn n)) z ^ 2 + dy (χ (εn n)) z ^ 2) * ‖u z‖ ^ 2 + (dx η z ^ 2 + dy η z ^ 2)) at hm
        have hadd := integral_add hi2 hi3
        change (∫ z in Metric.ball (0 : ℂ) (R ^ 2), ((dx (χ (εn n)) z ^ 2 + dy (χ (εn n)) z ^ 2) * ‖u z‖ ^ 2 +
            (dx η z ^ 2 + dy η z ^ 2))) = _ at hadd
        rw [hadd] at hm
        have hη_ball : ∫ z in Metric.ball (0 : ℂ) (R ^ 2), (dx η z ^ 2 + dy η z ^ 2) ≤ C_log / Real.log R :=
          (setIntegral_le_integral hi3_all (Eventually.of_forall fun _ => by positivity)).trans hη_en
        calc b * ∫ z in Metric.ball (0 : ℂ) (R ^ 2), (dx (α n) z ^ 2 + dy (α n) z ^ 2) * ‖u z‖ ^ 2
            ≤ b * (2 * Real.pi ^ 2 *
                ((∫ z in Metric.ball (0 : ℂ) (R ^ 2), (dx (χ (εn n)) z ^ 2 + dy (χ (εn n)) z ^ 2) * ‖u z‖ ^ 2) +
                 ∫ z in Metric.ball (0 : ℂ) (R ^ 2), (dx η z ^ 2 + dy η z ^ 2))) :=
              mul_le_mul_of_nonneg_left hm hb_pos.le
          _ ≤ b * (2 * Real.pi ^ 2 *
                ((∫ z in Metric.ball (0 : ℂ) (R ^ 2), (dx (χ (εn n)) z ^ 2 + dy (χ (εn n)) z ^ 2) * ‖u z‖ ^ 2) +
                 C_log / Real.log R)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl hη_ball) (by positivity)) hb_pos.le
          _ = 2 * b * Real.pi ^ 2 *
                ((∫ z in Metric.ball (0 : ℂ) (R ^ 2), (dx (χ (εn n)) z ^ 2 + dy (χ (εn n)) z ^ 2) * ‖u z‖ ^ 2) +
                 C_log / Real.log R) := by ring
      rw [hsplit (fun w => v n w + φ w) ((hv_cd n).add hφ_cd), htail_eq] at hcomp
      have hv_split := hsplit (v n) (hv_cd n)
      have hcost := hv_cost n
      linarith
    -- Pass `n → ∞` by dominated convergence on `ball 0 R₀`!
    have hconv_dens : ∀ (ψ : ℂ → ℂ), ContDiff ℝ sm ψ →
        Tendsto (fun n : ℕ => ∫ z in Metric.ball (0 : ℂ) R₀, planarDens b (fun w => v n w + ψ w) z)
          atTop (𝓝 (∫ z in Metric.ball (0 : ℂ) R₀,
            (b * (‖uTx z + dxc ψ z - Complex.I * (A0x z : ℂ) * (uT z + ψ z)‖ ^ 2 +
                  ‖uTy z + dyc ψ z - Complex.I * (A0y z : ℂ) * (uT z + ψ z)‖ ^ 2) +
              (1 - ‖uT z + ψ z‖ ^ 2) ^ 2 / 2))) :=
      mv1_noarc_conv_dens hb_pos hbd hgl.1 hCst1 hR₀ hRR0 hη_one hχ_cd hχ_grad_bd
        huT_def huTx_def huTy_def hχ_def (hnull_u0 R₀) rfl hεn_pos rfl hα_cd rfl hv_cd hcov_rot
    have hL := hconv_dens (fun _ => 0) contDiff_const
    have hR' := hconv_dens φ hφ_cd
    have hd0x : ∀ z : ℂ, dxc (fun _ => (0 : ℂ)) z = 0 := fun z => by unfold dxc; simp
    have hd0y : ∀ z : ℂ, dyc (fun _ => (0 : ℂ)) z = 0 := fun z => by unfold dyc; simp
    simp only [add_zero, hd0x, hd0y] at hL
    have hRHS_lim : Tendsto (fun n : ℕ =>
        (∫ z in Metric.ball (0 : ℂ) R₀, planarDens b (fun w => v n w + φ w) z) +
        2 * b * Real.pi ^ 2 * ((∫ z in Metric.ball (0 : ℂ) (R ^ 2),
          (dx (χ (εn n)) z ^ 2 + dy (χ (εn n)) z ^ 2) * ‖u z‖ ^ 2) + C_log / Real.log R))
        atTop (𝓝 ((∫ z in Metric.ball (0 : ℂ) R₀,
            (b * (‖uTx z + dxc φ z - Complex.I * (A0x z : ℂ) * (uT z + φ z)‖ ^ 2 +
                  ‖uTy z + dyc φ z - Complex.I * (A0y z : ℂ) * (uT z + φ z)‖ ^ 2) +
              (1 - ‖uT z + φ z‖ ^ 2) ^ 2 / 2)) + 2 * b * Real.pi ^ 2 * (C_log / Real.log R))) := by
      simpa using hR'.add ((hchi_lim.add tendsto_const_nhds).const_mul (2 * b * Real.pi ^ 2))
    have hle_lim := le_of_tendsto_of_tendsto hL hRHS_lim (Eventually.of_forall hmin_v)
    simpa using hle_lim
  -- Let `R → ∞` so `C_log / log R → 0`!
  have hlog_0 : Tendsto (fun n : ℕ => 2 * b * Real.pi ^ 2 * (C_log / Real.log (max R₀ 2 + n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.log (max R₀ 2 + (n : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds.div_atTop h1).const_mul (2 * b * Real.pi ^ 2)
  have hRHS_lim : Tendsto (fun n : ℕ =>
      (∫ z in Metric.ball (0 : ℂ) R₀,
        (b * (‖uTx z + dxc φ z - Complex.I * (A0x z : ℂ) * (uT z + φ z)‖ ^ 2 +
              ‖uTy z + dyc φ z - Complex.I * (A0y z : ℂ) * (uT z + φ z)‖ ^ 2) +
          (1 - ‖uT z + φ z‖ ^ 2) ^ 2 / 2)) +
      2 * b * Real.pi ^ 2 * (C_log / Real.log (max R₀ 2 + n))) atTop
      (𝓝 (∫ z in Metric.ball (0 : ℂ) R₀,
        (b * (‖uTx z + dxc φ z - Complex.I * (A0x z : ℂ) * (uT z + φ z)‖ ^ 2 +
              ‖uTy z + dyc φ z - Complex.I * (A0y z : ℂ) * (uT z + φ z)‖ ^ 2) +
          (1 - ‖uT z + φ z‖ ^ 2) ^ 2 / 2))) := by
    simpa using tendsto_const_nhds.add hlog_0
  exact ge_of_tendsto hRHS_lim
    (Eventually.of_forall fun n : ℕ => hR_ineq (max R₀ 2 + n) (by linarith [Nat.cast_nonneg (α := ℝ) n]))

end GeoMV1
