import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.StereographicChart
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.PeriodicBeurling

/-!
# Disk estimates for the complex unfolding

The modulus gap follows from the submean property on circles translated
through a small disk. The holomorphic rigidity estimate uses two moments.
The first bounds oscillation at a scale where the modulus stays away from zero.
The second tests the oscillation against the reciprocal of the function.
The uniform approximation argument for Weyl's lemma uses the disk mean.
-/

open Real Metric MeasureTheory Set

noncomputable section

namespace GeoCD

private def diskProfile (z : ℂ) : ℝ := (2 / (1 + ‖z‖ ^ 2)) ^ 6

private theorem diskProfile_cont : Continuous diskProfile := by
  unfold diskProfile
  exact (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
    (fun z => by change (1:ℝ) + ‖z‖ ^ 2 ≠ 0; positivity)).pow 6

private theorem diskProfile_inner {z : ℂ} (hz : ‖z‖ ≤ 1/32) :
    63 ≤ diskProfile z := by
  calc
    (63 : ℝ) ≤ (2 / (1 + (1/32 : ℝ) ^ 2)) ^ 6 := by norm_num
    _ ≤ diskProfile z := by
      unfold diskProfile
      gcongr

private theorem diskProfile_outer {z w : ℂ} (hz : ‖z‖ ≤ 1/32)
    (hw : w ∈ Metric.sphere z |(1/8 : ℝ)|) : diskProfile w ≤ 62 := by
  have hw' : ‖w - z‖ = 1/8 := by
    simpa [Metric.mem_sphere, dist_eq_norm, abs_of_pos (by norm_num : (0:ℝ) < 1/8)] using hw
  have hlo : (3:ℝ)/32 ≤ ‖w‖ := by linarith [norm_sub_le w z]
  calc
    diskProfile w ≤ (2 / (1 + (3/32 : ℝ) ^ 2)) ^ 6 := by
      unfold diskProfile
      gcongr
    _ ≤ 62 := by norm_num

private theorem diskSubmean {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 (1/4))) {z : ℂ} (hz : ‖z‖ ≤ 1/32) :
    1 ≤ |‖h z‖ - diskProfile z| +
      circleAverage (fun w => |‖h w‖ - diskProfile w|) z (1/8) := by
  have sub : closedBall z |(1/8 : ℝ)| ⊆ ball 0 (1/4) := by
    apply closedBall_subset_ball'
    rw [dist_zero_right, abs_of_pos (by norm_num : (0:ℝ) < 1/8)]
    linarith
  have hol : DiffContOnCl ℂ h (ball z |(1/8 : ℝ)|) := by
    apply DifferentiableOn.diffContOnCl
    exact hh.mono (closure_minimal ball_subset_closedBall isClosed_closedBall |>.trans sub)
  have hc := hh.continuousOn.norm.mono (sphere_subset_closedBall.trans sub)
  have he : CircleIntegrable (fun w => |‖h w‖ - diskProfile w|) z (1/8) :=
    (hc.sub diskProfile_cont.continuousOn).abs.circleIntegrable'
  have hm : ‖h z‖ ≤ 62 + circleAverage (fun w => |‖h w‖ - diskProfile w|) z (1/8) := by
    calc
      ‖h z‖ = ‖circleAverage h z (1/8)‖ := by rw [hol.circleAverage]
      _ ≤ circleAverage (fun w => ‖h w‖) z (1/8) := norm_circleAverage_le_circleAverage_norm
      _ ≤ circleAverage (fun w => 62 + |‖h w‖ - diskProfile w|) z (1/8) := by
        apply circleAverage_mono hc.circleIntegrable' ((circleIntegrable_const 62 z _).add he)
        intro w hw
        change ‖h w‖ ≤ 62 + |‖h w‖ - diskProfile w|
        linarith [diskProfile_outer hz hw, le_abs_self (‖h w‖ - diskProfile w)]
      _ = _ := by
        rw [circleAverage_fun_add (circleIntegrable_const 62 z _) he, circleAverage_const]
  linarith [diskProfile_inner hz, neg_le_abs (‖h z‖ - diskProfile z)]

private theorem translate_integral_le {D K : Set ℂ} (hD : MeasurableSet D)
    (hK : MeasurableSet K) {f : ℂ → ℝ} (hi : IntegrableOn f D)
    (hn : ∀ z, 0 ≤ f z) (v : ℂ) (hv : ∀ z ∈ K, z + v ∈ D) :
    (∫ z in K, f (z + v)) ≤ ∫ w in D, f w := by
  have hi' := (integrable_indicator_iff hD).mpr hi
  calc
    (∫ z in K, f (z + v)) = ∫ z in K, D.indicator f (z + v) := by
      apply setIntegral_congr_fun hK
      exact fun z hz => (indicator_of_mem (hv z hz) _).symm
    _ ≤ ∫ z : ℂ, D.indicator f (z + v) := by
      apply setIntegral_le_integral (hi'.comp_add_right v)
      exact Filter.Eventually.of_forall fun z => indicator_nonneg (fun x _ => hn x) _
    _ = _ := by rw [integral_add_right_eq_self, integral_indicator hD]

theorem integral_circleAverage_le {D K : Set ℂ} (hD : MeasurableSet D)
    (hK : IsCompact K) {f : ℂ → ℝ} (hi : IntegrableOn f D) (hc : ContinuousOn f D)
    (hn : ∀ z, 0 ≤ f z) (r : ℝ) (hv : ∀ z ∈ K, Metric.sphere z |r| ⊆ D) :
    IntegrableOn (fun z => circleAverage f z r) K ∧
    (∫ z in K, circleAverage f z r) ≤ ∫ w in D, f w := by
  let g := fun (z : ℂ) (θ : ℝ) => f (circleMap z r θ)
  have gm (z : ℂ) (hz : z ∈ K) (θ : ℝ) : circleMap z r θ ∈ D := by
    apply hv z hz
    simp
  have gc : ContinuousOn (Function.uncurry g) (K ×ˢ Icc 0 (2 * π)) := by
    change ContinuousOn (fun p : ℂ × ℝ => f (circleMap p.1 r p.2)) _
    apply hc.comp
    · change ContinuousOn (fun p : ℂ × ℝ => p.1 + r * Complex.exp (p.2 * Complex.I)) _
      fun_prop
    · exact fun p hp => gm _ hp.1 _
  have gi : Integrable (Function.uncurry g)
      ((volume.restrict K).prod (volume.restrict (Ioc 0 (2 * π)))) := by
    rw [Measure.prod_restrict]
    exact (gc.integrableOn_compact (hK.prod isCompact_Icc)).mono_set
      (prod_mono Subset.rfl Ioc_subset_Icc_self)
  have havg (z : ℂ) : circleAverage f z r =
      (2 * π)⁻¹ * ∫ θ in Ioc 0 (2 * π), g z θ := by
    rw [circleAverage_def, intervalIntegral.integral_of_le two_pi_pos.le, smul_eq_mul]
  simp_rw [havg]
  refine ⟨gi.integral_prod_left.const_mul _, ?_⟩
  rw [integral_const_mul, integral_integral_swap gi]
  calc
    _ ≤ (2 * π)⁻¹ * ∫ _θ in Ioc 0 (2 * π), (∫ w in D, f w) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply setIntegral_mono_on gi.integral_prod_right
        (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
      intro θ _
      have eqv (z : ℂ) : circleMap z r θ = z + circleMap 0 r θ := by
        simp [circleMap]
      change (∫ z in K, f (circleMap z r θ)) ≤ _
      have eg : (fun z => f (circleMap z r θ)) =
          fun z => f (z + circleMap 0 r θ) := by funext z; rw [eqv z]
      rw [eg]
      apply translate_integral_le hD hK.measurableSet hi hn
      exact fun z hz => by rw [← eqv]; exact gm _ hz _
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left two_pi_pos.le,
          smul_eq_mul, inv_mul_cancel_left₀ two_pi_pos.ne']

/-- The sixth power of the spherical conformal factor has a positive L¹
distance from the modulus of every integrable holomorphic function. -/
theorem diskGap : ∃ c : ℝ, 0 < c ∧ ∀ h : ℂ → ℂ,
    DifferentiableOn ℂ h (ball 0 (1/4)) →
    IntegrableOn h (ball 0 (1/4)) →
    c ≤ ∫ z in ball (0 : ℂ) (1/4), |‖h z‖ - (2 / (1 + ‖z‖ ^ 2)) ^ 6| := by
  let K := closedBall (0 : ℂ) (1/32)
  let D := ball (0 : ℂ) (1/4)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKD : K ⊆ D := closedBall_subset_ball (by norm_num)
  have hKp : 0 < volume.real K := by
    exact ENNReal.toReal_pos (measure_closedBall_pos volume (0 : ℂ)
      (by norm_num : (0:ℝ) < 1/32)).ne' hK.measure_lt_top.ne
  refine ⟨volume.real K / 2, by positivity, ?_⟩
  intro h hh hhi
  let e := fun z => |‖h z‖ - diskProfile z|
  have ei : IntegrableOn e D :=
    (hhi.norm.sub ((diskProfile_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (1/4 : ℝ))).mono_set ball_subset_closedBall)).abs
  have ec : ContinuousOn e D := (hh.continuousOn.norm.sub diskProfile_cont.continuousOn).abs
  have en (z : ℂ) : 0 ≤ e z := abs_nonneg _
  have hv (z : ℂ) (hz : z ∈ K) : Metric.sphere z |(1/8 : ℝ)| ⊆ D := by
    apply sphere_subset_closedBall.trans
    apply closedBall_subset_ball'
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/8)]
    linarith [mem_closedBall.mp hz]
  obtain ⟨hi, hl⟩ := integral_circleAverage_le measurableSet_ball hK ei ec en (1/8) hv
  have h0 := ei.mono_set hKD
  have he : (∫ z in K, e z) ≤ (∫ z in D, e z) :=
    setIntegral_mono_set ei (Filter.Eventually.of_forall en) hKD.eventuallySubset
  have h1 : (∫ _z in K, (1:ℝ)) ≤ ∫ z in K, e z + circleAverage e z (1/8) := by
    apply setIntegral_mono_on (integrableOn_const hK.measure_lt_top.ne) (h0.add hi) hK.measurableSet
    intro z hz
    exact diskSubmean hh (by simpa [K, mem_closedBall] using hz)
  rw [setIntegral_const, smul_eq_mul, mul_one, integral_add h0 hi] at h1
  change volume.real K / 2 ≤ ∫ z in D, e z
  linarith

open Complex

private def spin (c : ℂ) (θ : ℝ) (z : ℂ) : ℂ :=
  c + (Circle.exp θ : ℂ) * (z - c)

private theorem spin_dist (c : ℂ) (θ : ℝ) (z : ℂ) :
    dist (spin c θ z) c = dist z c := by
  simp [spin, dist_eq_norm]

private theorem spin_integral (c : ℂ) (θ : ℝ) (r : ℝ) (h : ℂ → ℂ) :
    (∫ z in closedBall c r, h (spin c θ z)) = ∫ z in closedBall c r, h z := by
  have mp : MeasurePreserving (spin c θ) volume volume := by
    change MeasurePreserving (fun z => c + (Circle.exp θ : ℂ) * (z + -c)) volume volume
    exact (measurePreserving_add_left volume c).comp
      ((rotation (Circle.exp θ)).measurePreserving.comp
        (measurePreserving_add_right volume (-c)))
  have iso : Isometry (spin c θ) := by
    apply Isometry.of_dist_eq
    intro x y
    simp [spin, dist_eq_norm, ← mul_sub]
  have pre : (spin c θ) ⁻¹' closedBall c r = closedBall c r := by
    ext z
    simp only [mem_preimage, mem_closedBall, spin_dist]
  simpa only [pre] using mp.setIntegral_preimage_emb
    iso.isClosedEmbedding.measurableEmbedding h (closedBall c r)

private theorem spin_mean {h : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hh : DifferentiableOn ℂ h (closedBall c r)) {z : ℂ} (hz : z ∈ closedBall c r) :
    (∫ θ in Ioc 0 (2 * π), h (spin c θ z)) = (2 * π) • h c := by
  let F := fun w : ℂ => c + w * (z - c)
  have hh' : DiffContOnCl ℂ (fun w => h (F w)) (ball 0 |(1:ℝ)|) := by
    apply DifferentiableOn.diffContOnCl
    rw [abs_one, closure_ball _ one_ne_zero]
    apply hh.comp
    · unfold F
      fun_prop
    · intro w hw
      have hw' : ‖w‖ ≤ 1 := by simpa [mem_closedBall] using hw
      have hz' : ‖z - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
      rw [mem_closedBall, dist_eq_norm]
      simp only [F, add_sub_cancel_left, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw').trans hz'
  have e := hh'.circleAverage
  rw [circleAverage_def, intervalIntegral.integral_of_le two_pi_pos.le,
      inv_smul_eq_iff₀ two_pi_pos.ne'] at e
  simpa [F, circleMap, spin, Circle.coe_exp] using e

/-- Rotating a disk converts the circle mean to a disk mean. -/
theorem integral_closedBall_holomorphic {h : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hh : DifferentiableOn ℂ h (closedBall c r)) :
    (∫ z in closedBall c r, h z) = volume.real (closedBall c r) • h c := by
  let g := fun (z : ℂ) (θ : ℝ) => h (spin c θ z)
  have gc : ContinuousOn (Function.uncurry g) (closedBall c r ×ˢ Icc 0 (2 * π)) := by
    change ContinuousOn (fun p : ℂ × ℝ => h (spin c p.2 p.1)) _
    apply hh.continuousOn.comp
    · simp only [spin, Circle.coe_exp]
      fun_prop
    · intro p hp
      rw [mem_closedBall, spin_dist]
      exact mem_closedBall.mp hp.1
  have gi : Integrable (Function.uncurry g)
      ((volume.restrict (closedBall c r)).prod (volume.restrict (Ioc 0 (2 * π)))) := by
    rw [Measure.prod_restrict]
    exact (gc.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
      (prod_mono Subset.rfl Ioc_subset_Icc_self)
  have e : (∫ z in closedBall c r, (2 * π) • h c) =
      ∫ _θ in Ioc 0 (2 * π), ∫ z in closedBall c r, h z := by
    refine Eq.trans ?_ ((integral_integral_swap gi).trans ?_)
    · exact setIntegral_congr_fun measurableSet_closedBall (fun _ hz => (spin_mean hh hz).symm)
    · exact setIntegral_congr_fun measurableSet_Ioc (fun θ _ => spin_integral c θ r h)
  rw [setIntegral_const, setIntegral_const, Real.volume_real_Ioc, sub_zero,
      max_eq_left two_pi_pos.le, smul_comm] at e
  exact (smul_right_injective ℂ two_pi_pos.ne') e.symm

open scoped ComplexConjugate

private theorem inverse_strain {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : a/2 ≤ ‖u‖) :
    ‖conj u - (a:ℂ) ^ 2 / u‖ ≤ 3 * |‖u‖ - a| := by
  have hp : 0 < ‖u‖ := by linarith
  have hn : u ≠ 0 := norm_pos_iff.mp hp
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← norm_mul, mul_sub, mul_div_cancel₀ _ hn, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_sub_sq, abs_mul, abs_of_pos (by linarith : 0 < ‖u‖ + a)]
  nlinarith [mul_le_mul_of_nonneg_right (show ‖u‖ + a ≤ 3 * ‖u‖ by linarith)
    (abs_nonneg (‖u‖ - a))]

/-- The signed term has zero disk mean when v is the center value.
The remaining error is quadratic in the modulus defect. -/
private theorem inverse_variance {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : a/2 ≤ ‖u‖) (v : ℂ) :
    ‖u - v‖ ^ 2 ≤ 2 * ((u - v) * ((a:ℂ) ^ 2 / u - conj v)).re +
      9 * (‖u‖ - a) ^ 2 := by
  let R := (u - v) * (conj u - (a:ℂ)^2 / u)
  have hr : R.re ≤ ‖u - v‖ * (3 * |‖u‖ - a|) :=
    (Complex.re_le_norm R).trans (by
      unfold R
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (inverse_strain ha hu) (norm_nonneg _))
  have hi : ‖u - v‖ ^ 2 =
      ((u - v) * ((a:ℂ) ^ 2 / u - conj v)).re + R.re := by
    rw [← Complex.add_re, show (u - v) * ((a:ℂ)^2 / u - conj v) + R =
      (u - v) * conj (u - v) by unfold R; rw [map_sub]; ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hq := sq_nonneg (‖u - v‖ - 3 * |‖u‖ - a|)
  nlinarith [sq_abs (‖u‖ - a)]

private theorem coarse_variance {a : ℝ} (ha : 0 < a) {v : ℂ} (hv : a - a/10000 ≤ ‖v‖)
    (u : ℂ) :
    ‖u - v‖ ^ 2 ≤ 10001 * (‖u‖ - a) ^ 2 + a ^ 2 / 1000 +
      2 * ((v - u) * conj v).re := by
  have h : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - ‖v‖ ^ 2 + 2 * ((v - u) * conj v).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  nlinarith [sq_nonneg (100 * (‖u‖ - a) - a / 100),
    pow_le_pow_left₀ (by linarith : 0 ≤ a - a/10000) hv 2]

private theorem diskBound {f g : ℂ → ℝ} {H : ℂ → ℂ} {c : ℂ} {r b k : ℝ}
    (hf : ContinuousOn f (closedBall c r)) (hg : ContinuousOn g (closedBall c r))
    (hH : DifferentiableOn ℂ H (closedBall c r)) (h0 : H c = 0)
    (hfg : ∀ z ∈ closedBall c r, f z ≤ k * g z + b + 2 * (H z).re) :
    (∫ z in closedBall c r, f z) ≤ k * (∫ z in closedBall c r, g z) +
        volume.real (closedBall c r) * b := by
  have hK := isCompact_closedBall c r
  have hI := hH.continuousOn.integrableOn_compact (μ := volume) hK
  have rI : Integrable (fun z => (H z).re) (volume.restrict (closedBall c r)) :=
    (Complex.continuous_re.comp_continuousOn hH.continuousOn).integrableOn_compact hK
  have gI := (hg.integrableOn_compact (μ := volume) hK).const_mul k
  have kI : Integrable (fun _ => b) (volume.restrict (closedBall c r)) :=
    integrableOn_const hK.measure_lt_top.ne
  have rZ : (∫ z in closedBall c r, (H z).re) = 0 := by
    change (∫ z in closedBall c r, RCLike.re (H z)) = 0
    rw [integral_re hI, integral_closedBall_holomorphic hH, h0, smul_zero, map_zero]
  have ho := setIntegral_mono_on (hf.integrableOn_compact hK)
    ((gI.add kI).add (rI.const_mul 2)) measurableSet_closedBall hfg
  rw [integral_add' (gI.add kI) (rI.const_mul 2), integral_add' gI kI,
    integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul,
    rZ, mul_zero, add_zero] at ho
  exact ho

private theorem diskVariance {h : ℂ → ℂ} {c : ℂ} {r a : ℝ} (ha : 0 < a)
    (hh : DifferentiableOn ℂ h (closedBall c r))
    (hl : ∀ z ∈ closedBall c r, a/2 ≤ ‖h z‖) :
    (∫ z in closedBall c r, ‖h z - h c‖ ^ 2) ≤
      9 * ∫ z in closedBall c r, (‖h z‖ - a) ^ 2 := by
  let H := fun z => (h z - h c) * ((a:ℂ) ^ 2 / h z - conj (h c))
  have hn (z : ℂ) (hz : z ∈ closedBall c r) : h z ≠ 0 :=
    norm_pos_iff.mp (by linarith [hl z hz])
  have hH : DifferentiableOn ℂ H (closedBall c r) :=
    (hh.sub_const _).mul (((differentiableOn_const ((a : ℂ) ^ 2)).div hh hn).sub_const _)
  have hc := hh.continuousOn
  have ho := diskBound (b := 0) (k := 9)
    ((hc.sub (continuousOn_const (c := h c))).norm.pow 2)
    ((hc.norm.sub (continuousOn_const (c := a))).pow 2)
    hH (by simp [H]) (fun z hz => by
      change ‖h z - h c‖ ^ 2 ≤ 9 * (‖h z‖ - a) ^ 2 + 0 + 2 * (H z).re
      unfold H
      linarith [inverse_variance ha (hl z hz) (h c)])
  simpa using ho

private lemma diskMeanSquare {h : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hh : DifferentiableOn ℂ h (closedBall c r)) (v : ℂ) :
    volume.real (closedBall c r) * ‖h c - v‖ ^ 2 ≤
    ∫ z in closedBall c r, ‖h z - v‖ ^ 2 := by
  let H := fun z => (h c - h z) * conj (h c - v)
  have hH : DifferentiableOn ℂ H (closedBall c r) :=
    (hh.const_sub _).mul_const _
  have hg : ContinuousOn (fun z => ‖h z - v‖ ^ 2) (closedBall c r) :=
    (hh.continuousOn.sub continuousOn_const).norm.pow 2
  have hf : ContinuousOn (fun _ => ‖h c - v‖ ^ 2) (closedBall c r) := continuousOn_const
  have ho := diskBound (b := 0) (k := 1) hf hg hH (by simp [H]) (fun z _ => by
    have e : ‖h c - v‖ ^ 2 + ‖h c - h z‖ ^ 2 = ‖h z - v‖ ^ 2 + 2 * (H z).re := by
      simp only [H, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    linarith [sq_nonneg ‖h c - h z‖])
  simpa [setIntegral_const] using ho

private lemma diskCoarse {h : ℂ → ℂ} {w : ℂ} {r a : ℝ} (ha : 0 < a)
    (hh : DifferentiableOn ℂ h (closedBall w r)) (hw : a - a/10000 ≤ ‖h w‖) :
    (∫ z in closedBall w r, ‖h z - h w‖ ^ 2) ≤
       10001 * (∫ z in closedBall w r, (‖h z‖ - a) ^ 2) +
         volume.real (closedBall w r) * (a ^ 2 / 1000) := by
  let H := fun z => (h w - h z) * conj (h w)
  have hH : DifferentiableOn ℂ H (closedBall w r) :=
    (hh.const_sub _).mul_const _
  refine diskBound ?_ ?_ hH (by simp [H]) ?_
  · exact (hh.continuousOn.sub continuousOn_const).norm.pow 2
  · exact (hh.continuousOn.norm.sub continuousOn_const).pow 2
  · exact fun z _ => coarse_variance ha hw (h z)

private lemma relArea (x y : ℂ) {t : ℝ} (ht : 0 < t) :
    volume.real (closedBall x (2*t)) = 16 * volume.real (closedBall y (t/2)) := by
  simp only [Measure.real_def, Complex.volume_closedBall, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*t),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ t/2)]
  ring

/-- Low energy prevents zeros. First choose a point near the center with
good modulus, then compare its variance estimate with the disk submean
inequality at each point of the inner disk. -/
private theorem lower_disk {h : ℂ → ℂ} {c : ℂ} {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hh : DifferentiableOn ℂ h (closedBall c (3*t)))
    (hI : (∫ z in closedBall c (3*t), (‖h z‖ - a) ^ 2) <
      volume.real (closedBall c (t/2)) * (a ^ 2 / 100000000)) :
    ∀ z ∈ closedBall c t, a/2 ≤ ‖h z‖ := by
  let e := fun z => (‖h z‖ - a)^2
  have ei : IntegrableOn e (closedBall c (3*t)) :=
    ((hh.continuousOn.norm.sub continuousOn_const).pow 2).integrableOn_compact
      (isCompact_closedBall _ _)
  have en : 0 ≤ᵐ[volume.restrict (closedBall c (3*t))] e :=
    Filter.Eventually.of_forall fun _ => sq_nonneg _
  have he : ∃ w ∈ closedBall c (t/2), a - a/10000 ≤ ‖h w‖ := by
    by_contra! hn
    have sub : closedBall c (t/2) ⊆ closedBall c (3*t) :=
      closedBall_subset_closedBall (by linarith)
    have he' : ∀ w ∈ closedBall c (t/2), a^2 / 100000000 ≤ e w := by
      intro w hw
      unfold e
      nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ a/10000)
        (show a/10000 ≤ a - ‖h w‖ by linarith [hn w hw]) 2]
    have h1 := setIntegral_ge_of_const_le measurableSet_closedBall
      (isCompact_closedBall _ _).measure_lt_top.ne he' (ei.mono_set sub)
    exact (not_le.mpr hI) (h1.trans (setIntegral_mono_set ei en sub.eventuallySubset))
  obtain ⟨w, hw, hw'⟩ := he
  intro z hz
  have hdc := mem_closedBall.mp hw
  have hs : closedBall w (2*t) ⊆ closedBall c (3*t) :=
    closedBall_subset_ball' (by linarith) |>.trans ball_subset_closedBall
  have hs' : closedBall z (t/2) ⊆ closedBall w (2*t) := by
    apply closedBall_subset_closedBall'
    linarith [mem_closedBall.mp hz, dist_triangle z c w, dist_comm c w]
  have hwc := hh.mono hs
  have hi : IntegrableOn (fun y => ‖h y - h w‖ ^ 2) (closedBall w (2*t)) :=
    ((hwc.continuousOn.sub continuousOn_const).norm.pow 2).integrableOn_compact
      (isCompact_closedBall _ _)
  have h1 := (diskMeanSquare (hwc.mono hs') (h w)).trans
    (setIntegral_mono_set hi (Filter.Eventually.of_forall fun y => sq_nonneg _)
      hs'.eventuallySubset)
  have h2 := diskCoarse ha hwc hw'
  have h3 : (∫ y in closedBall w (2*t), (‖h y‖ - a) ^ 2) <
      volume.real (closedBall c (t/2)) * (a ^ 2 / 100000000) :=
    (setIntegral_mono_set ei en hs.eventuallySubset).trans_lt hI
  have h4 : volume.real (closedBall z (t/2)) = volume.real (closedBall c (t/2)) := by
    simp only [Measure.real_def, Complex.volume_closedBall]
  rw [h4] at h1
  rw [relArea w c ht] at h2
  have hp : 0 < volume.real (closedBall c (t/2)) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume c (by positivity : 0 < t/2)).ne'
      (isCompact_closedBall _ _).measure_lt_top.ne
  have hsq : ‖h z - h w‖ ^ 2 < a ^ 2 / 16 := by
    apply (mul_lt_mul_iff_right₀ hp).mp
    linarith [mul_pos hp (pow_pos ha 2)]
  have hsml : ‖h z - h w‖ < a/4 := by nlinarith
  linarith [norm_sub_norm_le (h w) (h z), norm_sub_rev (h w) (h z)]

private theorem phase_disk (v : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ p : ℂ, ‖p‖ = a ∧ ‖v - p‖ = |‖v‖ - a| := by
  by_cases h : v = 0
  · exact ⟨a, by simp [ha.le], by simp [h]⟩
  have hp := norm_pos_iff.mpr h
  refine ⟨(a / ‖v‖) • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hp.ne']
  · rw [show v - (a / ‖v‖) • v = (1 - a / ‖v‖) • v by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, show |1 - a / ‖v‖| * ‖v‖ = |1 - a / ‖v‖| * |‖v‖| by rw [abs_of_pos hp],
      ← abs_mul, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']

private theorem diskAligned {h : ℂ → ℂ} {c : ℂ} {r a : ℝ} (ha : 0 < a)
    (hh : DifferentiableOn ℂ h (closedBall c r))
    (hl : ∀ z ∈ closedBall c r, a/2 ≤ ‖h z‖) :
    ∃ p : ℂ, ‖p‖ = a ∧ (∫ z in closedBall c r, ‖h z - p‖ ^ 2) ≤
      74 * ∫ z in closedBall c r, (‖h z‖ - a) ^ 2 := by
  obtain ⟨p,hp,hd⟩ := phase_disk (h c) ha
  refine ⟨p, hp, ?_⟩
  have v (q : ℂ) : IntegrableOn (fun z => ‖h z - q‖ ^ 2) (closedBall c r) :=
    ((hh.continuousOn.sub continuousOn_const).norm.pow 2).integrableOn_compact
      (isCompact_closedBall _ _)
  have i : IntegrableOn (fun z => (‖h z‖ - a)^2) (closedBall c r) :=
    ((hh.continuousOn.norm.sub continuousOn_const).pow 2).integrableOn_compact
      (isCompact_closedBall _ _)
  have e (z : ℂ) : ‖h z - p‖ ^ 2 ≤ 8 * ‖h z - h c‖ ^ 2 + 2 * (‖h z‖ - a) ^ 2 := by
    have he : ‖h z - p‖ ≤ 2 * ‖h z - h c‖ + |‖h z‖ - a| := by
      have hc : |‖h c‖ - a| ≤ |‖h c‖ - ‖h z‖| + |‖h z‖ - a| := abs_sub_le _ _ _
      linarith [norm_sub_le_norm_sub_add_norm_sub (h z) (h c) p,
        abs_norm_sub_norm_le (h c) (h z), norm_sub_rev (h c) (h z)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) he 2, sq_abs (‖h z‖ - a),
      sq_nonneg (2 * ‖h z - h c‖ - |‖h z‖ - a|)]
  have hm := setIntegral_mono_on (v p) (((v (h c)).const_mul 8).add (i.const_mul 2))
    measurableSet_closedBall (fun z _ => e z)
  rw [integral_add' ((v (h c)).const_mul 8) (i.const_mul 2),
      integral_const_mul, integral_const_mul] at hm
  linarith [diskVariance ha hh hl]

/-- A holomorphic function with small modulus defect is close to one
constant phase. The bound is independent of the radius and target modulus. -/
theorem holomorphicRigidity {h : ℂ → ℂ} {c : ℂ} {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hh : DifferentiableOn ℂ h (closedBall c (3*t))) :
    ∃ p : ℂ, ‖p‖ = a ∧ (∫ z in closedBall c t, ‖h z - p‖ ^ 2) ≤
      4000000000 * ∫ z in closedBall c (3*t), (‖h z‖ - a) ^ 2 := by
  have hs : closedBall c t ⊆ closedBall c (3*t) :=
    closedBall_subset_closedBall (by linarith)
  have he : ContinuousOn (fun z => (‖h z‖ - a)^2) (closedBall c (3*t)) :=
    (hh.continuousOn.norm.sub continuousOn_const).pow 2
  have hle : (∫ z in closedBall c t, (‖h z‖ - a)^2) ≤
      ∫ z in closedBall c (3*t), (‖h z‖ - a)^2 :=
    setIntegral_mono_set (he.integrableOn_compact (isCompact_closedBall _ _))
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hs.eventuallySubset
  have hnon : 0 ≤ ∫ z in closedBall c t, (‖h z‖ - a)^2 :=
    integral_nonneg fun _ => sq_nonneg _
  by_cases hI : (∫ z in closedBall c (3*t), (‖h z‖ - a) ^ 2) <
      volume.real (closedBall c (t/2)) * (a ^ 2 / 100000000)
  · obtain ⟨p, hp, hq⟩ := diskAligned ha (hh.mono hs) (lower_disk ht ha hh hI)
    exact ⟨p, hp, by linarith⟩
  · refine ⟨(a : ℂ), by simp [ha.le], ?_⟩
    have hf : ContinuousOn (fun z => ‖h z - (a : ℂ)‖ ^ 2) (closedBall c t) :=
      ((hh.mono hs).continuousOn.sub continuousOn_const).norm.pow 2
    have hq := diskBound (b := 8*a^2) (k := 2) hf (he.mono hs)
      (differentiableOn_const (0:ℂ)) rfl (fun z _ => by
        have hd : ‖h z - (a : ℂ)‖ ≤ ‖h z‖ + a := by
          simpa [abs_of_pos ha] using norm_sub_le (h z) (a : ℂ)
        simp only [Complex.zero_re]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hd 2, sq_nonneg (‖h z‖ - 3*a)])
    have har : volume.real (closedBall c t) = 4 * volume.real (closedBall c (t/2)) := by
      simp only [Measure.real_def, Complex.volume_closedBall, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal
          (by positivity : 0 ≤ t/2)]
      ring
    rw [har] at hq
    linarith

private theorem sum_control {f g u : ℂ → ℝ} {K : Set ℂ}
    (hf : IntegrableOn f K) (hg : IntegrableOn g K)
    (ho : ∀ z, 0 ≤ u z) (hb : ∀ z, u z ≤ 2 * f z + 2 * g z) :
    (∫ z in K, u z) ≤ 2 * (∫ z in K, f z) + 2 * ∫ z in K, g z := by
  have hm := integral_mono_of_nonneg (Filter.Eventually.of_forall ho)
    ((hf.const_mul 2).add (hg.const_mul 2)) (Filter.Eventually.of_forall hb)
  rw [integral_add' (hf.const_mul 2) (hg.const_mul 2), integral_const_mul, integral_const_mul] at hm
  exact hm

/-- Transfer holomorphic rigidity to a field with an L² correction. -/
theorem localRigidity {h p q : ℂ → ℂ} {c : ℂ} {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hh : DifferentiableOn ℂ h (closedBall c (3*t)))
    (hp : IntegrableOn (fun z => (‖p z‖ - a)^2) (ball c (4*t)))
    (hu : IntegrableOn (fun z => ‖p z - h z‖ ^ 2) (closedBall c (3*t)))
    (hq : (∫ z in closedBall c (3*t), ‖p z - h z‖ ^ 2) ≤ ∫ z in ball c (4*t), ‖q z‖ ^ 2) :
    ∃ p₀ : ℂ, ‖p₀‖ = a ∧ (∫ z in ball c t, ‖p z - p₀‖ ^ 2) ≤
      20000000000 * ((∫ z in ball c (4*t), (‖p z‖ - a) ^ 2) +
        ∫ z in ball c (4*t), ‖q z‖ ^ 2) := by
  have h3 : closedBall c (3*t) ⊆ ball c (4*t) := closedBall_subset_ball (by linarith)
  have h1 : closedBall c t ⊆ closedBall c (3*t) := closedBall_subset_closedBall (by linarith)
  obtain ⟨p₀, h0, hb⟩ := holomorphicRigidity ht ha hh
  refine ⟨p₀, h0, ?_⟩
  have hl : (∫ z in closedBall c (3*t), (‖h z‖ - a)^2) ≤
      2 * (∫ z in closedBall c (3*t), (‖p z‖ - a)^2) +
      2 * ∫ z in closedBall c (3*t), ‖p z - h z‖^2 :=
    sum_control (hp.mono_set h3) hu (fun _ => sq_nonneg _) (fun z => by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (p z) (h z)) 2
      rw [sq_abs] at hsq
      nlinarith [sq_nonneg (2 * ‖p z‖ - a - ‖h z‖)])
  have hi : IntegrableOn (fun z => ‖h z - p₀‖ ^ 2) (closedBall c t) :=
    (((hh.mono h1).continuousOn.sub continuousOn_const).norm.pow 2).integrableOn_compact
      (isCompact_closedBall _ _)
  have hr : (∫ z in ball c t, ‖p z - p₀‖ ^ 2) ≤
      2 * (∫ z in ball c t, ‖p z - h z‖ ^ 2) + 2 * ∫ z in ball c t, ‖h z - p₀‖ ^ 2 :=
    sum_control (hu.mono_set (ball_subset_closedBall.trans h1))
      (hi.mono_set ball_subset_closedBall) (fun _ => sq_nonneg _) (fun z => by
        have hsq := pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le_norm_sub_add_norm_sub (p z) (h z) p₀) 2
        nlinarith [sq_nonneg (‖p z - h z‖ - ‖h z - p₀‖)])
  have e0 : 0 ≤ ∫ z in ball c (4*t), (‖p z‖ - a)^2 := integral_nonneg fun _ => sq_nonneg _
  have u0 : 0 ≤ ∫ z in closedBall c (3*t), ‖p z - h z‖^2 := integral_nonneg fun _ => sq_nonneg _
  have he3 := setIntegral_mono_set hp (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    h3.eventuallySubset
  have hu1 := setIntegral_mono_set hu (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (ball_subset_closedBall.trans h1).eventuallySubset
  have hi1 := setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ball_subset_closedBall.eventuallySubset
  linarith

open Filter Topology

private theorem meanError {V : Set ℂ} {g f : ℂ → ℂ} {z : ℂ} {r ε : ℝ}
    (hr : 0 < r) (hs : closedBall z r ⊆ V) (hf : IntegrableOn f V)
    (hg : DifferentiableOn ℂ g V) (hi : Integrable g volume)
    (he : (∫ y in V, ‖g y - f y‖) < ε * volume.real (closedBall (0 : ℂ) r)) :
    dist ((volume.real (closedBall (0 : ℂ) r))⁻¹ • ∫ y in closedBall z r, f y) (g z) < ε := by
  let v := volume.real (closedBall (0 : ℂ) r)
  have hv : 0 < v := ENNReal.toReal_pos (measure_closedBall_pos volume 0 hr).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne
  have eq : volume.real (closedBall z r) = v := by
    simp only [v, Measure.real_def, Complex.volume_closedBall]
  have hm := integral_closedBall_holomorphic (hg.mono hs)
  rw [eq] at hm
  rw [dist_comm, dist_eq_norm]
  change ‖g z - v⁻¹ • ∫ y in closedBall z r, f y‖ < ε
  apply (mul_lt_mul_iff_left₀ hv).mp
  rw [mul_comm _ v, ← norm_smul_of_nonneg hv.le, smul_sub,
    smul_inv_smul₀ hv.ne', ← hm, ← integral_sub hi.integrableOn (hf.mono_set hs)]
  exact (norm_integral_le_integral_norm _).trans_lt
    ((setIntegral_mono_set (hi.integrableOn.sub hf).norm (Eventually.of_forall fun _ =>
      norm_nonneg _) hs.eventuallySubset).trans_lt he)

/-- A weak solution has a holomorphic representative on each strictly smaller closed disk. -/
theorem weakHolomorphic.on_closedBall {c : ℂ} {R r : ℝ} {f : ℂ → ℂ}
    (hw : weakHolomorphic f (ball c R)) (hf : IntegrableOn f (ball c R)) (hr : r < R) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (closedBall c r) ∧
      h =ᵐ[volume.restrict (closedBall c r)] f := by
  let t := (R - r) / 4
  have ht : 0 < t := by unfold t; linarith
  let V := closedBall c (r + 2*t)
  let U := ball c (r+t)
  let K := closedBall c r
  have hVU : V ⊆ ball c R := closedBall_subset_ball (by unfold t; linarith)
  have hV (z : ℂ) (hz : z ∈ V) : closedBall z t ⊆ ball c R := by
    apply closedBall_subset_ball'
    have hz' := mem_closedBall.mp hz
    unfold t at *
    linarith
  have hU (z : ℂ) (hz : z ∈ U) : closedBall z t ⊆ V := by
    apply closedBall_subset_closedBall'
    linarith [mem_ball.mp hz]
  have hKU : K ⊆ U := closedBall_subset_ball (by linarith)
  have hKV : K ⊆ V := closedBall_subset_closedBall (by linarith)
  let v := volume.real (closedBall (0 : ℂ) t)
  have hv : 0 < v := ENNReal.toReal_pos (measure_closedBall_pos volume 0 ht).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne
  let H := fun z => v⁻¹ • ∫ y in closedBall z t, f y
  have approx (ε : ℝ) : ∃ g : ℂ → ℂ, 0 < ε → DifferentiableOn ℂ g V ∧ Integrable g volume ∧
      (∫ y in V, ‖g y - f y‖) < ε * v := by
    by_cases he : 0 < ε
    · obtain ⟨g, hg⟩ := hw.approxL1On hf ht hV (mul_pos he hv)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun e => False.elim (he e)⟩
  choose g hg using approx
  have he (ε : ℝ) (hε : 0 < ε) (z : ℂ) (hz : z ∈ U) : dist (H z) (g ε z) < ε :=
    meanError ht (hU z hz) (hf.mono_set hVU)
      (hg ε hε).1 (hg ε hε).2.1 (hg ε hε).2.2
  have hu : TendstoUniformlyOn g H (𝓝[>] (0 : ℝ)) U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with η hη hη'
    exact fun z hz => (he η hη z hz).trans hη'
  have hu' : DifferentiableOn ℂ H U := by
    apply hu.tendstoLocallyUniformlyOn.differentiableOn _ isOpen_ball
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (hg η hη).1.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  refine ⟨H, hu'.mono hKU, ?_⟩
  have hK : IsCompact K := isCompact_closedBall _ _
  have hi : IntegrableOn H K := (hu'.mono hKU).continuousOn.integrableOn_compact hK
  have hi' : IntegrableOn (fun z => ‖H z - f z‖) K :=
    (hi.sub (hf.mono_set (hKV.trans hVU))).norm
  have hzero : (∫ z in K, ‖H z - f z‖) = 0 := by
    apply le_antisymm _ (integral_nonneg fun _ => norm_nonneg _)
    by_contra! hpos
    let ε := (∫ z in K, ‖H z - f z‖) / (volume.real K + v)
    have hε : 0 < ε := by unfold ε; positivity
    obtain ⟨_, hgin, hge⟩ := hg ε hε
    have hgi : IntegrableOn (fun z => ‖g ε z - f z‖) V :=
      (hgin.integrableOn.sub (hf.mono_set hVU)).norm
    have hc : IntegrableOn (fun _ => ε) K := integrableOn_const hK.measure_lt_top.ne
    have hl : (∫ z in K, ‖H z - f z‖) ≤ ∫ z in K, ε + ‖g ε z - f z‖ := by
      apply setIntegral_mono_on hi' (hc.add (hgi.mono_set hKV)) hK.measurableSet
      intro z hz
      have hh := he ε hε z (hKU hz)
      rw [dist_eq_norm] at hh
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hh.le le_rfl)
    rw [integral_add hc (hgi.mono_set hKV), setIntegral_const, smul_eq_mul] at hl
    have hm := (setIntegral_mono_set hgi (Eventually.of_forall fun _ => norm_nonneg _)
      hKV.eventuallySubset).trans_lt hge
    have hh : ε * (volume.real K + v) = ∫ z in K, ‖H z - f z‖ :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hi').mp hzero
  filter_upwards [ha] with z hz
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Weyl's lemma for the complex derivative on an open disk. -/
theorem weakHolomorphic.weyl {c : ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hw : weakHolomorphic f (ball c R)) (hf : IntegrableOn f (ball c R)) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c R) ∧
      h =ᵐ[volume.restrict (ball c R)] f := by
  classical
  let J := {q : ℚ // (q:ℝ) < R}
  let V := fun j : J => ball c (j.val:ℝ)
  have op (j : J) : IsOpen (V j) := isOpen_ball
  have cover : ball c R = ⋃ j, V j := by
    ext z
    rw [mem_iUnion, mem_ball]
    constructor
    · intro hz
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hz
      exact ⟨⟨q,hq'⟩, mem_ball.mpr hq⟩
    · rintro ⟨j,hj⟩
      exact (mem_ball.mp hj).trans j.property
  have part (j : J) : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (V j) ∧
      g =ᵐ[volume.restrict (V j)] f := by
    obtain ⟨g, hg, he⟩ := hw.on_closedBall hf j.property
    exact ⟨g, hg.mono ball_subset_closedBall,
      ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall he⟩
  choose g hg he using part
  let H := fun z => if hz : ∃ j, z ∈ V j then g hz.choose z else 0
  have compat (j : J) : EqOn H (g j) (V j) := by
    intro z hz
    have h : ∃ i, z ∈ V i := ⟨j,hz⟩
    dsimp only [H]
    rw [dite_eq_left h]
    have a : g h.choose =ᵐ[volume.restrict (V h.choose ∩ V j)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (he _)
    have b : g j =ᵐ[volume.restrict (V h.choose ∩ V j)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (he _)
    exact Measure.eqOn_open_of_ae_eq (a.trans b.symm) ((op _).inter (op _))
      ((hg _).continuousOn.mono inter_subset_left) ((hg _).continuousOn.mono inter_subset_right)
      ⟨h.choose_spec, hz⟩
  refine ⟨H, ?_, ?_⟩
  · intro z hz
    rw [cover, mem_iUnion] at hz
    obtain ⟨j,hj⟩ := hz
    exact (((hg j).congr (fun _ hy => compat j hy)).differentiableAt
      ((op j).mem_nhds hj)).differentiableWithinAt
  · rw [cover]
    apply (ae_restrict_iUnion_iff _ _).mpr
    intro j
    filter_upwards [ae_restrict_mem (op j).measurableSet, he j] with z hz h
    exact (compat j hz).trans h

private theorem test_memLp {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    MemLp (dbar ψ) 2 volume := by
  have hd (v : ℂ) : MemLp (fun z => fderiv ℝ ψ z v) 2 volume :=
    ((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  unfold dbar
  simp only [div_eq_mul_inv]
  exact ((hd 1).add ((hd I).const_mul I)).mul_const _

private theorem weakCorrection {p q : ℂ → ℂ} {D : Set ℂ} (hD : MeasurableSet D)
    (hp : MemLp p 2 (volume.restrict D)) (hq : MemLp q 2 (volume.restrict D))
    (hw : ∀ ψ : ℂ → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
      (∫ z in D, p z * dbar ψ z) = ∫ z in D, q z * dz ψ z) :
    ∃ u : ℂ → ℂ, MemLp u 2 volume ∧
      (∫ z, ‖u z‖ ^ 2) ≤ (∫ z in D, ‖q z‖ ^ 2) ∧
      weakHolomorphic (fun z => D.indicator p z - u z) D := by
  have hP := (memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr hp
  have hQ := (memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr hq
  obtain ⟨u, hu, hb, hu'⟩ := beurling hQ
  refine ⟨u, hu, ?_, ?_⟩
  · refine hb.trans_eq ?_
    rw [← integral_indicator hD]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by by_cases h : z ∈ D <;> simp [h]
  · intro ψ hψ hc hs
    have ht := test_memLp hψ hc
    have hi : Integrable (fun z => D.indicator p z * dbar ψ z) volume := hP.integrable_mul ht
    have hui : Integrable (fun z => u z * dbar ψ z) volume := hu.integrable_mul ht
    simp only [sub_mul]
    rw [integral_sub hi hui, hu' ψ hψ hc]
    have he (g k : ℂ → ℂ) : (∫ z, D.indicator g z * k z) = ∫ z in D, g z * k z := by
      rw [← integral_indicator hD]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by by_cases h : z ∈ D <;> simp [h]
    rw [he, he, hw ψ hψ hc hs, sub_self]

/-- Local rigidity for a weakly closed complex one-form on a disk. -/
theorem GN3 {p q : ℂ → ℂ} {c : ℂ} {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hp : MemLp p 2 (volume.restrict (ball c (4*t))))
    (hq : MemLp q 2 (volume.restrict (ball c (4*t))))
    (hw : ∀ ψ : ℂ → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball c (4*t) →
      (∫ z in ball c (4*t), p z * dbar ψ z) = ∫ z in ball c (4*t), q z * dz ψ z) :
    ∃ p₀ : ℂ, ‖p₀‖ = a ∧ (∫ z in ball c t, ‖p z - p₀‖ ^ 2) ≤
      20000000000 * ((∫ z in ball c (4*t), (‖p z‖ - a) ^ 2) +
        ∫ z in ball c (4*t), ‖q z‖ ^ 2) := by
  let D := ball c (4*t)
  let K := closedBall c (3*t)
  have hD : MeasurableSet D := measurableSet_ball
  have hKD : K ⊆ D := closedBall_subset_ball (by linarith)
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨u,hu,hb,hh⟩ := weakCorrection hD hp hq hw
  have hP := (memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr hp
  have hi : IntegrableOn (fun z => D.indicator p z - u z) D :=
    ((hP.sub hu).mono_measure (Measure.restrict_le_self (s := D))).integrable (by norm_num)
  obtain ⟨h,hol,he⟩ := hh.on_closedBall hi (show 3*t < 4*t by linarith)
  have hiu := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have heq : (fun z => ‖p z - h z‖ ^ 2) =ᵐ[volume.restrict K] fun z => ‖u z‖ ^ 2 := by
    filter_upwards [he, ae_restrict_mem (show MeasurableSet K from measurableSet_closedBall)]
      with z hz hzk
    rw [hz, indicator_of_mem (hKD hzk), sub_sub_cancel]
  have hpa : MemLp (fun z => ‖p z‖ - a) 2 (volume.restrict D) :=
    hp.norm.sub (memLp_const a)
  refine localRigidity ht ha hol ((memLp_two_iff_integrable_sq hpa.aestronglyMeasurable).mp hpa)
    (hiu.integrableOn.congr heq.symm) ?_
  rw [integral_congr_ae heq]
  exact (setIntegral_le_integral hiu (Eventually.of_forall fun _ => sq_nonneg _)).trans hb

/-- Freezing the conformal factor on a disk costs at most a constant times
the fourth power of its radius. -/
theorem GN3_scaled {p q : ℂ → ℂ} {c : ℂ} {t : ℝ} (ht : 0 < t) (hc : ‖c‖ + 4*t ≤ 1)
    (hp : MemLp p 2 (volume.restrict (ball c (4*t))))
    (hq : MemLp q 2 (volume.restrict (ball c (4*t))))
    (hw : ∀ ψ : ℂ → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball c (4*t) →
      (∫ z in ball c (4*t), p z * dbar ψ z) = ∫ z in ball c (4*t), q z * dz ψ z) :
    ∃ p₀ : ℂ, ‖p₀‖ = lam c ∧ (∫ z in ball c t, ‖p z - p₀‖ ^ 2) ≤
      1000000000000000 * ((∫ z in ball c (4*t), (‖p z‖ - lam z) ^ 2 + ‖q z‖ ^ 2) +
        t ^ 4) := by
  obtain ⟨p₀, h0, he⟩ := GN3 ht (lam_pos c) hp hq hw
  refine ⟨p₀, h0, ?_⟩
  let D := ball c (4*t)
  have hD : volume D < ⊤ := measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict D) := ⟨by rw [Measure.restrict_apply_univ]; exact hD⟩
  have hl : Continuous lam := by
    unfold lam
    exact continuous_const.div (continuous_const.add (continuous_norm.pow 2))
      (fun z => by change (1:ℝ) + ‖z‖ ^ 2 ≠ 0; positivity)
  have hlp : MemLp lam 2 (volume.restrict D) := by
    apply MemLp.of_bound hl.aestronglyMeasurable 2
    exact Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (lam_pos z).le]
      exact lam_le_two z
  have hip : IntegrableOn (fun z => (‖p z‖ - lam z)^2) D :=
    (memLp_two_iff_integrable_sq (hp.norm.sub hlp).aestronglyMeasurable).mp (hp.norm.sub hlp)
  have hiq : IntegrableOn (fun z => ‖q z‖ ^ 2) D :=
    (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq
  have hik : IntegrableOn (fun _ => 512*t^2) D := integrableOn_const hD.ne
  have hi : IntegrableOn (fun z => (‖p z‖ - lam c)^2) D :=
    (memLp_two_iff_integrable_sq (hp.norm.sub (memLp_const (lam c))).aestronglyMeasurable).mp
      (hp.norm.sub (memLp_const (lam c)))
  have hf : (∫ z in D, (‖p z‖ - lam c)^2) ≤
      ∫ z in D, 2 * (‖p z‖ - lam z)^2 + 512*t^2 := by
    apply setIntegral_mono_on hi ((hip.const_mul 2).add hik) measurableSet_ball
    intro z hz
    have hz' : ‖z - c‖ < 4*t := by simpa [D, mem_ball, dist_eq_norm] using hz
    have hz1 : ‖z‖ ≤ 1 := by linarith [norm_le_norm_sub_add z c]
    have hs : |lam z - lam c| ≤ 16*t :=
      (lam_sub_le hz1 (by linarith)).trans (by linarith)
    have hs' := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at hs'
    change (‖p z‖ - lam c)^2 ≤ 2 * (‖p z‖ - lam z)^2 + 512*t^2
    nlinarith [sq_nonneg (‖p z‖ - 2*lam z + lam c)]
  rw [integral_add (hip.const_mul 2) hik, integral_const_mul, setIntegral_const, smul_eq_mul] at hf
  have hm : volume.real D ≤ 64*t^2 := by
    rw [Measure.real_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 4*t), ENNReal.coe_toReal]
    change (4*t)^2 * Real.pi ≤ _
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg t)]
  have hep : 0 ≤ ∫ z in D, (‖p z‖ - lam z)^2 := integral_nonneg fun _ => sq_nonneg _
  have heq : 0 ≤ ∫ z in D, ‖q z‖^2 := integral_nonneg fun _ => sq_nonneg _
  rw [integral_add hip hiq]
  change (∫ z in ball c t, ‖p z - p₀‖ ^ 2) ≤
    20000000000 * ((∫ z in D, (‖p z‖ - lam c) ^ 2) + ∫ z in D, ‖q z‖ ^ 2) at he
  linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg t), pow_nonneg ht.le 4]

private theorem dbar_integral_zero {D : Set ℂ} (hD : MeasurableSet D)
    {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) (ht : tsupport ψ ⊆ D) :
    (∫ z in D, dbar ψ z) = 0 := by
  have hi (v : ℂ) : Integrable (fun z => fderiv ℝ ψ z v) volume :=
    ((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have hz (v : ℂ) : (∫ z, fderiv ℝ ψ z v) = 0 := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : ℂ => (1:ℂ)) (g := ψ) (v := v)
      (by simp) (by simpa using hi v)
      (by simpa using hψ.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
      (fun _ _ => differentiableAt_const _) (fun z _ => hψ.differentiable (by norm_num) z)
    simpa using h
  have hs : D.indicator (dbar ψ) = dbar ψ := by
    ext1 z
    by_cases h : z ∈ D
    · exact indicator_of_mem h _
    · have hd : fderiv ℝ ψ z = 0 := image_eq_zero_of_notMem_tsupport
        (fun hm => h (ht (tsupport_fderiv_subset ℝ hm)))
      simp [h, dbar, hd]
  rw [← integral_indicator hD, hs]
  unfold dbar
  simp only [div_eq_mul_inv]
  rw [integral_mul_const, integral_add (hi 1) ((hi I).const_mul I), integral_const_mul, hz, hz]
  simp

/-- Linearizing the sixth power preserves the weak differential identity
when tested inside the original domain. -/
theorem linearClosed {p q : ℂ → ℂ} {D : Set ℂ} (hD : MeasurableSet D) (hf : volume D ≠ ⊤)
    (hp : MemLp p 2 (volume.restrict D)) (hq : MemLp q 2 (volume.restrict D))
    (hw : ∀ ψ : ℂ → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
      (∫ z in D, p z * dbar ψ z) = ∫ z in D, q z * dz ψ z) (a : ℂ) :
    let A := D.indicator (fun z => 6*a^5*p z - 5*a^6)
    let B := D.indicator (fun z => 6*a^5*q z)
    MemLp A 2 volume ∧ MemLp B 2 volume ∧
      ∀ ψ : ℂ → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
        (∫ z, A z * dbar ψ z) = ∫ z, B z * dz ψ z := by
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hf.lt_top⟩
  refine ⟨(memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr
    ((hp.const_mul (6*a^5)).sub (memLp_const (5*a^6))),
    (memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr (hq.const_mul (6*a^5)), ?_⟩
  intro ψ hψ hc ht
  have hi : MemLp (dbar ψ) 2 (volume.restrict D) :=
    (test_memLp hψ hc).mono_measure Measure.restrict_le_self
  have hip : IntegrableOn (fun z => p z * dbar ψ z) D := hp.integrable_mul hi
  have hid : IntegrableOn (dbar ψ) D := hi.integrable (by norm_num)
  have he (g k : ℂ → ℂ) : (∫ z, D.indicator g z * k z) = ∫ z in D, g z * k z := by
    rw [← integral_indicator hD]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by by_cases h : z ∈ D <;> simp [h]
  rw [he, he]
  simp only [sub_mul, mul_assoc (6*a^5)]
  rw [integral_sub (hip.const_mul (6*a^5)) (hid.const_mul (5*a^6)),
    integral_const_mul, integral_const_mul, integral_const_mul, dbar_integral_zero hD hψ hc ht,
    hw ψ hψ hc ht, mul_zero, sub_zero]

open scoped NNReal

private theorem lipQuotientBound {f g : ℂ → ℂ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (v : ℂ) {S : Set ℂ} (hs : tsupport f ⊆ S ∨ tsupport g ⊆ S)
    {t : ℝ} (ht : t ∈ Ioc 0 1) (z : ℂ) :
    ‖(t⁻¹ • (f (z + t • v) - f z)) * g z‖ ≤
      (cthickening ‖v‖ S).indicator (fun z => ((K : ℝ) * ‖v‖) * ‖g z‖) z := by
  let T := cthickening ‖v‖ S
  have hp : 0 < t := ht.1
  by_cases hz : z ∈ T
  · rw [indicator_of_mem hz, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h := hf.norm_sub_le (z + t • v) z
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hp] at h
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ t⁻¹ * (K * (t * ‖v‖)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp
  · have ho : z ∉ S := fun h => hz (self_subset_cthickening _ h)
    rw [indicator_of_notMem hz]
    rcases hs with hs | hs
    · have h0 : f z = 0 := image_eq_zero_of_notMem_tsupport (fun h => ho (hs h))
      have h1 : f (z + t • v) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro h
        apply hz
        apply mem_cthickening_of_dist_le _ _ _ _ (hs h)
        simp only [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos hp]
        exact mul_le_of_le_one_left (norm_nonneg v) ht.2
      rw [h0, h1]
      simp
    · have h0 : g z = 0 := image_eq_zero_of_notMem_tsupport (fun h => ho (hs h))
      simp [h0]

private theorem lipQuotient {f g : ℂ → ℂ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hg : Continuous g) (v : ℂ) {S : Set ℂ} (hS : IsCompact S)
    (hs : tsupport f ⊆ S ∨ tsupport g ⊆ S) :
    Tendsto (fun t : ℝ => ∫ z, (t⁻¹ • (f (z + t • v) - f z)) * g z) (𝓝[>] 0)
      (𝓝 (∫ z, fderiv ℝ f z v * g z)) := by
  let T := cthickening ‖v‖ S
  have hT : IsCompact T := hS.cthickening
  apply tendsto_integral_filter_of_dominated_convergence
    (T.indicator fun z => ((K : ℝ) * ‖v‖) * ‖g z‖)
  · filter_upwards with t
    have hf' := hf.continuous
    have hc : Continuous (fun z => (t⁻¹ • (f (z + t • v) - f z)) * g z) := by fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    exact Eventually.of_forall (lipQuotientBound hf v hs ht)
  · rw [integrable_indicator_iff hT.measurableSet]
    exact ContinuousOn.integrableOn_compact hT (by fun_prop)
  · filter_upwards [hf.ae_differentiableAt (μ := volume)] with z hz
    exact (hz.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.mul tendsto_const_nhds

private theorem lipParts {f g : ℂ → ℂ} {L M : ℝ≥0} (hf : LipschitzWith L f)
    (hg : LipschitzWith M g) (hc : HasCompactSupport g) (v : ℂ) :
    (∫ z, fderiv ℝ f z v * g z) = ∫ z, fderiv ℝ g z (-v) * f z := by
  have h1 := lipQuotient hf hg.continuous v (S := tsupport g) hc (.inr Subset.rfl)
  have h2 := lipQuotient hg hf.continuous (-v) (S := tsupport g) hc (.inl Subset.rfl)
  have eq (t : ℝ) : (∫ z, (t⁻¹ • (f (z + t • v) - f z)) * g z) =
      ∫ z, (t⁻¹ • (g (z + t • (-v)) - g z)) * f z := by
    have et : (∫ z, f (z + t • v) * g z) = ∫ z, f z * g (z + t • (-v)) := by
      rw [← integral_add_right_eq_self _ (t • (-v))]
      simp
    have ia : Integrable (fun z => f (z + t • v) * g z) volume :=
      ((hf.continuous.comp (continuous_add_const _)).mul hg.continuous).integrable_of_hasCompactSupport
        hc.mul_left
    have ib : Integrable (fun z => f z * g (z + t • (-v))) volume :=
      (hf.continuous.mul (hg.continuous.comp (continuous_add_const _))).integrable_of_hasCompactSupport
        (hc.comp_homeomorph (Homeomorph.addRight (t • (-v)))).mul_left
    have ic : Integrable (fun z => f z * g z) volume :=
      (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
    simp only [smul_mul_assoc, integral_smul]
    congr 1
    conv_rhs => enter [2, z]; rw [mul_comm]
    simp only [sub_mul, mul_sub]
    rw [integral_sub ia ic, integral_sub ib ic, et]
  simp_rw [eq] at h1
  exact tendsto_nhds_unique h1 h2

private theorem lipMixed {f ψ : ℂ → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) (u v : ℂ) :
    (∫ z, fderiv ℝ f z u * fderiv ℝ ψ z v) = ∫ z, fderiv ℝ f z v * fderiv ℝ ψ z u := by
  have hp (w : ℂ) : ∃ C, LipschitzWith C (fun z => fderiv ℝ ψ z w) :=
    ContDiff.lipschitzWith_of_hasCompactSupport (hc.fderiv_apply ℝ w)
      ((hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const) (by norm_num)
  obtain ⟨A,hA⟩ := hp u
  obtain ⟨B,hB⟩ := hp v
  rw [lipParts hf hB (hc.fderiv_apply ℝ v) u, lipParts hf hA (hc.fderiv_apply ℝ u) v]
  apply integral_congr_ae
  filter_upwards with z
  have hd := (hψ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z
  rw [fderiv_clm_apply hd (differentiableAt_const v),
      fderiv_clm_apply hd (differentiableAt_const u)]
  simp [(hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v]

private theorem mixedIntegrable {f ψ : ℂ → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) (u v : ℂ) :
    Integrable (fun z => fderiv ℝ f z u * fderiv ℝ ψ z v) volume := by
  have hi : Integrable (fun z => fderiv ℝ ψ z v) volume :=
    ((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  apply (hi.norm.const_mul ((L:ℝ) * ‖u‖)).mono'
  · exact (measurable_fderiv_apply_const ℝ f u).aestronglyMeasurable.mul hi.aestronglyMeasurable
  · filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (((fderiv ℝ f z).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))) (norm_nonneg _)

private theorem lipComplex {f ψ : ℂ → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    (∫ z, dz f z * dbar ψ z - dbar f z * dz ψ z) = 0 := by
  have he (z : ℂ) : dz f z * dbar ψ z - dbar f z * dz ψ z =
      (I/2) * (fderiv ℝ f z 1 * fderiv ℝ ψ z I - fderiv ℝ f z I * fderiv ℝ ψ z 1) := by
    unfold dz dbar
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_sub (mixedIntegrable hf hψ hc 1 I)
    (mixedIntegrable hf hψ hc I 1), lipMixed hf hψ hc 1 I, sub_self, mul_zero]

private theorem testPairLp {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    MemLp (dz ψ) 2 volume ∧ MemLp (dbar ψ) 2 volume := by
  have hd (v : ℂ) : MemLp (fun z => fderiv ℝ ψ z v) 2 volume :=
    ((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  unfold dbar dz
  simp only [div_eq_mul_inv]
  exact ⟨((hd 1).sub ((hd I).const_mul I)).mul_const _,
    ((hd 1).add ((hd I).const_mul I)).mul_const _⟩

/-- For a Lipschitz chart, the weak identity for mixed derivatives follows from
difference quotients after extending the chart off the test domain. -/
theorem weak_of_lipschitz {Φ p b : ℂ → ℂ} {U : Set ℂ} {K : ℝ≥0} (hU : IsOpen U)
    (hl : LipschitzOnWith K Φ U) (hp : MemLp p 2 (volume.restrict U))
    (hb : MemLp b 2 (volume.restrict U))
    (hd : ∀ᵐ z ∂volume.restrict U, DifferentiableAt ℝ Φ z ∧ p z = dz Φ z ∧ b z = dbar Φ z) :
    ∀ ψ : ℂ → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ z in U, p z * dbar ψ z) = ∫ z in U, b z * dz ψ z := by
  intro ψ hψ hc ht
  obtain ⟨f, hf, he⟩ := hl.extend_finite_dimension
  obtain ⟨h1,h2⟩ := testPairLp hψ hc
  have hi : IntegrableOn (fun z => p z * dbar ψ z) U :=
    hp.integrable_mul (h2.mono_measure Measure.restrict_le_self)
  have hj : IntegrableOn (fun z => b z * dz ψ z) U :=
    hb.integrable_mul (h1.mono_measure Measure.restrict_le_self)
  rw [← sub_eq_zero, ← integral_sub hi hj]
  calc
    _ = ∫ z in U, dz f z * dbar ψ z - dbar f z * dz ψ z := by
      apply integral_congr_ae
      filter_upwards [hd, ae_restrict_mem hU.measurableSet] with z hz hu
      have he' : Φ =ᶠ[𝓝 z] f := eventually_of_mem (hU.mem_nhds hu) fun _ hy => he hy
      rw [hz.2.1, hz.2.2]
      unfold dz dbar
      rw [he'.fderiv_eq]
    _ = ∫ z, dz f z * dbar ψ z - dbar f z * dz ψ z := by
      rw [← integral_indicator hU.measurableSet]
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ U
      · exact indicator_of_mem hz _
      · have h0 : fderiv ℝ ψ z = 0 := image_eq_zero_of_notMem_tsupport
          (fun hm => hz (ht (tsupport_fderiv_subset ℝ hm)))
        simp [hz, dz, dbar, h0]
    _ = 0 := lipComplex hf hψ hc

open scoped Pointwise

private def stepSize (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

private theorem stepSize_lim : Tendsto stepSize atTop (𝓝[>] (0:ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n => show 0 < stepSize n by unfold stepSize; positivity⟩

/-- Steinhaus gives arbitrarily small returns in a fixed direction at almost
every point of a measurable set. -/
private theorem ae_returns {S : Set ℂ} (hs : MeasurableSet S) (v : ℂ) :
    ∀ᵐ z : ℂ, z ∈ S → ∃ᶠ n in atTop, z + stepSize n • v ∈ S := by
  let R := fun N : ℕ => ⋃ n : ℕ, ⋃ _ : N ≤ n, (fun z => z + stepSize n • v) ⁻¹' S
  have hR (N : ℕ) : MeasurableSet (R N) := by
    apply MeasurableSet.iUnion
    intro n
    apply MeasurableSet.iUnion
    exact fun _ => hs.preimage (measurable_id.add_const _)
  have hret (N : ℕ) : ∀ᵐ z : ℂ, z ∈ S → z ∈ R N := by
    let B := S \ R N
    have hm : volume B = 0 := by
      by_contra hn
      have hsub := Measure.sub_mem_nhds_zero_of_addHaar_pos volume B (hs.diff (hR N)) (pos_of_ne_zero hn)
      have ht : Tendsto (fun n => stepSize n • v) atTop (𝓝 (0:ℂ)) := by
        simpa using (stepSize_lim.mono_right nhdsWithin_le_nhds).smul
          (tendsto_const_nhds (x := v))
      obtain ⟨n, ⟨x,hx,y,hy,hxy⟩, hn'⟩ := ((ht.eventually hsub).and (eventually_ge_atTop N)).exists
      apply hy.2
      exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn', show y + stepSize n • v ∈ S by
        rw [← hxy, add_sub_cancel]; exact hx.1⟩⟩
    rw [ae_iff]
    simp only [not_imp]
    exact hm
  filter_upwards [ae_all_iff.mpr hret] with z hz h
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hz N h)
  obtain ⟨hle, hmem⟩ := mem_iUnion.mp hn
  exact ⟨n, hle, hmem⟩

private theorem ae_equal_dir {S : Set ℂ} (hs : MeasurableSet S) (v : ℂ)
    {f g : ℂ → ℂ} (hfg : EqOn f g S) :
    ∀ᵐ z : ℂ, z ∈ S → DifferentiableAt ℝ f z → DifferentiableAt ℝ g z →
      fderiv ℝ f z v = fderiv ℝ g z v := by
  filter_upwards [ae_returns hs v] with z hz hz' hf hg
  apply tendsto_nhds_unique_of_frequently_eq
    ((hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.comp stepSize_lim)
    ((hg.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.comp stepSize_lim)
  apply (hz hz').mono
  intro n hn
  simp only [Function.comp_apply, hfg hz', hfg hn]

private theorem propagateLip {U : Set ℂ} (hcv : Convex ℝ U) {f : ℂ → ℂ} {K : ℝ≥0}
    (hl : ∀ z ∈ U, ∀ᶠ y in 𝓝 z, dist (f y) (f z) ≤ K * dist y z) :
    LipschitzOnWith K f U := by
  have hf (z : ℂ) (hz : z ∈ U) : ContinuousAt f z := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (hl z hz)
    have hc : Continuous (fun y => (K : ℝ) * dist y z) := by fun_prop
    simpa only [dist_self, mul_zero] using hc.tendsto z
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy x hx
  let γ := fun t : ℝ => x + t • (y - x)
  have hg : Continuous γ := by unfold γ; fun_prop
  have hgu : MapsTo γ (Icc 0 1) U := fun _ h => hcv.add_smul_sub_mem hx hy h
  have hfc : ContinuousOn (fun t => f (γ t)) (Icc 0 1) :=
    fun t ht => ((hf _ (hgu ht)).comp hg.continuousAt).continuousWithinAt
  let S := {t : ℝ | dist (f (γ t)) (f x) ≤ t * (K * dist y x)}
  have hc : IsClosed (S ∩ Icc 0 1) := by
    rw [inter_comm]
    have hcc : ContinuousOn (fun t => dist (f (γ t)) (f x)) (Icc 0 1) :=
      continuous_dist.comp_continuousOn (hfc.prodMk continuousOn_const)
    have hcc' : ContinuousOn (fun t => t * (K * dist y x)) (Icc 0 1) := by fun_prop
    exact isClosed_Icc.isClosed_le hcc hcc'
  have h0 : (0 : ℝ) ∈ S := by simp [S, γ]
  have hstep (t : ℝ) (ht : t ∈ S ∩ Ico 0 1) : S ∈ 𝓝[>] t := by
    have ht' := hgu (show t ∈ Icc 0 1 from ⟨ht.2.1, ht.2.2.le⟩)
    have hnear := (hg.continuousAt (x := t)).eventually (hl _ ht')
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnear, self_mem_nhdsWithin] with s hs hst
    have he : dist (γ s) (γ t) = (s - t) * dist y x := by
      rw [dist_eq_norm, dist_eq_norm]
      simp only [γ, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (le_of_lt (mem_Ioi.mp hst)))]
    change dist (f (γ s)) (f (γ t)) ≤ K * dist (γ s) (γ t) at hs
    rw [he] at hs
    have hle : dist (f (γ t)) (f x) ≤ t * (K * dist y x) := ht.1
    change dist (f (γ s)) (f x) ≤ s * (K * dist y x)
    linarith [dist_triangle (f (γ s)) (f (γ t)) (f x)]
  have h1 := hc.Icc_subset_of_forall_mem_nhdsWithin h0 hstep (right_mem_Icc.mpr zero_le_one)
  simpa [S, γ] using h1

/-- A finite closed covering does not need smooth interfaces. The coordinate
derivatives of the glued map agree almost everywhere with every active
formula, including on overlaps of positive area. -/
theorem weak_of_closed_pieces {ι : Type} [Fintype ι] {U : Set ℂ} (hU : IsOpen U)
    (hcv : Convex ℝ U) {C : ι → Set ℂ} (hC : ∀ i, IsClosed (C i))
    (cover : ∀ z ∈ U, ∃ i, z ∈ C i) (F : ι → ℂ → ℂ)
    (glue : ∀ z ∈ U, ∀ i j, z ∈ C i → z ∈ C j → F i z = F j z)
    (diff : ∀ i z, z ∈ U → z ∈ C i → DifferentiableAt ℝ (F i) z)
    (lip : ∃ K : ℝ, ∀ i z y, z ∈ U → z ∈ C i → y ∈ U → y ∈ C i →
      dist (F i z) (F i y) ≤ K * dist z y)
    (p b : ℂ → ℂ) (hp : MemLp p 2 (volume.restrict U))
    (hb : MemLp b 2 (volume.restrict U))
    (pick : ∀ z ∈ U, ∃ i, z ∈ C i ∧ p z = dz (F i) z ∧ b z = dbar (F i) z) :
    ∀ ψ : ℂ → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ z in U, p z * dbar ψ z) = ∫ z in U, b z * dz ψ z := by
  classical
  let Φ := fun z => if hz : z ∈ U then F (cover z hz).choose z else 0
  have eqn (i : ι) : EqOn Φ (F i) (U ∩ C i) := by
    intro z hz
    unfold Φ
    rw [dite_eq_left hz.1]
    exact glue z hz.1 _ i (cover z hz.1).choose_spec hz.2
  obtain ⟨K, hK⟩ := lip
  have hΦ : LipschitzOnWith K.toNNReal Φ U := by
    apply propagateLip hcv
    intro z hz
    have hn : ∀ᶠ y in 𝓝 z, ∀ i, y ∈ C i → z ∈ C i := by
      apply eventually_all.mpr
      intro i
      by_cases h : z ∈ C i
      · exact Eventually.of_forall fun _ _ => h
      · exact eventually_of_mem ((hC i).isOpen_compl.mem_nhds h) fun _ hy hy' => (hy hy').elim
    filter_upwards [hU.mem_nhds hz, hn] with y hy hnear
    obtain ⟨i, hi⟩ := cover y hy
    rw [eqn i (show y ∈ U ∩ C i from ⟨hy, hi⟩),
      eqn i (show z ∈ U ∩ C i from ⟨hz, hnear i hi⟩)]
    exact (hK i y z hy hi hz (hnear i hi)).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) dist_nonneg)
  have hdir (v : ℂ) : ∀ᵐ z ∂volume.restrict U, ∀ i, z ∈ U ∩ C i →
      DifferentiableAt ℝ Φ z → DifferentiableAt ℝ (F i) z →
      fderiv ℝ Φ z v = fderiv ℝ (F i) z v := by
    apply ae_restrict_of_ae
    exact ae_all_iff.mpr fun i =>
      ae_equal_dir (hU.measurableSet.inter (hC i).measurableSet) v (eqn i)
  apply weak_of_lipschitz hU hΦ hp hb
  filter_upwards [hdir 1, hdir I, ae_restrict_mem hU.measurableSet,
    hΦ.ae_differentiableWithinAt hU.measurableSet] with z h1 hI hz hdz
  have hdΦ := hdz.differentiableAt (hU.mem_nhds hz)
  obtain ⟨i, hi, hp', hb'⟩ := pick z hz
  have hi' := diff i z hz hi
  refine ⟨hdΦ, ?_⟩
  rw [hp', hb']
  unfold dz dbar
  rw [h1 i ⟨hz, hi⟩ hdΦ hi', hI i ⟨hz, hi⟩ hdΦ hi']
  exact ⟨rfl, rfl⟩

private theorem measurablePair (f : ℂ → ℂ) : Measurable (dz f) ∧ Measurable (dbar f) := by
  have hl := measurable_fderiv_apply_const ℝ f (1 : ℂ)
  have hi : Measurable (fun z => I * fderiv ℝ f z I) :=
    measurable_const.mul (measurable_fderiv_apply_const ℝ f I)
  exact ⟨(hl.sub hi).div_const _, (hl.add hi).div_const _⟩

/-- Choose the coefficients and any face marker from the same piece.
The derivative maps are measurable even outside their smooth loci. -/
theorem select_derivatives {ι : Type} [Fintype ι] {U : Set ℂ} (hU : IsOpen U)
    {C : ι → Set ℂ} (hC : ∀ i, IsClosed (C i))
    (cover : ∀ z ∈ U, ∃ i, z ∈ C i) (F : ι → ℂ → ℂ) :
    ∃ p b : ℂ → ℂ, Measurable p ∧ Measurable b ∧
      (∀ z, z ∉ U → p z = 0 ∧ b z = 0) ∧
      (∀ m : ι → ℂ, ∃ u : ℂ → ℂ, Measurable u ∧ ∀ z ∈ U, ∃ i,
        z ∈ C i ∧ p z = dz (F i) z ∧ b z = dbar (F i) z ∧ u z = m i) ∧
      ∀ z ∈ U, ∃ i, z ∈ C i ∧ p z = dz (F i) z ∧ b z = dbar (F i) z := by
  classical
  have aux (s : Finset ι) : ∃ p b : ℂ → ℂ, Measurable p ∧ Measurable b ∧
      (∀ z, z ∉ U → p z = 0 ∧ b z = 0) ∧
      ∀ m : ι → ℂ, ∃ u : ℂ → ℂ, Measurable u ∧ ∀ z ∈ U, (∃ i ∈ s, z ∈ C i) →
        ∃ i, z ∈ C i ∧ p z = dz (F i) z ∧ b z = dbar (F i) z ∧ u z = m i := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 0, fun _ => 0, measurable_const, measurable_const,
        fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨fun _ => 0, measurable_const, fun _ _ h => by simp at h⟩⟩
    | @insert i s _ ih =>
      obtain ⟨p, b, hp, hb, ho, hi⟩ := ih
      let D := U ∩ C i
      have hm : MeasurableSet D := hU.measurableSet.inter (hC i).measurableSet
      obtain ⟨h1,h2⟩ := measurablePair (F i)
      refine ⟨D.piecewise (dz (F i)) p, D.piecewise (dbar (F i)) b,
        h1.piecewise hm hp, h2.piecewise hm hb, ?_, ?_⟩
      · intro z hz
        have h : z ∉ D := fun h => hz h.1
        simpa only [Set.piecewise, ite_eq_right h] using ho z hz
      · intro m
        obtain ⟨u,hu,hi'⟩ := hi m
        refine ⟨D.piecewise (fun _ => m i) u, measurable_const.piecewise hm hu, ?_⟩
        intro z hz hzc
        by_cases h : z ∈ D
        · exact ⟨i, h.2, by simp [Set.piecewise, h]⟩
        · simp only [Set.piecewise, ite_eq_right h]
          obtain ⟨j,hj,hj'⟩ := hzc
          apply hi' z hz
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact False.elim (h ⟨hz,hj'⟩)
          · exact ⟨j,hj,hj'⟩
  obtain ⟨p,b,hp,hb,ho,hi⟩ := aux Finset.univ
  have hs (m : ι → ℂ) : ∃ u : ℂ → ℂ, Measurable u ∧ ∀ z ∈ U, ∃ i,
      z ∈ C i ∧ p z = dz (F i) z ∧ b z = dbar (F i) z ∧ u z = m i := by
    obtain ⟨u,hu,he⟩ := hi m
    refine ⟨u,hu,?_⟩
    intro z hz
    obtain ⟨i,hi'⟩ := cover z hz
    exact he z hz ⟨i, Finset.mem_univ _, hi'⟩
  refine ⟨p,b,hp,hb,ho,hs,?_⟩
  intro z hz
  obtain ⟨u,_,he⟩ := hs 0
  obtain ⟨i,hi',h1,h2,_⟩ := he z hz
  exact ⟨i,hi',h1,h2⟩
end GeoCD

