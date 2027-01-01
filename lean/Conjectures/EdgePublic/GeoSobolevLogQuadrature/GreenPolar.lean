import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenRect

noncomputable section
namespace GSQ.Green
open MeasureTheory Set Real

def annulus (c : ℂ) (a b : ℝ) : Set ℂ := (fun z => ‖z-c‖) ⁻¹' Ioo a b

lemma measurable_annulus (c : ℂ) (a b : ℝ) : MeasurableSet (annulus c a b) :=
  measurableSet_Ioo.preimage (by fun_prop)

lemma polar_annulus {f : ℂ → ℝ} {c : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : ∀ z : ℂ, z ≠ c → ContinuousAt f z) :
    (∫ z in annulus c a b, f z) =
      ∫ r in a..b, ∫ θ in (-Real.pi)..Real.pi, r * f (pt c r θ) := by
  let s := Ioo a b ×ˢ Ioo (-Real.pi) Real.pi
  let k := fun p : ℝ × ℝ => p.1 * f (pt c p.1 p.2)
  have hc : ContinuousOn k (Icc a b ×ˢ Icc (-Real.pi) Real.pi) := by
    intro p hp

    have hx : pt c p.1 p.2 ≠ c := by
      apply dist_pos.mp
      have hpp : 0 < p.1 := ha.trans_le hp.1.1
      rwa [pt_dist c hpp.le]
    exact (continuousAt_fst.mul ((hf _ hx).comp (x := p) (pt_cont c).continuous.continuousAt)).continuousWithinAt
  have hi : IntegrableOn k s :=
    (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hsu : s ⊆ polarCoord.target :=
    fun _ hp => ⟨ha.trans hp.1.1, hp.2⟩
  rw [← integral_indicator (measurable_annulus c a b), ← integral_add_left_eq_self
    ((annulus c a b).indicator f) c, ← Complex.integral_comp_polarCoord_symm]
  have heq :
      (∫ p in polarCoord.target, p.1 • (annulus c a b).indicator f (c + Complex.polarCoord.symm p)) =
      ∫ p in s, k p := by
    have hs : MeasurableSet s := measurableSet_Ioo.prod measurableSet_Ioo
    trans ∫ p in polarCoord.target, s.indicator k p
    swap
    · rw [setIntegral_indicator hs, Set.inter_eq_self_of_subset_right hsu]
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro p hp
    dsimp only
    have ht : c + Complex.polarCoord.symm p ∈ annulus c a b ↔ p ∈ s := by
      change ‖c + Complex.polarCoord.symm p - c‖ ∈ Ioo a b ↔ p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo (-Real.pi) Real.pi
      have hp1 : 0 < p.1 := hp.1
      have hp2 : p.2 ∈ Ioo (-Real.pi) Real.pi := hp.2
      simp [abs_of_pos hp1, hp2]
    by_cases h : p ∈ s
    · rw [Set.indicator_of_mem (ht.mpr h), Set.indicator_of_mem h]
      simp only [k, pt_eq_polar, smul_eq_mul]
    · rw [Set.indicator_of_notMem (fun hx => h (ht.mp hx)), Set.indicator_of_notMem h, smul_zero]
  rw [heq, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    setIntegral_prod _ hi, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi), integral_Ioc_eq_integral_Ioo]

lemma weighted_annulus {f h : ℂ → ℝ} {c : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : ∀ z : ℂ, z ≠ c → ContinuousAt f z) (hh : ContDiff ℝ 2 h)
    {G M M' : ℝ → ℝ}
    (hG : ∀ r, 0 < r → HasDerivAt G (M r / r) r)
    (hM : ∀ r, 0 < r → HasDerivAt M (M' r) r)
    (hm : ∀ r, 0 < r → ContinuousAt M' r)
    (he : ∀ r, 0 < r → ∀ θ, r * f (pt c r θ) =
      G r * r * lap h (pt c r θ) - M' r * h (pt c r θ)) :
    (∫ z in annulus c a b, f z) =
      (G b * flux h c b - M b * avg h c b) -
      (G a * flux h c a - M a * avg h c a) := by
  rw [polar_annulus ha hab hf, ← rect_integral hh c ha hab hG hM hm]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [Set.uIcc_of_le hab] at hr
  exact intervalIntegral.integral_congr fun θ _ => he r (ha.trans_le hr.1) θ

lemma annulus_plain {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h) (c : ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    (∫ z in annulus c a b, lap h z) = flux h c b - flux h c a := by
  simpa using weighted_annulus (f := lap h) (c := c) ha hab
    (fun _ _ => (lap_cont hh).continuousAt) hh (G := fun _ => 1) (M := fun _ => 0) (M' := fun _ => 0)
    (fun r _ => by simpa using (hasDerivAt_const r (1 : ℝ)))
    (fun r _ => hasDerivAt_const r (0 : ℝ))
    (fun _ _ => continuousAt_const) (fun _ _ _ => by simp)

lemma annulus_log {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h) (c : ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    (∫ z in annulus c a b, Real.log ‖z-c‖ * lap h z) =
      (Real.log b * flux h c b - avg h c b) - (Real.log a * flux h c a - avg h c a) := by
  have hc : ∀ z : ℂ, z ≠ c → ContinuousAt (fun z => Real.log ‖z-c‖ * lap h z) z :=
    fun z hz => ((continuousAt_id.sub continuousAt_const).norm.log
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))).mul (lap_cont hh).continuousAt
  simpa only [one_mul] using weighted_annulus (c := c) ha hab hc hh (G := Real.log)
    (M := fun _ => 1) (M' := fun _ => 0)
    (fun r hr => by simpa using Real.hasDerivAt_log hr.ne')
    (fun r _ => hasDerivAt_const r (1 : ℝ))
    (fun _ _ => continuousAt_const) (fun r hr θ => by
      rw [← dist_eq_norm, pt_dist c hr.le]; ring)

end GSQ.Green
