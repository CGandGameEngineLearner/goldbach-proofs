import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1Setup

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators

namespace GeoMV1

open GeoFreeBdy

/-- Background magnetic field `A₀(z) = (-z.im/2, z.re/2)` and its covariant derivatives. -/
noncomputable def A0x (z : ℂ) : ℝ := -z.im / 2
noncomputable def A0y (z : ℂ) : ℝ := z.re / 2

noncomputable def covX0 (u : ℂ → ℂ) (z : ℂ) : ℂ := dxc u z - Complex.I * (A0x z : ℂ) * u z
noncomputable def covY0 (u : ℂ → ℂ) (z : ℂ) : ℂ := dyc u z - Complex.I * (A0y z : ℂ) * u z

/-- Energy density for the entire planar GL functional with constant magnetic field `A₀`. -/
noncomputable def planarDens (b : ℝ) (u : ℂ → ℂ) (z : ℂ) : ℝ :=
  b * (‖covX0 u z‖ ^ 2 + ‖covY0 u z‖ ^ 2) + (1 - ‖u z‖ ^ 2) ^ 2 / 2

/-- Local minimality of `u` for the planar GL functional under compactly supported smooth perturbations. -/
def IsPlanarLocalMin (b : ℝ) (u : ℂ → ℂ) : Prop :=
  ContDiff ℝ sm u ∧
  ∀ (R : ℝ), 0 < R → ∀ (w : ℂ → ℂ), ContDiff ℝ sm w →
    (∀ z : ℂ, z ∉ Metric.ball 0 R → w z = u z) →
    (∫ z in Metric.ball 0 R, planarDens b u z) ≤ ∫ z in Metric.ball 0 R, planarDens b w z

private lemma dxc_ofReal {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (z : ℂ) :
    dxc (fun w => (f w : ℂ)) z = (dx f z : ℂ) := by
  have hx : HasDerivAt (fun t : ℝ => f (z + (t : ℂ))) (dx f z) 0 := by
    simpa only [Complex.ofReal_zero, add_zero] using hasDerivAt_x hf z 0
  exact hx.ofReal_comp.deriv

private lemma dyc_ofReal {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (z : ℂ) :
    dyc (fun w => (f w : ℂ)) z = (dy f z : ℂ) := by
  have hy : HasDerivAt (fun t : ℝ => f (z + Complex.I * (t : ℂ))) (dy f z) 0 := by
    simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hasDerivAt_y hf z 0
  exact hy.ofReal_comp.deriv

private lemma mv1_h1d_int (S : ℝ) (hS : 0 < S) :
    (∫ x in (-S)..S, x ^ 2 * Real.exp (-x ^ 2 / 2)) ≤
    (∫ x in (-S)..S, Real.exp (-x ^ 2 / 2)) := by
  have hftc : ∫ x in (-S)..S, (Real.exp (-x ^ 2 / 2) - x ^ 2 * Real.exp (-x ^ 2 / 2)) =
      2 * S * Real.exp (-S ^ 2 / 2) := by
    have hd : ∀ x ∈ Set.uIcc (-S) S,
        HasDerivAt (fun t : ℝ => t * Real.exp (-t ^ 2 / 2))
          (Real.exp (-x ^ 2 / 2) - x ^ 2 * Real.exp (-x ^ 2 / 2)) x := fun x _ => by
      have hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
      have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x :=
        (((hid.mul hid).neg.div_const 2).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by dsimp [Pi.mul_apply]; ring)).congr_deriv (by ring)
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Real.exp (-x ^ 2 / 2) * (-x)) x :=
        h1.exp
      exact (hid.mul hexp).congr_deriv (by ring)
    have hc : Continuous (fun x : ℝ => Real.exp (-x ^ 2 / 2) - x ^ 2 * Real.exp (-x ^ 2 / 2)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]; simp; ring
  have hc1 : Continuous (fun x : ℝ => Real.exp (-x ^ 2 / 2)) := by fun_prop
  have hc2 : Continuous (fun x : ℝ => x ^ 2 * Real.exp (-x ^ 2 / 2)) := by fun_prop
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)] at hftc
  have hnn : 0 ≤ 2 * S * Real.exp (-S ^ 2 / 2) := by positivity
  linarith

private lemma mv1_hsq_ibp (R : ℝ) (hR : 1 ≤ R) :
    let Q := Set.Ioc (-R) R ×ˢ Set.Ioc (-R) R
    (∫ p : ℝ × ℝ in Q, (p.1 ^ 2 + p.2 ^ 2) / 2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) ≤
    (∫ p : ℝ × ℝ in Q, Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) := by
  intro Q
  set I0 := ∫ x in (-R)..R, Real.exp (-x ^ 2 / 2)
  set I2 := ∫ x in (-R)..R, x ^ 2 * Real.exp (-x ^ 2 / 2)
  have hI0_nn : 0 ≤ I0 := intervalIntegral.integral_nonneg (by linarith) fun _ _ => (Real.exp_pos _).le
  have hfact0 : ∫ p : ℝ × ℝ in Q, Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) = I0 * I0 := by
    have hrew : (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) =
        fun p => Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2) :=
      funext fun p => by rw [← Real.exp_add]; congr 1; ring
    rw [hrew]
    have hi0 : IntegrableOn (fun p : ℝ × ℝ => Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2)) Q (volume.prod volume) :=
      ((by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-p.1 ^ 2 / 2) * Real.exp (-p.2 ^ 2 / 2)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl] at *
    rw [setIntegral_prod _ hi0]
    simp_rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    rfl
  have hfact2 : ∫ p : ℝ × ℝ in Q, (p.1 ^ 2 + p.2 ^ 2) / 2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) =
      I2 * I0 := by
    have hrew : (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) / 2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) =
        fun p => (1 / 2) * ((p.1 ^ 2 * Real.exp (-p.1 ^ 2 / 2)) * Real.exp (-p.2 ^ 2 / 2) +
          Real.exp (-p.1 ^ 2 / 2) * (p.2 ^ 2 * Real.exp (-p.2 ^ 2 / 2))) :=
      funext fun p => by rw [show -(p.1 ^ 2 + p.2 ^ 2) / 2 = -p.1 ^ 2 / 2 + -p.2 ^ 2 / 2 by ring, Real.exp_add]; ring
    rw [hrew, integral_const_mul]
    have hi1 : IntegrableOn (fun p : ℝ × ℝ => (p.1 ^ 2 * Real.exp (-p.1 ^ 2 / 2)) * Real.exp (-p.2 ^ 2 / 2)) Q (volume.prod volume) :=
      ((by fun_prop : Continuous _).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hi2 : IntegrableOn (fun p : ℝ × ℝ => Real.exp (-p.1 ^ 2 / 2) * (p.2 ^ 2 * Real.exp (-p.2 ^ 2 / 2))) Q (volume.prod volume) :=
      ((by fun_prop : Continuous _).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl] at *
    rw [integral_add hi1 hi2, setIntegral_prod _ hi1, setIntegral_prod _ hi2]
    simp_rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    ring
  rw [hfact0, hfact2]; exact mul_le_mul_of_nonneg_right (mv1_h1d_int R (by linarith)) hI0_nn

private lemma mv1_htail_bd (C_cut R : ℝ) (hR : 1 ≤ R) :
    ∫ z in Metric.ball (0 : ℂ) (2 * R) \ Metric.ball (0 : ℂ) R,
      (‖z‖ ^ 2 + 4 * C_cut ^ 2) * Real.exp (-‖z‖ ^ 2 / 2) ≤
    (4 * Real.pi * (4 * R ^ 2 + 4 * C_cut ^ 2) * R ^ 2) * Real.exp (-R ^ 2 / 2) := by
  have hpt : ∀ z ∈ Metric.ball (0 : ℂ) (2 * R) \ Metric.ball (0 : ℂ) R,
      (‖z‖ ^ 2 + 4 * C_cut ^ 2) * Real.exp (-‖z‖ ^ 2 / 2) ≤
      (4 * R ^ 2 + 4 * C_cut ^ 2) * Real.exp (-R ^ 2 / 2) := fun z hz => by
    have h1 : ‖z‖ < 2 * R := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
    have h2 : R ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hz.2
    exact mul_le_mul (by nlinarith) (Real.exp_le_exp.mpr (by nlinarith))
      (Real.exp_pos _).le (by positivity)
  have hvol : (volume (Metric.ball (0 : ℂ) (2 * R) \ Metric.ball (0 : ℂ) R)).toReal ≤
      4 * Real.pi * R ^ 2 := by
    have hle : volume (Metric.ball (0 : ℂ) (2 * R) \ Metric.ball (0 : ℂ) R) ≤
        volume (Metric.ball (0 : ℂ) (2 * R)) := measure_mono Set.sdiff_subset
    have hbv : volume (Metric.ball (0 : ℂ) (2 * R)) = ENNReal.ofReal (2 * R) ^ 2 * ↑NNReal.pi :=
      Complex.volume_ball 0 (2 * R)
    rw [hbv] at hle
    have hne : ENNReal.ofReal (2 * R) ^ 2 * (↑NNReal.pi : ENNReal) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
    have := ENNReal.toReal_mono hne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
        ENNReal.coe_toReal, show (NNReal.pi : ℝ) = Real.pi from rfl] at this
    linarith
  have hi : IntegrableOn (fun z : ℂ =>
      (‖z‖ ^ 2 + 4 * C_cut ^ 2) * Real.exp (-‖z‖ ^ 2 / 2))
      (Metric.ball (0 : ℂ) (2 * R) \ Metric.ball (0 : ℂ) R) :=
    ((by fun_prop : Continuous fun z : ℂ =>
      (‖z‖ ^ 2 + 4 * C_cut ^ 2) * Real.exp (-‖z‖ ^ 2 / 2)).continuousOn.integrableOn_compact
      (μ := volume) (isCompact_closedBall 0 (2 * R))).mono_set (Set.sdiff_subset.trans Metric.ball_subset_closedBall)
  calc _ ≤ ∫ _ in Metric.ball (0 : ℂ) (2 * R) \ Metric.ball (0 : ℂ) R,
          (4 * R ^ 2 + 4 * C_cut ^ 2) * Real.exp (-R ^ 2 / 2) :=
        setIntegral_mono_on hi (integrableOn_const (by
          have : volume (Metric.ball (0 : ℂ) (2 * R) \ Metric.ball (0 : ℂ) R) ≤
            volume (Metric.ball (0 : ℂ) (2 * R)) := measure_mono Set.sdiff_subset
          rw [Complex.volume_ball] at this
          exact (lt_of_le_of_lt this (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top)).ne))
          (measurableSet_ball.diff measurableSet_ball) hpt
    _ = (volume (Metric.ball (0 : ℂ) (2 * R) \ Metric.ball (0 : ℂ) R)).toReal *
          ((4 * R ^ 2 + 4 * C_cut ^ 2) * Real.exp (-R ^ 2 / 2)) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hvol (by positivity : 0 ≤ (4 * R ^ 2 + 4 * C_cut ^ 2) * Real.exp (-R ^ 2 / 2))
        linarith

private lemma mv1_hball_low (R : ℝ) (hR : 2 ≤ R) :
    (1 / 2 : ℝ) ≤ ∫ z in Metric.ball (0 : ℂ) R, Real.exp (-‖z‖ ^ 2 / 2) := by
  have hsub : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) '' (Set.Ioc (-1 : ℝ) 1 ×ˢ Set.Ioc (-1 : ℝ) 1) ⊆
      Metric.ball (0 : ℂ) R := by
    rintro z ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    have : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 ≤ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [hx.1, hx.2, hy.1, hy.2]
    nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]
  have hle := setIntegral_mono_set
    ((by fun_prop : Continuous fun z : ℂ => Real.exp (-‖z‖ ^ 2 / 2)).continuousOn.integrableOn_compact
      (μ := volume) (isCompact_closedBall 0 R) |>.mono_set Metric.ball_subset_closedBall)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) (Eventually.of_forall fun _ h => hsub h)
  have hpt : ∀ z ∈ (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) '' (Set.Ioc (-1 : ℝ) 1 ×ˢ Set.Ioc (-1 : ℝ) 1),
      Real.exp (-1 : ℝ) ≤ Real.exp (-‖z‖ ^ 2 / 2) := by
    rintro z ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    apply Real.exp_le_exp.mpr
    have : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 ≤ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [hx.1, hx.2, hy.1, hy.2]
    linarith
  have hvol : volume ((fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) '' (Set.Ioc (-1 : ℝ) 1 ×ˢ Set.Ioc (-1 : ℝ) 1)) = 4 := by
    have heq : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) '' (Set.Ioc (-1 : ℝ) 1 ×ˢ Set.Ioc (-1 : ℝ) 1) =
        Complex.measurableEquivRealProd ⁻¹' (Set.Ioc (-1 : ℝ) 1 ×ˢ Set.Ioc (-1 : ℝ) 1) := by
      ext z; constructor
      · rintro ⟨⟨x, y⟩, hxy, rfl⟩; exact hxy
      · intro hz; exact ⟨(z.re, z.im), hz, Complex.eta z⟩
    rw [heq, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      Measure.prod_prod, Real.volume_Ioc]; norm_num
  have hconst : 4 * Real.exp (-1) ≤
      ∫ z in (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) '' (Set.Ioc (-1 : ℝ) 1 ×ˢ Set.Ioc (-1 : ℝ) 1),
        Real.exp (-‖z‖ ^ 2 / 2) := by
    have hm := setIntegral_mono_on (integrableOn_const (μ := volume) (by rw [hvol]; norm_num))
      (((by fun_prop : Continuous fun z : ℂ => Real.exp (-‖z‖ ^ 2 / 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R) |>.mono_set Metric.ball_subset_closedBall).mono_set hsub)
      (Complex.equivRealProdCLM.symm.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
        (measurableSet_Ioc.prod measurableSet_Ioc)) hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol] at hm
    simpa using hm
  have he1 : (1 / 2 : ℝ) ≤ 4 * Real.exp (-1) := by
    rw [Real.exp_neg]; have := Real.exp_one_lt_d9
    rw [show 4 * (Real.exp 1)⁻¹ = 4 / Real.exp 1 by ring, le_div_iff₀ (Real.exp_pos 1)]; linarith
  linarith

private lemma mv1_hball_ratio (C_cut R : ℝ) (hR : 2 ≤ R) :
    (∫ z in Metric.ball (0 : ℂ) R, ‖z‖ ^ 2 / 2 * Real.exp (-‖z‖ ^ 2 / 2)) ≤
    (∫ z in Metric.ball (0 : ℂ) R, Real.exp (-‖z‖ ^ 2 / 2)) +
    (4 * Real.pi * (4 * R ^ 2 + 4 * C_cut ^ 2) * R ^ 2) * Real.exp (-R ^ 2 / 4) := by
  have hns : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  let e := Complex.equivRealProdCLM.symm.toHomeomorph.toMeasurableEquiv
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  let Q := Set.Ioc (-R) R ×ˢ Set.Ioc (-R) R
  let Q' : Set ℂ := (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) '' Q
  have hsub_R : Metric.ball (0 : ℂ) R ⊆ Q' := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact ⟨(z.re, z.im), ⟨⟨by dsimp; linarith [(abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz)).1],
      by dsimp; linarith [(abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz)).2]⟩,
      ⟨by dsimp; linarith [(abs_lt.mp ((Complex.abs_im_le_norm z).trans_lt hz)).1],
       by dsimp; linarith [(abs_lt.mp ((Complex.abs_im_le_norm z).trans_lt hz)).2]⟩⟩, Complex.eta z⟩
  have hQ_sub : Q' ⊆ Metric.ball (0 : ℂ) (2 * R) := by
    rintro z ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    have : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 ≤ 2 * R ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [hx.1, hx.2, hy.1, hy.2]
    nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]
  have hL : ∫ z in Metric.ball (0 : ℂ) R, ‖z‖ ^ 2 / 2 * Real.exp (-‖z‖ ^ 2 / 2) ≤
      ∫ z in Q', ‖z‖ ^ 2 / 2 * Real.exp (-‖z‖ ^ 2 / 2) :=
    setIntegral_mono_set
      (((by fun_prop : Continuous fun z : ℂ => ‖z‖ ^ 2 / 2 * Real.exp (-‖z‖ ^ 2 / 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * R))).mono_set (hQ_sub.trans Metric.ball_subset_closedBall))
      (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun _ h => hsub_R h)
  have hQ'_eq : ∀ g : ℂ → ℝ, ∫ z in Q', g z = ∫ p : ℝ × ℝ in Q, g ⟨p.1, p.2⟩ := fun g => by
    change ∫ z in Complex.measurableEquivRealProd.symm '' Q, g z =
      ∫ p : ℝ × ℝ in Q, g (Complex.measurableEquivRealProd.symm p)
    exact hmp.setIntegral_image_emb e.measurableEmbedding g Q
  have hsq := mv1_hsq_ibp R (by linarith)
  have hR0 : ∫ z in Q', Real.exp (-‖z‖ ^ 2 / 2) =
      (∫ z in Metric.ball (0 : ℂ) R, Real.exp (-‖z‖ ^ 2 / 2)) +
      ∫ z in Q' \ Metric.ball (0 : ℂ) R, Real.exp (-‖z‖ ^ 2 / 2) := by
    have hi : IntegrableOn (fun z : ℂ => Real.exp (-‖z‖ ^ 2 / 2)) Q' :=
      ((by fun_prop : Continuous fun z : ℂ => Real.exp (-‖z‖ ^ 2 / 2)).continuousOn.integrableOn_compact
        (μ := volume) (isCompact_closedBall 0 (2 * R))).mono_set (hQ_sub.trans Metric.ball_subset_closedBall)
    have hQ'_meas : MeasurableSet Q' :=
      e.measurableEmbedding.measurableSet_image.mpr (measurableSet_Ioc.prod measurableSet_Ioc)
    rw [← setIntegral_union disjoint_sdiff_self_right (hQ'_meas.diff measurableSet_ball)
      (hi.mono_set hsub_R) (hi.mono_set Set.sdiff_subset), Set.union_sdiff_cancel hsub_R]
  have hdiff_le : ∫ z in Q' \ Metric.ball (0 : ℂ) R, Real.exp (-‖z‖ ^ 2 / 2) ≤
      ∫ z in Metric.ball (0 : ℂ) (2 * R) \ Metric.ball (0 : ℂ) R,
        (‖z‖ ^ 2 + 4 * C_cut ^ 2) * Real.exp (-‖z‖ ^ 2 / 2) := by
    refine (setIntegral_mono_set
      (((by fun_prop : Continuous fun z : ℂ => Real.exp (-‖z‖ ^ 2 / 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * R))).mono_set (Set.sdiff_subset.trans Metric.ball_subset_closedBall))
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun _ h => Set.sdiff_subset_sdiff_left hQ_sub h)).trans ?_
    exact setIntegral_mono_on
      (((by fun_prop : Continuous fun z : ℂ => Real.exp (-‖z‖ ^ 2 / 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * R))).mono_set (Set.sdiff_subset.trans Metric.ball_subset_closedBall))
      (((by fun_prop : Continuous fun z : ℂ => (‖z‖ ^ 2 + 4 * C_cut ^ 2) * Real.exp (-‖z‖ ^ 2 / 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * R))).mono_set (Set.sdiff_subset.trans Metric.ball_subset_closedBall))
      (measurableSet_ball.diff measurableSet_ball) fun z hz => by
        have : R ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hz.2
        have : 1 ≤ ‖z‖ ^ 2 + 4 * C_cut ^ 2 := by nlinarith
        nlinarith [Real.exp_pos (-‖z‖ ^ 2 / 2)]
  have hrew_l : ∫ z in Q', ‖z‖ ^ 2 / 2 * Real.exp (-‖z‖ ^ 2 / 2) =
      ∫ p : ℝ × ℝ in Q, (p.1 ^ 2 + p.2 ^ 2) / 2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
    rw [hQ'_eq]; congr 1; ext p; rw [← hns ⟨p.1, p.2⟩]
  have hrew_r : ∫ z in Q', Real.exp (-‖z‖ ^ 2 / 2) =
      ∫ p : ℝ × ℝ in Q, Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
    rw [hQ'_eq]; congr 1; ext p; rw [← hns ⟨p.1, p.2⟩]
  have hexp_m : Real.exp (-R ^ 2 / 2) ≤ Real.exp (-R ^ 2 / 4) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have htb := mv1_htail_bd C_cut R (by linarith)
  nlinarith [show (0 : ℝ) ≤ 4 * Real.pi * (4 * R ^ 2 + 4 * C_cut ^ 2) * R ^ 2 by positivity]

private lemma mv1_htend (C_cut : ℝ) :
    Tendsto (fun R : ℝ =>
      (4 * Real.pi * (4 * R ^ 2 + 4 * C_cut ^ 2) * R ^ 2) * Real.exp (-R ^ 2 / 4)) atTop (𝓝 0) := by
  have hpoly : ∀ R : ℝ, 2 ≤ R →
      (4 * Real.pi * (4 * R ^ 2 + 4 * C_cut ^ 2) * R ^ 2) * Real.exp (-R ^ 2 / 4) ≤
      (16 * Real.pi * (1 + C_cut ^ 2) * 384) / R ^ 2 := fun R hR => by
    have hexp : (R ^ 2 / 4) ^ 3 / 6 ≤ Real.exp (R ^ 2 / 4) := by
      have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ R ^ 2 / 4) 4
      simp [Finset.sum_range_succ, Nat.factorial] at this
      nlinarith [sq_nonneg (R ^ 2 / 4)]
    rw [show -R ^ 2 / 4 = -(R ^ 2 / 4) by ring, Real.exp_neg, le_div_iff₀ (by positivity)]
    have h1 : (R ^ 2 / 4) ^ 3 / 6 * (Real.exp (R ^ 2 / 4))⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
    have h2 : 4 * R ^ 2 + 4 * C_cut ^ 2 ≤ 4 * (1 + C_cut ^ 2) * R ^ 2 := by
      have hR2 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
      have hc : C_cut ^ 2 ≤ C_cut ^ 2 * R ^ 2 := le_mul_of_one_le_right (sq_nonneg _) hR2
      linarith
    calc (4 * Real.pi * (4 * R ^ 2 + 4 * C_cut ^ 2) * R ^ 2) * (Real.exp (R ^ 2 / 4))⁻¹ * R ^ 2
        ≤ (4 * Real.pi * (4 * (1 + C_cut ^ 2) * R ^ 2) * R ^ 2) * (Real.exp (R ^ 2 / 4))⁻¹ * R ^ 2 := by
          gcongr
      _ = (16 * Real.pi * (1 + C_cut ^ 2) * 384) * ((R ^ 2 / 4) ^ 3 / 6 * (Real.exp (R ^ 2 / 4))⁻¹) := by
          ring
      _ ≤ _ := by nlinarith [show 0 ≤ 16 * Real.pi * (1 + C_cut ^ 2) * 384 by positivity]
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity)
    (eventually_atTop.mpr ⟨2, hpoly⟩) ?_
  have hlim := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop.const_mul
    (16 * Real.pi * (1 + C_cut ^ 2) * 384)
  rw [mul_zero] at hlim
  exact hlim.congr fun x => by dsimp only [Pi.inv_apply]; rw [div_eq_mul_inv]

private lemma mv1_hcov_phi (C_cut : ℝ) (hCc1 : 1 ≤ C_cut)
    (hCcut : ∀ (z₀ : ℂ) {ρ R : ℝ}, 0 ≤ ρ → ρ < R →
      let δ := R - ρ
      (∀ z : ℂ, |dx (ballCut z₀ ρ R) z| ≤ C_cut / δ ∧ |dy (ballCut z₀ ρ R) z| ≤ C_cut / δ) ∧
      (∀ z : ℂ, |lap (ballCut z₀ ρ R) z| ≤ C_cut / δ ^ 2))
    (R : ℝ) (hR : 1 ≤ R) :
    let ψ : ℂ → ℝ := fun z => Real.exp (-(z.re ^ 2 + z.im ^ 2) / 4)
    let φ : ℂ → ℝ := fun z => ballCut 0 R (2 * R) z * ψ z
    ∀ z : ℂ, ‖covX0 (fun w => (φ w : ℂ)) z‖ ^ 2 + ‖covY0 (fun w => (φ w : ℂ)) z‖ ^ 2 ≤
      (if ‖z‖ < R then ‖z‖ ^ 2 / 2 * Real.exp (-‖z‖ ^ 2 / 2)
       else (‖z‖ ^ 2 + 4 * C_cut ^ 2) * Real.exp (-‖z‖ ^ 2 / 2)) := by
  intro ψ φ z
  have hns : ∀ w : ℂ, w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hψ_sq : ∀ w : ℂ, ψ w ^ 2 = Real.exp (-‖w‖ ^ 2 / 2) := fun w => by
    dsimp [ψ]; rw [sq, ← Real.exp_add, hns]; congr 1; ring
  have hψ_cd : ContDiff ℝ sm ψ :=
    (Real.contDiff_exp.of_le smTop_le_top).comp
      ((((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).neg).div_const 4)
  have hψ_dx : dx ψ z = -(z.re / 2) * ψ z := by
    have h1 : HasDerivAt (fun t : ℝ => -((z.re + t) ^ 2 + z.im ^ 2) / 4) (-(z.re / 2)) 0 := by
      have hid : HasDerivAt (fun t : ℝ => z.re + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add z.re
      have ha : HasDerivAt (fun t : ℝ => (z.re + t) ^ 2) (2 * z.re) 0 :=
        ((hid.mul hid).congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp [Pi.mul_apply]; ring)).congr_deriv (by ring)
      exact ((ha.add_const (z.im ^ 2)).neg.div_const 4).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => ψ (z + (t : ℂ))) (Real.exp (-(z.re ^ 2 + z.im ^ 2) / 4) * (-(z.re / 2))) 0 :=
      (((Real.hasDerivAt_exp _).comp 0 h1).congr_deriv (by ring_nf)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by dsimp [ψ]; simp)
    rw [dx, h2.deriv]; dsimp [ψ]; ring
  have hψ_dy : dy ψ z = -(z.im / 2) * ψ z := by
    have h1 : HasDerivAt (fun t : ℝ => -(z.re ^ 2 + (z.im + t) ^ 2) / 4) (-(z.im / 2)) 0 := by
      have hid : HasDerivAt (fun t : ℝ => z.im + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add z.im
      have ha : HasDerivAt (fun t : ℝ => (z.im + t) ^ 2) (2 * z.im) 0 :=
        ((hid.mul hid).congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp [Pi.mul_apply]; ring)).congr_deriv (by ring)
      exact ((ha.const_add (z.re ^ 2)).neg.div_const 4).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => ψ (z + Complex.I * (t : ℂ)))
        (Real.exp (-(z.re ^ 2 + z.im ^ 2) / 4) * (-(z.im / 2))) 0 :=
      (((Real.hasDerivAt_exp _).comp 0 h1).congr_deriv (by ring_nf)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by dsimp [ψ]; simp)
    rw [dy, h2.deriv]; dsimp [ψ]; ring
  have hχ_cd := contDiff_ballCut 0 R (2 * R)
  obtain ⟨hχ01, hχ1, hχ0⟩ := ballCut_bounds 0 (by linarith : (0 : ℝ) ≤ R) (by linarith : R < 2 * R)
  obtain ⟨hχd, _⟩ := hCcut 0 (by linarith : (0 : ℝ) ≤ R) (by linarith : R < 2 * R)
  have hφ_cd : ContDiff ℝ sm φ := hχ_cd.mul hψ_cd
  have hcov_eq : ‖covX0 (fun w => (φ w : ℂ)) z‖ ^ 2 + ‖covY0 (fun w => (φ w : ℂ)) z‖ ^ 2 =
      dx φ z ^ 2 + dy φ z ^ 2 + (A0x z ^ 2 + A0y z ^ 2) * φ z ^ 2 := by
    have hx : dxc (fun w => (φ w : ℂ)) z = (dx φ z : ℂ) := dxc_ofReal hφ_cd z
    have hy : dyc (fun w => (φ w : ℂ)) z = (dy φ z : ℂ) := dyc_ofReal hφ_cd z
    unfold covX0 covY0; rw [hx, hy]
    have hn1 : ‖(dx φ z : ℂ) - Complex.I * (A0x z : ℂ) * (φ z : ℂ)‖ ^ 2 =
        dx φ z ^ 2 + (A0x z * φ z) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have hn2 : ‖(dy φ z : ℂ) - Complex.I * (A0y z : ℂ) * (φ z : ℂ)‖ ^ 2 =
        dy φ z ^ 2 + (A0y z * φ z) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    rw [hn1, hn2]; ring
  rw [hcov_eq]
  have hA0sq : A0x z ^ 2 + A0y z ^ 2 = ‖z‖ ^ 2 / 4 := by
    dsimp [A0x, A0y]; rw [← hns]; ring
  rw [hA0sq]
  by_cases hlt : ‖z‖ < R
  · rw [ite_eq_left hlt]
    have heq_on : ∀ w ∈ Metric.ball (0 : ℂ) R, φ w = ψ w := fun w hw => by
      dsimp [φ]; rw [hχ1 w (Metric.ball_subset_closedBall hw), one_mul]
    have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball, dist_zero_right] using hlt
    rw [dx_eq_of_eqOn Metric.isOpen_ball heq_on hz_mem,
        dy_eq_of_eqOn Metric.isOpen_ball heq_on hz_mem,
        heq_on z hz_mem, hψ_dx, hψ_dy]
    have : (-(z.re / 2) * ψ z) ^ 2 + (-(z.im / 2) * ψ z) ^ 2 + ‖z‖ ^ 2 / 4 * ψ z ^ 2 =
        ‖z‖ ^ 2 / 2 * ψ z ^ 2 := by rw [← hns]; ring
    rw [this, hψ_sq z]
  · rw [ite_eq_right hlt]
    have hdx_φ : dx φ z = dx (ballCut 0 R (2 * R)) z * ψ z + ballCut 0 R (2 * R) z * (-(z.re / 2) * ψ z) := by
      rw [dx_mul' hχ_cd hψ_cd z, hψ_dx]
    have hdy_φ : dy φ z = dy (ballCut 0 R (2 * R)) z * ψ z + ballCut 0 R (2 * R) z * (-(z.im / 2) * ψ z) := by
      rw [dy_mul' hχ_cd hψ_cd z, hψ_dy]
    rw [hdx_φ, hdy_φ]
    have hχsq : ballCut 0 R (2 * R) z ^ 2 ≤ 1 := by nlinarith [(hχ01 z).1, (hχ01 z).2]
    have hd1 : dx (ballCut 0 R (2 * R)) z ^ 2 ≤ C_cut ^ 2 := by
      have h := (hχd z).1; rw [show 2 * R - R = R by ring] at h
      have hle : |dx (ballCut 0 R (2 * R)) z| ≤ C_cut := h.trans (div_le_self (by linarith) hR)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    have hd2 : dy (ballCut 0 R (2 * R)) z ^ 2 ≤ C_cut ^ 2 := by
      have h := (hχd z).2; rw [show 2 * R - R = R by ring] at h
      have hle : |dy (ballCut 0 R (2 * R)) z| ≤ C_cut := h.trans (div_le_self (by linarith) hR)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    have h1 : (dx (ballCut 0 R (2 * R)) z * ψ z + ballCut 0 R (2 * R) z * (-(z.re / 2) * ψ z)) ^ 2 ≤
        2 * C_cut ^ 2 * ψ z ^ 2 + z.re ^ 2 / 2 * ψ z ^ 2 := by
      have ha : (dx (ballCut 0 R (2 * R)) z * ψ z) ^ 2 ≤ C_cut ^ 2 * ψ z ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hd1 (sq_nonneg _)
      have hb : (ballCut 0 R (2 * R) z * (-(z.re / 2) * ψ z)) ^ 2 ≤ z.re ^ 2 / 4 * ψ z ^ 2 := by
        rw [show (ballCut 0 R (2 * R) z * (-(z.re / 2) * ψ z)) ^ 2 =
          ballCut 0 R (2 * R) z ^ 2 * (z.re ^ 2 / 4 * ψ z ^ 2) by ring]
        simpa using mul_le_mul_of_nonneg_right hχsq (by positivity : 0 ≤ z.re ^ 2 / 4 * ψ z ^ 2)
      nlinarith [sq_nonneg (dx (ballCut 0 R (2 * R)) z * ψ z - ballCut 0 R (2 * R) z * (-(z.re / 2) * ψ z))]
    have h2 : (dy (ballCut 0 R (2 * R)) z * ψ z + ballCut 0 R (2 * R) z * (-(z.im / 2) * ψ z)) ^ 2 ≤
        2 * C_cut ^ 2 * ψ z ^ 2 + z.im ^ 2 / 2 * ψ z ^ 2 := by
      have ha : (dy (ballCut 0 R (2 * R)) z * ψ z) ^ 2 ≤ C_cut ^ 2 * ψ z ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hd2 (sq_nonneg _)
      have hb : (ballCut 0 R (2 * R) z * (-(z.im / 2) * ψ z)) ^ 2 ≤ z.im ^ 2 / 4 * ψ z ^ 2 := by
        rw [show (ballCut 0 R (2 * R) z * (-(z.im / 2) * ψ z)) ^ 2 =
          ballCut 0 R (2 * R) z ^ 2 * (z.im ^ 2 / 4 * ψ z ^ 2) by ring]
        simpa using mul_le_mul_of_nonneg_right hχsq (by positivity : 0 ≤ z.im ^ 2 / 4 * ψ z ^ 2)
      nlinarith [sq_nonneg (dy (ballCut 0 R (2 * R)) z * ψ z - ballCut 0 R (2 * R) z * (-(z.im / 2) * ψ z))]
    have h3 : ‖z‖ ^ 2 / 4 * (ballCut 0 R (2 * R) z * ψ z) ^ 2 ≤ ‖z‖ ^ 2 / 4 * ψ z ^ 2 := by
      rw [show ‖z‖ ^ 2 / 4 * (ballCut 0 R (2 * R) z * ψ z) ^ 2 =
        ballCut 0 R (2 * R) z ^ 2 * (‖z‖ ^ 2 / 4 * ψ z ^ 2) by ring]
      simpa using mul_le_mul_of_nonneg_right hχsq (by positivity : 0 ≤ ‖z‖ ^ 2 / 4 * ψ z ^ 2)
    rw [← hψ_sq z]; nlinarith [hns z]

private lemma mv1_hi_cov (R : ℝ) {φ : ℂ → ℝ} (hφ_cd : ContDiff ℝ sm φ) :
    IntegrableOn (fun z : ℂ =>
      ‖covX0 (fun y => (φ y : ℂ)) z‖ ^ 2 + ‖covY0 (fun y => (φ y : ℂ)) z‖ ^ 2)
      (Metric.ball (0 : ℂ) (2 * R)) := by
  have hc : Continuous (fun z : ℂ =>
      dx φ z ^ 2 + dy φ z ^ 2 + (1 / 4 : ℝ) * (z.re ^ 2 + z.im ^ 2) * φ z ^ 2) :=
    (((contDiff_dx hφ_cd).pow 2).add ((contDiff_dy hφ_cd).pow 2) |>.add
      ((contDiff_const (c := (1 / 4 : ℝ)) |>.mul
        ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))).mul
        (hφ_cd.pow 2))).continuous
  refine (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * R))
    |>.mono_set Metric.ball_subset_closedBall).congr_fun (fun z _ => ?_) measurableSet_ball
  rw [show covX0 (fun y => (φ y : ℂ)) z = (dx φ z : ℂ) - Complex.I * (A0x z : ℂ) * (φ z : ℂ) by
        unfold covX0; rw [dxc_ofReal hφ_cd z],
      show covY0 (fun y => (φ y : ℂ)) z = (dy φ z : ℂ) - Complex.I * (A0y z : ℂ) * (φ z : ℂ) by
        unfold covY0; rw [dyc_ofReal hφ_cd z]]
  have hn1 : ‖(dx φ z : ℂ) - Complex.I * (A0x z : ℂ) * (φ z : ℂ)‖ ^ 2 =
      dx φ z ^ 2 + (A0x z * φ z) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hn2 : ‖(dy φ z : ℂ) - Complex.I * (A0y z : ℂ) * (φ z : ℂ)‖ ^ 2 =
      dy φ z ^ 2 + (A0y z * φ z) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [hn1, hn2]; dsimp [A0x, A0y]; ring

/-- Non-vanishing of any planar local minimizer for `b < 1` (`MV2`, explicit Gaussian trial). -/
theorem planarLocalMin_not_identically_zero {b : ℝ} (hb_pos : 0 < b) (hb_lt : b < 1)
    {u : ℂ → ℂ} (hmin : IsPlanarLocalMin b u) :
    ¬(∀ z : ℂ, u z = 0) := by
  intro hz
  -- Gaussian trial `ψ(z) = exp(-‖z‖² / 4)` cut off by `χ_R = ballCut 0 R (2 * R)`.
  let ψ : ℂ → ℝ := fun z => Real.exp (-(z.re ^ 2 + z.im ^ 2) / 4)
  have hψ_cd : ContDiff ℝ sm ψ :=
    (Real.contDiff_exp.of_le smTop_le_top).comp
      ((((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).neg).div_const 4)
  have hψ_dx : ∀ z : ℂ, dx ψ z = -(z.re / 2) * ψ z := fun z => by
    have h1 : HasDerivAt (fun t : ℝ => -((z.re + t) ^ 2 + z.im ^ 2) / 4) (-(z.re / 2)) 0 := by
      have hid : HasDerivAt (fun t : ℝ => z.re + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add z.re
      have ha : HasDerivAt (fun t : ℝ => (z.re + t) ^ 2) (2 * z.re) 0 :=
        ((hid.mul hid).congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp [Pi.mul_apply]; ring)).congr_deriv (by ring)
      exact ((ha.add_const (z.im ^ 2)).neg.div_const 4).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => ψ (z + (t : ℂ))) (Real.exp (-(z.re ^ 2 + z.im ^ 2) / 4) * (-(z.re / 2))) 0 :=
      (((Real.hasDerivAt_exp _).comp 0 h1).congr_deriv (by ring_nf)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by dsimp [ψ]; simp)
    rw [dx, h2.deriv]; dsimp [ψ]; ring
  have hψ_dy : ∀ z : ℂ, dy ψ z = -(z.im / 2) * ψ z := fun z => by
    have h1 : HasDerivAt (fun t : ℝ => -(z.re ^ 2 + (z.im + t) ^ 2) / 4) (-(z.im / 2)) 0 := by
      have hid : HasDerivAt (fun t : ℝ => z.im + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add z.im
      have ha : HasDerivAt (fun t : ℝ => (z.im + t) ^ 2) (2 * z.im) 0 :=
        ((hid.mul hid).congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp [Pi.mul_apply]; ring)).congr_deriv (by ring)
      exact ((ha.const_add (z.re ^ 2)).neg.div_const 4).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => ψ (z + Complex.I * (t : ℂ)))
        (Real.exp (-(z.re ^ 2 + z.im ^ 2) / 4) * (-(z.im / 2))) 0 :=
      (((Real.hasDerivAt_exp _).comp 0 h1).congr_deriv (by ring_nf)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by dsimp [ψ]; simp)
    rw [dy, h2.deriv]; dsimp [ψ]; ring
  obtain ⟨C_cut, hCc1, hCcut⟩ := exists_ballCut_deriv_bounds
  -- Pick `R ≥ 1` large enough that `b * ∫ |D₀ φ_R|² - ∫ φ_R² < 0`.
  have hns : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hψ_sq : ∀ z : ℂ, ψ z ^ 2 = Real.exp (-‖z‖ ^ 2 / 2) := fun z => by
    dsimp [ψ]; rw [sq, ← Real.exp_add, hns]; congr 1; ring
  have hcov_φ := mv1_hcov_phi C_cut hCc1 hCcut
  -- Show `∫_{ball 0 R} (b * ‖z‖²/2 - 1) exp(-‖z‖²/2) → 2π(b - 1) < 0` and tail `→ 0`!
  -- Even simpler: integrate in a square `[-R/2, R/2]² ⊆ ball 0 R` where `exp(-x²/2) exp(-y²/2)` factors!
  have h1d_int := mv1_h1d_int
  have hsq_ibp := mv1_hsq_ibp
  have htail_bd := mv1_htail_bd C_cut
  have hball_low := mv1_hball_low
  have hball_ratio := mv1_hball_ratio C_cut
  -- Pick `R` so tail is `< (1 - b) / 8`, then pick `ε` tiny!
  have htend := mv1_htend C_cut
  obtain ⟨R, hR2, hR_tail⟩ : ∃ R : ℝ, 2 ≤ R ∧
      (4 * Real.pi * (4 * R ^ 2 + 4 * C_cut ^ 2) * R ^ 2) * Real.exp (-R ^ 2 / 4) < (1 - b) / 8 := by
    have hev := htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < (1 - b) / 8))
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
    exact ⟨max 2 R₀, le_max_left _ _, hR₀ _ (le_max_right _ _)⟩
  let φ : ℂ → ℝ := fun z => ballCut 0 R (2 * R) z * ψ z
  have hφ_cd : ContDiff ℝ sm φ := (contDiff_ballCut 0 R (2 * R)).mul hψ_cd
  have hφ_zero : ∀ z, z ∉ Metric.ball 0 (2 * R) → φ z = 0 := fun z hz => by
    dsimp [φ]; rw [(ballCut_bounds 0 (by linarith : (0 : ℝ) ≤ R) (by linarith : R < 2 * R)).2.2 z hz, zero_mul]
  -- Compare `E(ε * φ) - E(0)` divided by `ε²`!
  set A_val := b * ∫ z in Metric.ball (0 : ℂ) (2 * R),
      (‖covX0 (fun w => (φ w : ℂ)) z‖ ^ 2 + ‖covY0 (fun w => (φ w : ℂ)) z‖ ^ 2)
  set B_val := ∫ z in Metric.ball (0 : ℂ) (2 * R), φ z ^ 2
  set C_val := (1 / 2 : ℝ) * ∫ z in Metric.ball (0 : ℂ) (2 * R), φ z ^ 4
  have hAB_neg : A_val - B_val < -(1 - b) / 4 := by
    have hlow := hball_low R hR2
    have hrat := hball_ratio R hR2
    have htb := htail_bd R (by linarith)
    have hB_ge : ∫ z in Metric.ball (0 : ℂ) R, Real.exp (-‖z‖ ^ 2 / 2) ≤ B_val := by
      have heq : ∫ z in Metric.ball (0 : ℂ) R, Real.exp (-‖z‖ ^ 2 / 2) =
          ∫ z in Metric.ball (0 : ℂ) R, φ z ^ 2 :=
        setIntegral_congr_fun measurableSet_ball fun z hz => by
          dsimp [φ]; rw [(ballCut_bounds 0 (by linarith : (0 : ℝ) ≤ R) (by linarith : R < 2 * R)).2.1 z
            (Metric.ball_subset_closedBall hz), one_mul, hψ_sq z]
      rw [heq]
      exact setIntegral_mono_set ((cont_of_sm (hφ_cd.pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * R)) |>.mono_set Metric.ball_subset_closedBall)
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun _ h => Metric.ball_subset_ball (by linarith) h)
    have hA_le : A_val ≤ b * ((∫ z in Metric.ball (0 : ℂ) R,
        ‖z‖ ^ 2 / 2 * Real.exp (-‖z‖ ^ 2 / 2)) +
        (∫ z in Metric.ball (0 : ℂ) (2 * R) \ Metric.ball (0 : ℂ) R,
          (‖z‖ ^ 2 + 4 * C_cut ^ 2) * Real.exp (-‖z‖ ^ 2 / 2))) := by
      dsimp [A_val]; refine mul_le_mul_of_nonneg_left ?_ hb_pos.le
      have hdom := hcov_φ R (by linarith)
      have hci := mv1_hi_cov R hφ_cd
      have hspl : Metric.ball (0 : ℂ) (2 * R) =
          Metric.ball (0 : ℂ) R ∪ (Metric.ball (0 : ℂ) (2 * R) \ Metric.ball (0 : ℂ) R) :=
        (Set.union_sdiff_cancel (Metric.ball_subset_ball (by linarith))).symm
      conv_lhs => rw [hspl]
      rw [setIntegral_union disjoint_sdiff_self_right (measurableSet_ball.diff measurableSet_ball)
        (hci.mono_set (Metric.ball_subset_ball (by linarith))) (hci.mono_set Set.sdiff_subset)]
      refine add_le_add ?_ ?_
      · have hi1 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2 / 2 * Real.exp (-‖z‖ ^ 2 / 2)) (Metric.ball (0 : ℂ) R) :=
          ((by fun_prop : Continuous fun z : ℂ => ‖z‖ ^ 2 / 2 * Real.exp (-‖z‖ ^ 2 / 2)).continuousOn.integrableOn_compact
            (μ := volume) (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
        exact setIntegral_mono_on (hci.mono_set (Metric.ball_subset_ball (by linarith))) hi1
          measurableSet_ball fun z hz => by
            have hz' : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
            have := hdom z; rw [ite_eq_left hz'] at this; exact this
      · have hi2 : IntegrableOn (fun z : ℂ => (‖z‖ ^ 2 + 4 * C_cut ^ 2) * Real.exp (-‖z‖ ^ 2 / 2))
            (Metric.ball (0 : ℂ) (2 * R) \ Metric.ball (0 : ℂ) R) :=
          ((by fun_prop : Continuous fun z : ℂ => (‖z‖ ^ 2 + 4 * C_cut ^ 2) * Real.exp (-‖z‖ ^ 2 / 2)).continuousOn.integrableOn_compact
            (μ := volume) (isCompact_closedBall 0 (2 * R))).mono_set (Set.sdiff_subset.trans Metric.ball_subset_closedBall)
        exact setIntegral_mono_on (hci.mono_set Set.sdiff_subset) hi2
          (measurableSet_ball.diff measurableSet_ball) fun z hz => by
            have hz' : ¬‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz.2
            have := hdom z; rw [ite_eq_right hz'] at this; exact this
    have hexp_m : Real.exp (-R ^ 2 / 2) ≤ Real.exp (-R ^ 2 / 4) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have htb' : ∫ z in Metric.ball (0 : ℂ) (2 * R) \ Metric.ball (0 : ℂ) R,
        (‖z‖ ^ 2 + 4 * C_cut ^ 2) * Real.exp (-‖z‖ ^ 2 / 2) ≤ (1 - b) / 8 := by
      have h1 := htb.trans (mul_le_mul_of_nonneg_left hexp_m (by positivity))
      linarith
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hrat htb') hb_pos.le
    have h2 : (1 - b) * (1 / 2) ≤ (1 - b) * ∫ z in Metric.ball (0 : ℂ) R, Real.exp (-‖z‖ ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hlow (by linarith)
    nlinarith [hA_le, hB_ge, hb_pos, hb_lt, hR_tail]
  have hC_nn : 0 ≤ C_val := mul_nonneg (by norm_num)
    (setIntegral_nonneg measurableSet_ball fun _ _ => by positivity)
  set ε := Real.sqrt ((1 - b) / (8 * (C_val + 1)))
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos (by linarith) (by positivity))
  have hε_sq : ε ^ 2 = (1 - b) / (8 * (C_val + 1)) := Real.sq_sqrt (by positivity)
  let w : ℂ → ℂ := fun z => ((ε * φ z : ℝ) : ℂ)
  have hw_cd : ContDiff ℝ sm w :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hφ_cd)
  have hw_eq : ∀ z, z ∉ Metric.ball (0 : ℂ) (2 * R) → w z = u z := fun z hzn => by
    dsimp [w]; rw [hφ_zero z hzn, hz z]; simp
  have hle := hmin.2 (2 * R) (by linarith) w hw_cd hw_eq
  have hEu : ∫ z in Metric.ball (0 : ℂ) (2 * R), planarDens b u z =
      ∫ _ in Metric.ball (0 : ℂ) (2 * R), (1 / 2 : ℝ) :=
    setIntegral_congr_fun measurableSet_ball fun z _ => by
      have h0 : u = fun _ => 0 := funext hz
      subst h0; unfold planarDens covX0 covY0 dxc dyc; simp [deriv_const]
  have hEw : ∫ z in Metric.ball (0 : ℂ) (2 * R), planarDens b w z =
      (∫ _ in Metric.ball (0 : ℂ) (2 * R), (1 / 2 : ℝ)) +
      ε ^ 2 * (A_val - B_val + ε ^ 2 * C_val) := by
    have hpt : ∀ z, planarDens b w z = (1 / 2 : ℝ) +
        ε ^ 2 * (b * (‖covX0 (fun y => (φ y : ℂ)) z‖ ^ 2 + ‖covY0 (fun y => (φ y : ℂ)) z‖ ^ 2) -
          φ z ^ 2 + ε ^ 2 * ((1 / 2 : ℝ) * φ z ^ 4)) := fun z => by
      have hcx : covX0 w z = (ε : ℂ) * covX0 (fun y => (φ y : ℂ)) z := by
        unfold covX0; dsimp [w]
        rw [dxc_ofReal (contDiff_const.mul hφ_cd) z, dxc_ofReal hφ_cd z, dx_const_mul ε hφ_cd z]; push_cast; ring
      have hcy : covY0 w z = (ε : ℂ) * covY0 (fun y => (φ y : ℂ)) z := by
        unfold covY0; dsimp [w]
        rw [dyc_ofReal (contDiff_const.mul hφ_cd) z, dyc_ofReal hφ_cd z, dy_const_mul ε hφ_cd z]; push_cast; ring
      have hnw : ‖w z‖ ^ 2 = ε ^ 2 * φ z ^ 2 := by
        rw [show w z = ((ε * φ z : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        dsimp only [φ]; ring
      unfold planarDens; rw [hcx, hcy, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, hnw]; ring
    rw [funext hpt]
    have hi_c : IntegrableOn (fun _ : ℂ => (1 / 2 : ℝ)) (Metric.ball (0 : ℂ) (2 * R)) :=
      integrableOn_const (by
        rw [Complex.volume_ball]
        exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne)
    have hi_A : IntegrableOn (fun z : ℂ =>
        b * (‖covX0 (fun y => (φ y : ℂ)) z‖ ^ 2 + ‖covY0 (fun y => (φ y : ℂ)) z‖ ^ 2))
        (Metric.ball (0 : ℂ) (2 * R)) := (mv1_hi_cov R hφ_cd).const_mul b
    have hi_B : IntegrableOn (fun z : ℂ => φ z ^ 2) (Metric.ball (0 : ℂ) (2 * R)) :=
      (cont_of_sm (hφ_cd.pow 2)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * R)) |>.mono_set Metric.ball_subset_closedBall
    have hi_C : IntegrableOn (fun z : ℂ => (1 / 2 : ℝ) * φ z ^ 4) (Metric.ball (0 : ℂ) (2 * R)) :=
      (cont_of_sm (contDiff_const.mul (hφ_cd.pow 4))).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 (2 * R)) |>.mono_set Metric.ball_subset_closedBall
    have hAB_int : IntegrableOn (fun z : ℂ =>
        b * (‖covX0 (fun y => (φ y : ℂ)) z‖ ^ 2 + ‖covY0 (fun y => (φ y : ℂ)) z‖ ^ 2) - φ z ^ 2)
        (Metric.ball (0 : ℂ) (2 * R)) := hi_A.sub hi_B
    have hsum_int : IntegrableOn (fun z : ℂ =>
        ε ^ 2 * (b * (‖covX0 (fun y => (φ y : ℂ)) z‖ ^ 2 + ‖covY0 (fun y => (φ y : ℂ)) z‖ ^ 2) -
          φ z ^ 2 + ε ^ 2 * ((1 / 2 : ℝ) * φ z ^ 4)))
        (Metric.ball (0 : ℂ) (2 * R)) := (hAB_int.add (hi_C.const_mul (ε ^ 2))).const_mul (ε ^ 2)
    rw [integral_add hi_c hsum_int, integral_const_mul,
        integral_add hAB_int (hi_C.const_mul (ε ^ 2)),
        integral_sub hi_A hi_B, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hEu, hEw] at hle
  have hεC : ε ^ 2 * C_val < (1 - b) / 8 := by
    rw [hε_sq, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hneg : A_val - B_val + ε ^ 2 * C_val < 0 := by linarith
  have : ε ^ 2 * (A_val - B_val + ε ^ 2 * C_val) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_pos hε_pos) hneg
  linarith

end GeoMV1
