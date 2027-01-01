import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.VortexInsert

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy

/-- Smooth annulus energy of `coreCut`: on `‖z - x‖ ∈ [1/(2K), 1/K]`, `dx g² + dy g² ≤ 32 C_r² K²`
    and the ball `B(x, 1/K)` has area `π / K²`. -/
lemma coreCut_grad_sq_integral {C_r K : ℝ} (hK : 0 < K) (hCr : ∀ u, |deriv ramp u| ≤ C_r) (x : ℂ) :
    ∫ z : ℂ, (dx (coreCut K x) z ^ 2 + dy (coreCut K x) z ^ 2) ≤ 32 * Real.pi * C_r ^ 2 := by
  have hS_meas : MeasurableSet (Metric.closedBall x (1 / K)) := measurableSet_closedBall
  have hvol : (volume (Metric.closedBall x (1 / K))).toReal = Real.pi / K ^ 2 := by
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    simp; field_simp [hK.ne']
  have hsupp : ∀ z : ℂ, z ∉ Metric.closedBall x (1 / K) →
      dx (coreCut K x) z ^ 2 + dy (coreCut K x) z ^ 2 = 0 := fun z hz => by
    have hgt : 1 / K < ‖z - x‖ := by
      have := Metric.mem_closedBall.not.mp hz; rw [dist_eq_norm] at this; exact not_le.mp this
    have heq : coreCut K x =ᶠ[𝓝 z] fun _ => 1 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hgt)
        fun w hw => coreCut_one_of_ge hK x w hw.le
    have hdx0 : dx (coreCut K x) z = 0 := by
      have ht : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
        simpa only [Complex.ofReal_zero, add_zero] using (tendsto_const_nhds (x := z)).add (Complex.continuous_ofReal.tendsto 0)
      have h1 : (fun t : ℝ => coreCut K x (z + (t : ℂ))) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := ht.eventually heq
      dsimp [dx]; rw [h1.deriv_eq, deriv_const]
    have hdy0 : dy (coreCut K x) z = 0 := by
      have ht : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
          (tendsto_const_nhds (x := z)).add ((tendsto_const_nhds (x := Complex.I)).mul (Complex.continuous_ofReal.tendsto 0))
      have h1 : (fun t : ℝ => coreCut K x (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := ht.eventually heq
      dsimp [dy]; rw [h1.deriv_eq, deriv_const]
    rw [hdx0, hdy0]; ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hi : IntegrableOn (fun z => dx (coreCut K x) z ^ 2 + dy (coreCut K x) z ^ 2) (Metric.closedBall x (1 / K)) :=
    (((contDiff_dx (contDiff_coreCut hK x)).continuous.pow 2).add
      ((contDiff_dy (contDiff_coreCut hK x)).continuous.pow 2)).continuousOn.integrableOn_compact (isCompact_closedBall x (1 / K))
  have hle : ∫ z in Metric.closedBall x (1 / K), (dx (coreCut K x) z ^ 2 + dy (coreCut K x) z ^ 2) ≤
      ∫ _z in Metric.closedBall x (1 / K), 32 * C_r ^ 2 * K ^ 2 :=
    setIntegral_mono_on hi (integrableOn_const measure_closedBall_lt_top.ne) hS_meas fun z _ => by
      have ⟨hx, hy⟩ := coreCut_grad_bound hK hCr x z
      have hCr_nn : 0 ≤ C_r := (abs_nonneg _).trans (hCr 0)
      have hx2 : dx (coreCut K x) z ^ 2 ≤ (4 * C_r * K) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      have hy2 : dy (coreCut K x) z ^ 2 ≤ (4 * C_r * K) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      linarith only [hx2, hy2, show (4 * C_r * K) ^ 2 + (4 * C_r * K) ^ 2 = 32 * C_r ^ 2 * K ^ 2 by ring]
  rw [setIntegral_const, smul_eq_mul, Measure.real, hvol] at hle
  calc _ ≤ Real.pi / K ^ 2 * (32 * C_r ^ 2 * K ^ 2) := hle
    _ = 32 * Real.pi * C_r ^ 2 := by field_simp [hK.ne']

private lemma norm_polar_symm {p : ℝ × ℝ} (hp1 : 0 < p.1) : ‖Complex.polarCoord.symm p‖ = p.1 := by
  rw [Complex.polarCoord_symm_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp1.le]
  have hc : ‖(Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I‖ = 1 := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, Complex.norm_exp_ofReal_mul_I]
  rw [hc, mul_one]

/-- Polar integral of `r⁻²` over the annulus `a ≤ ‖z - x‖ ≤ b` equals `2 π log (b / a)`. -/
lemma integral_inv_norm_sq_annulus (x : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ z in {z : ℂ | a ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ b}, (‖z - x‖ ^ 2)⁻¹ = 2 * Real.pi * Real.log (b / a) := by
  have hshift : ∫ z in {z : ℂ | a ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ b}, (‖z - x‖ ^ 2)⁻¹ =
      ∫ w in {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b}, (‖w‖ ^ 2)⁻¹ := by
    have := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun w : ℂ => ({w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b}).indicator (fun u => (‖u‖ ^ 2)⁻¹) w) (-x)
    rw [← integral_indicator (show MeasurableSet {z : ℂ | a ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ b} from
          (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const) |>.measurableSet),
        ← integral_indicator (show MeasurableSet {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} from
          (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const) |>.measurableSet)]
    simpa [sub_eq_add_neg, Set.indicator] using this
  rw [hshift]
  have hpol := Complex.integral_comp_polarCoord_symm
    (f := fun w : ℂ => ({w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b}).indicator (fun u => (‖u‖ ^ 2)⁻¹) w)
  rw [← integral_indicator (show MeasurableSet {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} from
        (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const) |>.measurableSet),
      ← hpol]
  rw [show ∫ p in polarCoord.target, p.1 • ({w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b}).indicator (fun u => (‖u‖ ^ 2)⁻¹) (Complex.polarCoord.symm p) =
      ∫ p in Set.Icc a b ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1⁻¹ from by
    have hrew : Set.EqOn
        (fun p : ℝ × ℝ => p.1 • ({w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b}).indicator (fun u => (‖u‖ ^ 2)⁻¹) (Complex.polarCoord.symm p))
        (Set.indicator (Set.Icc a b ×ˢ Set.Ioo (-Real.pi) Real.pi) fun p => p.1⁻¹) polarCoord.target := by
      intro p hp
      have hp1 : 0 < p.1 := hp.1
      have hnp : ‖Complex.polarCoord.symm p‖ = p.1 := norm_polar_symm hp1
      by_cases hmem : a ≤ p.1 ∧ p.1 ≤ b
      · have h1 : Complex.polarCoord.symm p ∈ {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} := by
          change a ≤ ‖Complex.polarCoord.symm p‖ ∧ ‖Complex.polarCoord.symm p‖ ≤ b; rwa [hnp]
        have h2 : p ∈ Set.Icc a b ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hmem, hp.2⟩
        dsimp only
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, smul_eq_mul, hnp]
        field_simp [hp1.ne']
      · have h1 : Complex.polarCoord.symm p ∉ {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} := by
          change ¬(a ≤ ‖Complex.polarCoord.symm p‖ ∧ ‖Complex.polarCoord.symm p‖ ≤ b); rwa [hnp]
        have h2 : p ∉ Set.Icc a b ×ˢ Set.Ioo (-Real.pi) Real.pi := fun hm => hmem hm.1
        dsimp only
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, smul_zero]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hrew,
        setIntegral_indicator (measurableSet_Icc.prod measurableSet_Ioo)]
    rw [Set.inter_eq_right.mpr (show Set.Icc a b ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target from
      fun p hp => ⟨lt_of_lt_of_le ha hp.1.1, hp.2⟩)]]
  have h1d : ∫ r in Set.Icc a b, r⁻¹ = Real.log (b / a) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
        integral_inv_of_pos ha (lt_of_lt_of_le ha hab)]
  have hprod : ∫ p in Set.Icc a b ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1⁻¹ =
      (∫ r in Set.Icc a b, r⁻¹) * (∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    rw [Measure.volume_eq_prod]
    simpa only [mul_one] using
      MeasureTheory.setIntegral_prod_mul (f := fun r : ℝ => r⁻¹) (g := fun _ : ℝ => (1 : ℝ))
        (Set.Icc a b) (Set.Ioo (-Real.pi) Real.pi)
  have hθ : (∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith only [Real.pi_pos])]; ring
  rw [hprod, h1d, hθ]; ring

/-- Polar integral of `r⁻¹` over the ball `‖z - x‖ ≤ R` equals `2 π R`. -/
lemma integral_inv_norm_ball (x : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ z in Metric.closedBall x R, (‖z - x‖)⁻¹ = 2 * Real.pi * R := by
  have hshift : ∫ z in Metric.closedBall x R, (‖z - x‖)⁻¹ = ∫ w in Metric.closedBall (0 : ℂ) R, (‖w‖)⁻¹ := by
    have := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun w : ℂ => (Metric.closedBall (0 : ℂ) R).indicator (fun u => (‖u‖)⁻¹) w) (-x)
    rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
    simpa [sub_eq_add_neg, Set.indicator, Metric.mem_closedBall, dist_eq_norm] using this
  rw [hshift, ← integral_indicator measurableSet_closedBall,
      ← Complex.integral_comp_polarCoord_symm]
  rw [show ∫ p in polarCoord.target, p.1 • (Metric.closedBall (0 : ℂ) R).indicator (fun u => (‖u‖)⁻¹) (Complex.polarCoord.symm p) =
      ∫ p in Set.Ioc 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) from by
    have hrew : Set.EqOn
        (fun p : ℝ × ℝ => p.1 • (Metric.closedBall (0 : ℂ) R).indicator (fun u => (‖u‖)⁻¹) (Complex.polarCoord.symm p))
        (Set.indicator (Set.Ioc 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi) fun _ => (1 : ℝ)) polarCoord.target := by
      intro p hp
      have hp1 : 0 < p.1 := hp.1
      have hnp : ‖Complex.polarCoord.symm p‖ = p.1 := norm_polar_symm hp1
      by_cases hle : p.1 ≤ R
      · have h1 : Complex.polarCoord.symm p ∈ Metric.closedBall (0 : ℂ) R := by
          rw [Metric.mem_closedBall, dist_zero_right, hnp]; exact hle
        have h2 : p ∈ Set.Ioc 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp1, hle⟩, hp.2⟩
        dsimp only
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, smul_eq_mul, hnp, mul_inv_cancel₀ hp1.ne']
      · have h1 : Complex.polarCoord.symm p ∉ Metric.closedBall (0 : ℂ) R := by
          rw [Metric.mem_closedBall, dist_zero_right, hnp]; exact hle
        have h2 : p ∉ Set.Ioc 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi := fun hm => hle hm.1.2
        dsimp only
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, smul_zero]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hrew,
        setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    rw [Set.inter_eq_right.mpr (show Set.Ioc 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target from
      fun p hp => ⟨hp.1.1, hp.2⟩)]]
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith only [hR]),
      ENNReal.toReal_ofReal (by linarith only [Real.pi_pos])]
  ring

/-- Polar integral of `r⁻⁴` over the exterior `‖z - x‖ ≥ R` equals `π / R²`. -/
lemma integral_inv_norm_four_ext (x : ℂ) {R : ℝ} (hR : 0 < R) :
    ∫ z in {z : ℂ | R ≤ ‖z - x‖}, (‖z - x‖ ^ 4)⁻¹ = Real.pi / R ^ 2 := by
  have hshift : ∫ z in {z : ℂ | R ≤ ‖z - x‖}, (‖z - x‖ ^ 4)⁻¹ = ∫ w in {w : ℂ | R ≤ ‖w‖}, (‖w‖ ^ 4)⁻¹ := by
    have := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun w : ℂ => ({w : ℂ | R ≤ ‖w‖}).indicator (fun u => (‖u‖ ^ 4)⁻¹) w) (-x)
    have hm1 : MeasurableSet {z : ℂ | R ≤ ‖z - x‖} :=
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
    have hm2 : MeasurableSet {w : ℂ | R ≤ ‖w‖} :=
      (isClosed_le continuous_const continuous_norm).measurableSet
    rw [← integral_indicator hm1, ← integral_indicator hm2]
    simpa [sub_eq_add_neg, Set.indicator] using this
  rw [hshift, ← integral_indicator (isClosed_le continuous_const continuous_norm).measurableSet,
      ← Complex.integral_comp_polarCoord_symm]
  rw [show ∫ p in polarCoord.target, p.1 • ({w : ℂ | R ≤ ‖w‖}).indicator (fun u => (‖u‖ ^ 4)⁻¹) (Complex.polarCoord.symm p) =
      ∫ p in Set.Ici R ×ˢ Set.Ioo (-Real.pi) Real.pi, (p.1 ^ 3)⁻¹ from by
    have hrew : Set.EqOn
        (fun p : ℝ × ℝ => p.1 • ({w : ℂ | R ≤ ‖w‖}).indicator (fun u => (‖u‖ ^ 4)⁻¹) (Complex.polarCoord.symm p))
        (Set.indicator (Set.Ici R ×ˢ Set.Ioo (-Real.pi) Real.pi) fun p => (p.1 ^ 3)⁻¹) polarCoord.target := by
      intro p hp
      have hp1 : 0 < p.1 := hp.1
      have hnp : ‖Complex.polarCoord.symm p‖ = p.1 := norm_polar_symm hp1
      by_cases hge : R ≤ p.1
      · have h1 : Complex.polarCoord.symm p ∈ {w : ℂ | R ≤ ‖w‖} := by
          change R ≤ ‖Complex.polarCoord.symm p‖; rwa [hnp]
        have h2 : p ∈ Set.Ici R ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hge, hp.2⟩
        dsimp only
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, smul_eq_mul, hnp]
        field_simp [hp1.ne']
      · have h1 : Complex.polarCoord.symm p ∉ {w : ℂ | R ≤ ‖w‖} := by
          change ¬(R ≤ ‖Complex.polarCoord.symm p‖); rwa [hnp]
        have h2 : p ∉ Set.Ici R ×ˢ Set.Ioo (-Real.pi) Real.pi := fun hm => hge hm.1
        dsimp only
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, smul_zero]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hrew,
        setIntegral_indicator (measurableSet_Ici.prod measurableSet_Ioo)]
    rw [Set.inter_eq_right.mpr (show Set.Ici R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target from
      fun p hp => ⟨lt_of_lt_of_le hR hp.1, hp.2⟩)]]
  have h1d : ∫ r in Set.Ioi R, r ^ (-3 : ℝ) = (2 * R ^ 2)⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hR]
    have h1 : (-3 : ℝ) + 1 = -2 := by norm_num
    rw [h1, Real.rpow_neg hR.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hR.ne']
  have hr_eq : ∫ r in Set.Ici R, (r ^ 3)⁻¹ = (2 * R ^ 2)⁻¹ := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi, ← h1d]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by
      have hp : 0 < r := hR.trans hr
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp.le, Real.rpow_natCast]
  have hprod : ∫ p in Set.Ici R ×ˢ Set.Ioo (-Real.pi) Real.pi, (p.1 ^ 3)⁻¹ =
      (∫ r in Set.Ici R, (r ^ 3)⁻¹) * (∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    rw [Measure.volume_eq_prod]
    simpa only [mul_one] using
      MeasureTheory.setIntegral_prod_mul (f := fun r : ℝ => (r ^ 3)⁻¹) (g := fun _ : ℝ => (1 : ℝ))
        (Set.Ici R) (Set.Ioo (-Real.pi) Real.pi)
  have hθ : (∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith only [Real.pi_pos])]; ring
  rw [hprod, hr_eq, hθ]
  field_simp [hR.ne']

/-- Pointwise bound on `etaX` and `etaY`. -/
lemma eta_sq_eq (x z : ℂ) (h : z ≠ x) : etaX x z ^ 2 + etaY x z ^ 2 = (‖z - x‖ ^ 2)⁻¹ := by
  dsimp [etaX, etaY]
  have hns : (z.re - x.re) ^ 2 + (z.im - x.im) ^ 2 = ‖z - x‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hpos : 0 < ‖z - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  field_simp [hpos.ne']
  have h1 : (z.im - x.im) ^ 2 + (z.re - x.re) ^ 2 = ‖z - x‖ ^ 2 := by linarith only [hns]
  have hp : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [h1]; field_simp [hp.ne']

lemma eta_diff_sq_eq (x y z : ℂ) (hx : z ≠ x) (hy : z ≠ y) :
    (etaX x z - etaX y z) ^ 2 + (etaY x z - etaY y z) ^ 2 =
      ‖x - y‖ ^ 2 / (‖z - x‖ ^ 2 * ‖z - y‖ ^ 2) := by
  dsimp [etaX, etaY]
  have hnx : (z.re - x.re) ^ 2 + (z.im - x.im) ^ 2 = ‖z - x‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hny : (z.re - y.re) ^ 2 + (z.im - y.im) ^ 2 = ‖z - y‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hnxy : (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 = ‖x - y‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hpx : 0 < ‖z - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hpy : 0 < ‖z - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
  have hring : (-(z.im - x.im) * ‖z - y‖ ^ 2 - -(z.im - y.im) * ‖z - x‖ ^ 2) ^ 2 +
      ((z.re - x.re) * ‖z - y‖ ^ 2 - (z.re - y.re) * ‖z - x‖ ^ 2) ^ 2 =
      ((x.re - y.re) ^ 2 + (x.im - y.im) ^ 2) * (‖z - x‖ ^ 2 * ‖z - y‖ ^ 2) := by
    rw [← hnx, ← hny]; ring
  have hlhs : (-(z.im - x.im) / ‖z - x‖ ^ 2 - -(z.im - y.im) / ‖z - y‖ ^ 2) ^ 2 +
      ((z.re - x.re) / ‖z - x‖ ^ 2 - (z.re - y.re) / ‖z - y‖ ^ 2) ^ 2 =
      ((-(z.im - x.im) * ‖z - y‖ ^ 2 - -(z.im - y.im) * ‖z - x‖ ^ 2) ^ 2 +
        ((z.re - x.re) * ‖z - y‖ ^ 2 - (z.re - y.re) * ‖z - x‖ ^ 2) ^ 2) /
      (‖z - x‖ ^ 2 * ‖z - y‖ ^ 2) ^ 2 := by
    have hx1 : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hy1 : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    field_simp [hx1.ne', hy1.ne']
  rw [hlhs, hring, hnxy]
  have hx1 : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hy1 : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  field_simp [hx1.ne', hy1.ne']

private lemma vb_add_sq (a : ℝ) : HasDerivAt (fun t : ℝ => (a + t) ^ 2) (2 * a) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => a + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add a
  have h2 : HasDerivAt (fun t : ℝ => (a + t) * (a + t)) (1 * (a + 0) + (a + 0) * 1) 0 := h1.mul h1
  exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => sq (a + t))).congr_deriv (by ring)

private lemma vb_ramp_comp_at {f : ℝ → ℝ} {df x0 : ℝ} (hf : HasDerivAt f df x0) :
    HasDerivAt (fun t : ℝ => ramp (f t)) (deriv ramp (f x0) * df) x0 :=
  ((contDiff_ramp.differentiable smTop_ne_zero (f x0)).hasDerivAt).comp x0 hf

private lemma vb_ramp_comp {f : ℝ → ℝ} {df : ℝ} (hf : HasDerivAt f df 0) :
    HasDerivAt (fun t : ℝ => ramp (f t)) (deriv ramp (f 0) * df) 0 :=
  vb_ramp_comp_at hf

/-- Divergence of `g² * η` vanishes outside the `1/K`-annulus and integrates to `±2π` against a
    constant value! -/
lemma div_coreCut_sq_eta {K : ℝ} (hK : 0 < K) (x z : ℂ) :
    let v₁ : ℂ → ℝ := fun w => coreCut K x w ^ 2 * etaX x w
    let v₂ : ℂ → ℝ := fun w => coreCut K x w ^ 2 * etaY x w
    dx v₂ z - dy v₁ z =
      if z = x then 0 else 2 * coreCut K x z *
        (dx (coreCut K x) z * etaY x z - dy (coreCut K x) z * etaX x z) := by
  intro v₁ v₂
  by_cases h : ‖z - x‖ < 1 / (2 * K)
  · have hq1 : v₁ =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds h)
        fun w hw => by dsimp [v₁]; rw [coreCut_zero_of_le hK x w hw.le]; ring
    have hq2 : v₂ =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds h)
        fun w hw => by dsimp [v₂]; rw [coreCut_zero_of_le hK x w hw.le]; ring
    have htx : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa only [Complex.ofReal_zero, add_zero] using (tendsto_const_nhds (x := z)).add (Complex.continuous_ofReal.tendsto 0)
    have hty : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
        (tendsto_const_nhds (x := z)).add ((tendsto_const_nhds (x := Complex.I)).mul (Complex.continuous_ofReal.tendsto 0))
    have e1 : (fun t : ℝ => v₂ (z + (t : ℂ))) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := hq2.comp_tendsto htx
    have e2 : (fun t : ℝ => v₁ (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := hq1.comp_tendsto hty
    have hd1 : dx v₂ z = 0 := by have := e1.deriv_eq; simpa [dx, Function.comp_def] using this
    have hd2 : dy v₁ z = 0 := by have := e2.deriv_eq; simpa [dy, Function.comp_def] using this
    rw [hd1, hd2, sub_zero]
    split_ifs; rfl; rw [coreCut_zero_of_le hK x z h.le]; ring
  · push Not at h
    have hne : z ≠ x := fun heq => by rw [heq, sub_self, norm_zero] at h; linarith only [h, show (0 : ℝ) < 1 / (2 * K) by positivity]
    rw [ite_eq_right hne]
    have hr_pos : 0 < ‖z - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hns : (z.re - x.re) ^ 2 + (z.im - x.im) ^ 2 = ‖z - x‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have hdgx : HasDerivAt (fun t : ℝ => coreCut K x (z + (t : ℂ))) (dx (coreCut K x) z) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => z + (t : ℂ)) (1 : ℂ) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
      have hfd : HasFDerivAt (coreCut K x) (fderiv ℝ (coreCut K x) z) (z + ((0 : ℝ) : ℂ)) := by
        simpa using ((contDiff_coreCut hK x).differentiable smTop_ne_zero z).hasFDerivAt
      exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd hlin).congr_deriv
        (dx_eq_fderiv ((contDiff_coreCut hK x).differentiable smTop_ne_zero z)).symm
    have hdgy : HasDerivAt (fun t : ℝ => coreCut K x (z + Complex.I * (t : ℂ))) (dy (coreCut K x) z) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z
      have hfd : HasFDerivAt (coreCut K x) (fderiv ℝ (coreCut K x) z) (z + Complex.I * ((0 : ℝ) : ℂ)) := by
        simpa using ((contDiff_coreCut hK x).differentiable smTop_ne_zero z).hasFDerivAt
      exact (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd hlin).congr_deriv
        (dy_eq_fderiv ((contDiff_coreCut hK x).differentiable smTop_ne_zero z)).symm
    have hdx_ex : HasDerivAt (fun t : ℝ => etaY x (z + (t : ℂ)))
        ((‖z - x‖ ^ 2 - 2 * (z.re - x.re) ^ 2) / (‖z - x‖ ^ 2) ^ 2) 0 := by
      have h1 : (fun t : ℝ => etaY x (z + (t : ℂ))) =
          fun t => (z.re - x.re + t) / ((z.re - x.re + t) ^ 2 + (z.im - x.im) ^ 2) := funext fun t => by
        dsimp [etaY]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring
      rw [h1]
      have hnum : HasDerivAt (fun t : ℝ => z.re - x.re + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.re - x.re)
      have hden : HasDerivAt (fun t : ℝ => (z.re - x.re + t) ^ 2 + (z.im - x.im) ^ 2) (2 * (z.re - x.re)) 0 :=
        (vb_add_sq (z.re - x.re)).add_const _
      have hd := hnum.div hden (by simpa [hns] using hr_pos.ne')
      exact hd.congr_deriv (by simp only [add_zero, hns]; ring)
    have hdy_ey : HasDerivAt (fun t : ℝ => etaX x (z + Complex.I * (t : ℂ)))
        ((-(‖z - x‖ ^ 2) + 2 * (z.im - x.im) ^ 2) / (‖z - x‖ ^ 2) ^ 2) 0 := by
      have h1 : (fun t : ℝ => etaX x (z + Complex.I * (t : ℂ))) =
          fun t => -(z.im - x.im + t) / ((z.re - x.re) ^ 2 + (z.im - x.im + t) ^ 2) := funext fun t => by
        dsimp [etaX]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring
      rw [h1]
      have hnum : HasDerivAt (fun t : ℝ => -(z.im - x.im + t)) (-1) 0 := by
        have h0 : HasDerivAt (fun t : ℝ => z.im - x.im + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.im - x.im)
        exact h0.neg
      have hden : HasDerivAt (fun t : ℝ => (z.re - x.re) ^ 2 + (z.im - x.im + t) ^ 2) (2 * (z.im - x.im)) 0 :=
        (vb_add_sq (z.im - x.im)).const_add _
      have hd := hnum.div hden (by simpa [hns] using hr_pos.ne')
      exact hd.congr_deriv (by simp only [add_zero, hns]; ring)
    have hd_v2 : HasDerivAt (fun t : ℝ => v₂ (z + (t : ℂ)))
        (2 * coreCut K x z * dx (coreCut K x) z * etaY x z +
          coreCut K x z ^ 2 * ((‖z - x‖ ^ 2 - 2 * (z.re - x.re) ^ 2) / (‖z - x‖ ^ 2) ^ 2)) 0 := by
      have h := (hdgx.mul hdgx).mul hdx_ex
      have h' : HasDerivAt (fun t : ℝ => (coreCut K x (z + (t : ℂ)) * coreCut K x (z + (t : ℂ))) * etaY x (z + (t : ℂ))) _ 0 := h
      exact (h'.congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp [v₂]; ring)).congr_deriv (by
        simp only [Pi.mul_apply, Complex.ofReal_zero, add_zero]; ring)
    have hd_v1 : HasDerivAt (fun t : ℝ => v₁ (z + Complex.I * (t : ℂ)))
        (2 * coreCut K x z * dy (coreCut K x) z * etaX x z +
          coreCut K x z ^ 2 * ((-(‖z - x‖ ^ 2) + 2 * (z.im - x.im) ^ 2) / (‖z - x‖ ^ 2) ^ 2)) 0 := by
      have h := (hdgy.mul hdgy).mul hdy_ey
      have h' : HasDerivAt (fun t : ℝ => (coreCut K x (z + Complex.I * (t : ℂ)) * coreCut K x (z + Complex.I * (t : ℂ))) * etaX x (z + Complex.I * (t : ℂ))) _ 0 := h
      exact (h'.congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp [v₁]; ring)).congr_deriv (by
        simp only [Pi.mul_apply, Complex.ofReal_zero, mul_zero, add_zero]; ring)
    rw [show dx v₂ z = _ from hd_v2.deriv, show dy v₁ z = _ from hd_v1.deriv]
    have hharm : (‖z - x‖ ^ 2 - 2 * (z.re - x.re) ^ 2) - (-(‖z - x‖ ^ 2) + 2 * (z.im - x.im) ^ 2) = 0 := by
      linarith only [hns]
    have hdiv0 : (‖z - x‖ ^ 2 - 2 * (z.re - x.re) ^ 2) / (‖z - x‖ ^ 2) ^ 2 -
        (-(‖z - x‖ ^ 2) + 2 * (z.im - x.im) ^ 2) / (‖z - x‖ ^ 2) ^ 2 = 0 := by
      rw [← sub_div, hharm, zero_div]
    nlinarith only [hdiv0]

/-- Integral of `div(g² η)` over `ℂ` equals `2 π`! (Direct radial FTC in polar coordinates.) -/
lemma integral_div_coreCut_sq_eta {K : ℝ} (hK : 0 < K) (x : ℂ) :
    ∫ z : ℂ, (dx (fun w => coreCut K x w ^ 2 * etaY x w) z -
      dy (fun w => coreCut K x w ^ 2 * etaX x w) z) = 2 * Real.pi := by
  let a : ℝ := (1 / (2 * K)) ^ 2
  let d : ℝ := (1 / K) ^ 2 - a
  have hd_pos : 0 < d := by
    have : d = 3 / (4 * K ^ 2) := by dsimp [d, a]; field_simp [hK.ne']; ring
    rw [this]; positivity
  let φ : ℝ → ℝ := fun r => ramp ((r ^ 2 - a) / d)
  have hφ_cd : ContDiff ℝ smTop φ := contDiff_ramp.comp (((contDiff_id.pow 2).sub contDiff_const).div_const d)
  have hpt : ∀ z : ℂ, (dx (fun w => coreCut K x w ^ 2 * etaY x w) z -
      dy (fun w => coreCut K x w ^ 2 * etaX x w) z) =
      if z = x then 0 else 2 * φ ‖z - x‖ * deriv φ ‖z - x‖ / ‖z - x‖ := fun z => by
    rw [div_coreCut_sq_eta hK x z]
    split_ifs with h
    · rfl
    · have hr_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      have hlin_sq : HasDerivAt (fun t : ℝ => (‖z + (t : ℂ) - x‖ ^ 2 - a) / d) (2 * (z.re - x.re) / d) 0 := by
        have h1 : (fun t : ℝ => (‖z + (t : ℂ) - x‖ ^ 2 - a) / d) =
            fun t : ℝ => (((z.re - x.re + t) ^ 2 + (z.im - x.im) ^ 2) - a) / d := funext fun t => by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring
        rw [h1]
        exact (((vb_add_sq (z.re - x.re)).add_const _).sub_const _).div_const d
      have hlin_sq_y : HasDerivAt (fun t : ℝ => (‖z + Complex.I * (t : ℂ) - x‖ ^ 2 - a) / d) (2 * (z.im - x.im) / d) 0 := by
        have h1 : (fun t : ℝ => (‖z + Complex.I * (t : ℂ) - x‖ ^ 2 - a) / d) =
            fun t : ℝ => (((z.re - x.re) ^ 2 + (z.im - x.im + t) ^ 2) - a) / d := funext fun t => by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]; ring
        rw [h1]
        exact (((vb_add_sq (z.im - x.im)).const_add _).sub_const _).div_const d
      have hd_φ_r : deriv φ ‖z - x‖ = deriv ramp ((‖z - x‖ ^ 2 - a) / d) * (2 * ‖z - x‖ / d) := by
        have hs1 : HasDerivAt (fun r : ℝ => r * r) (2 * ‖z - x‖) ‖z - x‖ :=
          ((hasDerivAt_id ‖z - x‖).mul (hasDerivAt_id ‖z - x‖)).congr_deriv (by simp [two_mul])
        have hs2 : HasDerivAt (fun r : ℝ => (r ^ 2 - a) / d) (2 * ‖z - x‖ / d) ‖z - x‖ :=
          ((hs1.congr_of_eventuallyEq (Eventually.of_forall fun r => sq r)).sub_const a).div_const d
        exact (vb_ramp_comp_at hs2).deriv
      have hdx_c : dx (coreCut K x) z = deriv ramp ((‖z - x‖ ^ 2 - a) / d) * (2 * (z.re - x.re) / d) := by
        have hc := vb_ramp_comp hlin_sq
        dsimp [dx, coreCut]
        rw [hc.deriv]; simp only [Complex.ofReal_zero, add_zero]
      have hdy_c : dy (coreCut K x) z = deriv ramp ((‖z - x‖ ^ 2 - a) / d) * (2 * (z.im - x.im) / d) := by
        have hc := vb_ramp_comp hlin_sq_y
        dsimp [dy, coreCut]
        rw [hc.deriv]; simp only [Complex.ofReal_zero, mul_zero, add_zero]
      have hsq : (z.re - x.re) ^ 2 + (z.im - x.im) ^ 2 = ‖z - x‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      rw [hdx_c, hdy_c, hd_φ_r]; dsimp [etaX, etaY, coreCut, φ]
      have hrw : (2 ^ 2 * ‖z - x‖ ^ 2 * K ^ 2 - 1) / (2 ^ 2 - 1) = (‖z - x‖ ^ 2 - a) / d := by
        dsimp [a, d]; field_simp [hK.ne']
      field_simp [hr_pos.ne', hd_pos.ne']
      rw [hrw, show (z.re - x.re) ^ 2 - -(z.im - x.im) ^ 2 = ‖z - x‖ ^ 2 by linarith only [hsq]]
      ring
  simp_rw [hpt]
  have hshift : ∫ z : ℂ, (if z = x then (0 : ℝ) else 2 * φ ‖z - x‖ * deriv φ ‖z - x‖ / ‖z - x‖) =
      ∫ w : ℂ, (if w = 0 then (0 : ℝ) else 2 * φ ‖w‖ * deriv φ ‖w‖ / ‖w‖) := by
    have h0 := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun w : ℂ => if w = 0 then (0 : ℝ) else 2 * φ ‖w‖ * deriv φ ‖w‖ / ‖w‖) (-x)
    have heq : (fun z : ℂ => if z = x then (0 : ℝ) else 2 * φ ‖z - x‖ * deriv φ ‖z - x‖ / ‖z - x‖) =
        fun z : ℂ => if z + -x = 0 then (0 : ℝ) else 2 * φ ‖z + -x‖ * deriv φ ‖z + -x‖ / ‖z + -x‖ :=
      funext fun z => by
        rw [show z + -x = z - x from (sub_eq_add_neg z x).symm]
        by_cases h : z = x <;> simp [h, sub_eq_zero]
    rw [heq]; exact h0
  rw [hshift, ← Complex.integral_comp_polarCoord_symm]
  have hrew : Set.EqOn
      (fun p : ℝ × ℝ => p.1 • (if Complex.polarCoord.symm p = 0 then (0 : ℝ) else 2 * φ ‖Complex.polarCoord.symm p‖ * deriv φ ‖Complex.polarCoord.symm p‖ / ‖Complex.polarCoord.symm p‖))
      (Set.indicator (Set.Icc (1 / (2 * K)) (1 / K) ×ˢ Set.Ioo (-Real.pi) Real.pi) fun p => 2 * φ p.1 * deriv φ p.1)
      polarCoord.target := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hnp : ‖Complex.polarCoord.symm p‖ = p.1 := norm_polar_symm hp1
    have hne : Complex.polarCoord.symm p ≠ 0 := norm_pos_iff.mp (by rwa [hnp])
    dsimp only
    rw [ite_eq_right hne, hnp, smul_eq_mul, mul_div_cancel₀ _ hp1.ne']
    by_cases hmem : p.1 ∈ Set.Icc (1 / (2 * K)) (1 / K)
    · rw [Set.indicator_of_mem (show p ∈ Set.Icc (1 / (2 * K)) (1 / K) ×ˢ Set.Ioo (-Real.pi) Real.pi from ⟨hmem, hp.2⟩)]
    · rw [Set.indicator_of_notMem (show p ∉ Set.Icc (1 / (2 * K)) (1 / K) ×ˢ Set.Ioo (-Real.pi) Real.pi from fun hm => hmem hm.1)]
      have hd0 : deriv φ p.1 = 0 := by
        by_cases hlt : p.1 < 1 / (2 * K)
        · have heq : φ =ᶠ[𝓝 p.1] fun _ => 0 :=
            Filter.eventually_of_mem (Ioo_mem_nhds hp1 hlt) fun r hr => by
              apply ramp_zero_of_nonpos
              exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by nlinarith only [hr.1, hr.2, show (0 : ℝ) < 1 / (2 * K) by positivity])) hd_pos.le
          rw [heq.deriv_eq, deriv_const]
        · have hgt : 1 / K < p.1 := lt_of_not_ge fun hle => hmem ⟨not_lt.mp hlt, hle⟩
          have heq : φ =ᶠ[𝓝 p.1] fun _ => 1 :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun r hr => by
              apply ramp_one_of_ge_one; rw [one_le_div hd_pos]
              have hsq : (1 / K) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hr.le 2
              dsimp [d]; linarith only [hsq]
          rw [heq.deriv_eq, deriv_const]
      rw [hd0, mul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hrew,
      setIntegral_indicator (measurableSet_Icc.prod measurableSet_Ioo)]
  have hsub : polarCoord.target ∩ (Set.Icc (1 / (2 * K)) (1 / K) ×ˢ Set.Ioo (-Real.pi) Real.pi) =
      Set.Icc (1 / (2 * K)) (1 / K) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
    Set.inter_eq_right.mpr (show Set.Icc (1 / (2 * K)) (1 / K) ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target from
      fun p hp => ⟨lt_of_lt_of_le (by positivity) hp.1.1, hp.2⟩)
  rw [hsub]
  have hf_c : Continuous (fun r : ℝ => 2 * φ r * deriv φ r) :=
    (continuous_const.mul hφ_cd.continuous).mul (hφ_cd.continuous_deriv one_le_smTop)
  have hprod : ∫ p in Set.Icc (1 / (2 * K)) (1 / K) ×ˢ Set.Ioo (-Real.pi) Real.pi, 2 * φ p.1 * deriv φ p.1 =
      (∫ r in Set.Icc (1 / (2 * K)) (1 / K), 2 * φ r * deriv φ r) * (∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    rw [Measure.volume_eq_prod]
    simpa only [mul_one] using
      MeasureTheory.setIntegral_prod_mul (f := fun r : ℝ => 2 * φ r * deriv φ r) (g := fun _ : ℝ => (1 : ℝ))
        (Set.Icc (1 / (2 * K)) (1 / K)) (Set.Ioo (-Real.pi) Real.pi)
  have hθ : (∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith only [Real.pi_pos])]; ring
  rw [hprod, hθ, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show 1 / (2 * K) ≤ 1 / K by field_simp [hK.ne']; norm_num)]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1 / (2 * K)) (b := 1 / K)
    (f := fun r => φ r ^ 2) (f' := fun r => 2 * φ r * deriv φ r)
    (fun r _ => by
      have hd := (hφ_cd.differentiable smTop_ne_zero r).hasDerivAt
      exact ((hd.mul hd).congr_of_eventuallyEq (Eventually.of_forall fun s => sq (φ s))).congr_deriv (by ring))
    (hf_c.intervalIntegrable _ _)
  have hφ_lo : φ (1 / (2 * K)) = 0 := ramp_zero_of_nonpos (by dsimp [a]; simp)
  have hφ_hi : φ (1 / K) = 1 := ramp_one_of_ge_one (by dsimp [d]; rw [div_self hd_pos.ne'])
  rw [hftc, hφ_lo, hφ_hi]; ring

end GeoMovingDisc
