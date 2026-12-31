import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.LowGaussian

/-!
  Auxiliary Gaussian moment bound (LB6), 2D Fourier inversion positivity,
  and explicit radial C^2 bump convolution for EDGE-Public D1/paper.md section LB3.
-/

noncomputable section
namespace GeoSmoothMellin

open GeoCD MeasureTheory Set Filter Topology Real
open scoped BigOperators Classical ENNReal

/-- Exact hypothesis matching the frozen `aux` assumption of `GeoMellinStrainLowerBound`. -/
def AuxProp : Prop :=
  ∀ v : ℝ, 0 < v → ∃ f : ℂ → ℝ,
    ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) f ∧
    (∀ j k : ℕ, ∃ C : ℝ, ∀ z : ℂ, (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ j f z‖ ≤ C) ∧
    (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧
    (∀ z, f z ≤ Real.exp (-v * ‖z‖ ^ 2)) ∧
    (∀ p, p ≠ (0, 0) → f (latL p) = Real.exp (-v * ‖latL p‖ ^ 2)) ∧
    let FT := fun w : ℂ => ∫ z : ℂ, f z * Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im))
    (∀ w, 0 ≤ FT w) ∧ (∀ p, p ≠ (0, 0) → FT (dualL p) = 0)

/-- Volume-preserving equivalence between `ℂ` and `ℝ × ℝ`. -/
def cEquiv : ℂ ≃ᵐ ℝ × ℝ := Complex.measurableEquivRealProd

lemma cEquiv_mp : MeasurePreserving cEquiv volume volume :=
  Complex.volume_preserving_equiv_real_prod

/-- Gaussian 2D integral `∫ z : ℂ, exp (-v * ‖z‖^2) = π / v`. -/
lemma integral_gauss_C {v : ℝ} (hv : 0 < v) :
    ∫ z : ℂ, Real.exp (-v * ‖z‖ ^ 2) = Real.pi / v := by
  have h1 : ∫ z : ℂ, Real.exp (-v * ‖z‖ ^ 2) =
      ∫ p : ℝ × ℝ, Real.exp (-v * p.1 ^ 2) * Real.exp (-v * p.2 ^ 2) := by
    rw [← cEquiv_mp.integral_comp cEquiv.measurableEmbedding
      (fun p : ℝ × ℝ => Real.exp (-v * p.1 ^ 2) * Real.exp (-v * p.2 ^ 2))]
    congr 1; ext z
    simp only [cEquiv, Complex.measurableEquivRealProd_apply, ← Real.exp_add, Complex.sq_norm,
      Complex.normSq_apply]
    congr 1; ring
  rw [h1, Measure.volume_eq_prod]
  rw [MeasureTheory.integral_prod_mul (f := fun x : ℝ => Real.exp (-v * x ^ 2))
    (g := fun y : ℝ => Real.exp (-v * y ^ 2)), integral_gaussian v]
  rw [← sq, Real.sq_sqrt (div_nonneg Real.pi_pos.le hv.le)]

/-- Gaussian 2D second moment `∫ z : ℂ, ‖z‖^2 * exp (-v * ‖z‖^2) = π / v^2`. -/
lemma integral_sq_gauss_C {v : ℝ} (hv : 0 < v) :
    ∫ z : ℂ, ‖z‖ ^ 2 * Real.exp (-v * ‖z‖ ^ 2) = Real.pi / v ^ 2 := by
  have h1d : ∫ x : ℝ, x ^ 2 * Real.exp (-v * x ^ 2) = Real.sqrt (Real.pi / v) / (2 * v) := by
    have hderiv : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -x * Real.exp (-v * x ^ 2) / (2 * v))
        (x ^ 2 * Real.exp (-v * x ^ 2) - Real.exp (-v * x ^ 2) / (2 * v)) x := by
      intro x
      have he : HasDerivAt (fun x : ℝ => Real.exp (-v * x ^ 2)) (Real.exp (-v * x ^ 2) * (-2 * v * x)) x :=
        (((hasDerivAt_id x).pow 2).const_mul (-v)).exp.congr_deriv (by simp only [id_eq, Pi.pow_apply]; ring)
      exact (((hasDerivAt_id x).neg.mul he).div_const (2 * v)).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; field_simp [hv.ne']; ring)
    have hlim_top : Tendsto (fun x : ℝ => -x * Real.exp (-v * x ^ 2) / (2 * v)) atTop (𝓝 0) := by
      have hsub : ∀ x : ℝ, 1 ≤ x → |-x * Real.exp (-v * x ^ 2) / (2 * v)| ≤ 1 / (2 * v ^ 2 * x) := by
        intro x hx
        have he : v * x ^ 2 ≤ Real.exp (v * x ^ 2) := by linarith [Real.add_one_le_exp (v * x ^ 2)]
        have hxpos : 0 < x := by linarith
        rw [show -v * x ^ 2 = -(v * x ^ 2) by ring, Real.exp_neg, abs_div, abs_mul, abs_neg,
          abs_of_nonneg hxpos.le, abs_of_pos (inv_pos.mpr (Real.exp_pos _)),
          abs_of_pos (by linarith : 0 < 2 * v)]
        calc x * (Real.exp (v * x ^ 2))⁻¹ / (2 * v)
            ≤ x * (v * x ^ 2)⁻¹ / (2 * v) := by gcongr
          _ = 1 / (2 * v ^ 2 * x) := by field_simp [hv.ne', hxpos.ne']
      have hlim : Tendsto (fun x : ℝ => 1 / (2 * v ^ 2 * x)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * v ^ 2))
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_eq_abs]; exact hsub x hx
    have hlim_bot : Tendsto (fun x : ℝ => -x * Real.exp (-v * x ^ 2) / (2 * v)) atBot (𝓝 0) := by
      have := (hlim_top.comp tendsto_neg_atBot_atTop).neg
      simpa [Function.comp_def, neg_div] using this
    have hint1 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-v * x ^ 2)) := by
      have hdom := (integrable_exp_neg_mul_sq (half_pos hv)).const_mul (2 / v)
      refine hdom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have he : v * x ^ 2 / 2 ≤ Real.exp (v * x ^ 2 / 2) := by linarith [Real.add_one_le_exp (v * x ^ 2 / 2)]
      calc x ^ 2 * Real.exp (-v * x ^ 2)
          = (2 / v) * (v * x ^ 2 / 2) * Real.exp (-(v * x ^ 2 / 2)) * Real.exp (-(v / 2) * x ^ 2) := by
            rw [mul_assoc (2 / v * _), ← Real.exp_add]; field_simp [hv.ne']; ring_nf
        _ ≤ (2 / v) * Real.exp (v * x ^ 2 / 2) * Real.exp (-(v * x ^ 2 / 2)) * Real.exp (-(v / 2) * x ^ 2) := by
            gcongr
        _ = (2 / v) * Real.exp (-(v / 2) * x ^ 2) := by
            rw [mul_assoc (2 / v), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hint2 : Integrable (fun x : ℝ => Real.exp (-v * x ^ 2) / (2 * v)) :=
      (integrable_exp_neg_mul_sq hv).div_const (2 * v)
    have hftc := integral_of_hasDerivAt_of_tendsto hderiv (hint1.sub hint2) hlim_bot hlim_top
    rw [sub_self, integral_sub hint1 hint2, integral_div, integral_gaussian v] at hftc
    linarith
  have h1 : ∫ z : ℂ, ‖z‖ ^ 2 * Real.exp (-v * ‖z‖ ^ 2) =
      ∫ p : ℝ × ℝ, (p.1 ^ 2 * Real.exp (-v * p.1 ^ 2)) * Real.exp (-v * p.2 ^ 2) +
        Real.exp (-v * p.1 ^ 2) * (p.2 ^ 2 * Real.exp (-v * p.2 ^ 2)) := by
    rw [← cEquiv_mp.integral_comp cEquiv.measurableEmbedding]
    congr 1; ext z
    simp only [cEquiv, Complex.measurableEquivRealProd_apply, Complex.sq_norm, Complex.normSq_apply]
    have he : Real.exp (-v * (z.re * z.re + z.im * z.im)) =
        Real.exp (-v * z.re ^ 2) * Real.exp (-v * z.im ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he]; ring
  have hi_x2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-v * x ^ 2)) := by
    refine ((integrable_exp_neg_mul_sq (half_pos hv)).const_mul (2 / v)).mono' (by fun_prop)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have he : v * x ^ 2 / 2 ≤ Real.exp (v * x ^ 2 / 2) := by linarith [Real.add_one_le_exp (v * x ^ 2 / 2)]
    calc x ^ 2 * Real.exp (-v * x ^ 2)
        = (2 / v) * (v * x ^ 2 / 2) * Real.exp (-(v * x ^ 2 / 2)) * Real.exp (-(v / 2) * x ^ 2) := by
          rw [mul_assoc (2 / v * _), ← Real.exp_add]; field_simp [hv.ne']; ring_nf
      _ ≤ (2 / v) * Real.exp (v * x ^ 2 / 2) * Real.exp (-(v * x ^ 2 / 2)) * Real.exp (-(v / 2) * x ^ 2) := by gcongr
      _ = (2 / v) * Real.exp (-(v / 2) * x ^ 2) := by
          rw [mul_assoc (2 / v), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hi_g : Integrable (fun x : ℝ => Real.exp (-v * x ^ 2)) := integrable_exp_neg_mul_sq hv
  rw [h1, Measure.volume_eq_prod, integral_add (hi_x2.mul_prod hi_g) (hi_g.mul_prod hi_x2),
    MeasureTheory.integral_prod_mul (f := fun x : ℝ => x ^ 2 * Real.exp (-v * x ^ 2))
      (g := fun y : ℝ => Real.exp (-v * y ^ 2)),
    MeasureTheory.integral_prod_mul (f := fun x : ℝ => Real.exp (-v * x ^ 2))
      (g := fun y : ℝ => y ^ 2 * Real.exp (-v * y ^ 2)), h1d, integral_gaussian v]
  have hsq := Real.sq_sqrt (div_nonneg Real.pi_pos.le hv.le)
  calc Real.sqrt (Real.pi / v) / (2 * v) * Real.sqrt (Real.pi / v) +
        Real.sqrt (Real.pi / v) * (Real.sqrt (Real.pi / v) / (2 * v))
      = Real.sqrt (Real.pi / v) ^ 2 / v := by ring
    _ = (Real.pi / v) / v := by rw [hsq]
    _ = Real.pi / v ^ 2 := by rw [div_div, sq]

/-- Explicit 1D decay helper: `∫ (1 + |x|)^{-2} < ∞`. -/
private lemma integrable_inv_one_add_abs_sq :
    Integrable (fun x : ℝ => ((1 + |x|) ^ 2)⁻¹) := by
  have hpos : IntegrableOn (fun x : ℝ => ((1 + x) ^ 2)⁻¹) (Ioi 0) := by
    have h1 := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
    have hcomp : IntegrableOn (fun x : ℝ => (x + 1) ^ (-2 : ℝ)) (Ioi 0) := by
      have hpre : (fun x : ℝ => x + 1) ⁻¹' Ioi (1 : ℝ) = Ioi 0 := by ext x; simp
      have hmp : MeasurePreserving (fun x : ℝ => x + 1) volume volume :=
        ⟨measurable_add_const 1, map_add_right_eq_self volume 1⟩
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage (Homeomorph.addRight (1 : ℝ)).measurableEmbedding).mpr h1
    refine hcomp.congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp only
    have hxp : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    rw [show x + 1 = 1 + x by ring, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hxp.le, Real.rpow_natCast]
  have hpos' : IntegrableOn (fun x : ℝ => ((1 + |x|) ^ 2)⁻¹) (Ioi 0) :=
    hpos.congr_fun (fun x hx => by rw [abs_of_pos (Set.mem_Ioi.mp hx)]) measurableSet_Ioi
  have hneg' : IntegrableOn (fun x : ℝ => ((1 + |x|) ^ 2)⁻¹) (Iic 0) := by
    have h0 : IntegrableOn (fun x : ℝ => ((1 + |-x|) ^ 2)⁻¹) (Iio 0) := by
      have hset : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
      rw [← hset]; exact hpos'.comp_neg
    exact (h0.congr_fun (fun x _ => by simp [abs_neg]) measurableSet_Iio).congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 by ext x; simp]
  exact hneg'.union hpos'

/-- Explicit 2D rapid-decay integrability helper: `∫ (1 + ‖z‖)^{-4} < ∞`. -/
private lemma integrable_inv_one_add_abs_sq_C :
    Integrable (fun z : ℂ => ((1 + |z.re|) ^ 2)⁻¹ * ((1 + |z.im|) ^ 2)⁻¹) volume := by
  have h1d : Integrable (fun x : ℝ => ((1 + |x|) ^ 2)⁻¹) volume := integrable_inv_one_add_abs_sq
  have hprod : Integrable (fun p : ℝ × ℝ => ((1 + |p.1|) ^ 2)⁻¹ * ((1 + |p.2|) ^ 2)⁻¹) (volume.prod volume) :=
    h1d.mul_prod h1d
  exact (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (g := fun p : ℝ × ℝ => ((1 + |p.1|) ^ 2)⁻¹ * ((1 + |p.2|) ^ 2)⁻¹)).mpr hprod

lemma integrable_inv_one_add_norm_pow_four :
    Integrable (fun z : ℂ => ((1 + ‖z‖) ^ 4)⁻¹) := by
  have hcont : Continuous (fun z : ℂ => ((1 + ‖z‖) ^ 4)⁻¹) :=
    ((continuous_const.add continuous_norm).pow 4).inv₀ fun z =>
      (pow_pos (by dsimp only [Pi.add_apply]; linarith [norm_nonneg z]) 4).ne'
  refine integrable_inv_one_add_abs_sq_C.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have h1p : 0 < 1 + |z.re| := by linarith [abs_nonneg z.re]
  have h2p : 0 < 1 + |z.im| := by linarith [abs_nonneg z.im]
  have hnp : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hnp.le 4))]
  have ha : 1 + |z.re| ≤ 1 + ‖z‖ := by linarith [Complex.abs_re_le_norm z]
  have hb : 1 + |z.im| ≤ 1 + ‖z‖ := by linarith [Complex.abs_im_le_norm z]
  have h1 : (1 + |z.re|) * (1 + |z.im|) ≤ (1 + ‖z‖) ^ 2 := by
    rw [sq]; exact mul_le_mul ha hb h2p.le hnp.le
  have h2 : ((1 + |z.re|) * (1 + |z.im|)) ^ 2 ≤ (1 + ‖z‖) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
    exact pow_le_pow_left₀ (mul_pos h1p h2p).le h1 2
  calc ((1 + ‖z‖) ^ 4)⁻¹ ≤ (((1 + |z.re|) * (1 + |z.im|)) ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos (mul_pos h1p h2p) 2) h2
    _ = ((1 + |z.re|) ^ 2)⁻¹ * ((1 + |z.im|) ^ 2)⁻¹ := by rw [mul_pow, mul_inv]

/-- 2D rapid-decay function `f` yields `∫ ‖z‖^k |f z| < ∞` and `FT` bounds. -/
lemma rapid_decay_integrable {f : ℂ → ℝ} (hf : Continuous f)
    (hdec : ∀ k : ℕ, ∃ C : ℝ, ∀ z : ℂ, (1 + ‖z‖) ^ k * |f z| ≤ C) (k : ℕ) :
    Integrable (fun z : ℂ => (1 + ‖z‖) ^ k * |f z|) := by
  obtain ⟨C, hC⟩ := hdec (k + 4)
  refine (integrable_inv_one_add_norm_pow_four.const_mul (max C 0)).mono'
    (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hpos : 0 < (1 + ‖z‖) ^ 4 := by positivity
  calc (1 + ‖z‖) ^ k * |f z| = (1 + ‖z‖) ^ (k + 4) * |f z| * ((1 + ‖z‖) ^ 4)⁻¹ := by
        rw [pow_add]; field_simp [hpos.ne']
    _ ≤ max C 0 * ((1 + ‖z‖) ^ 4)⁻¹ := by
        gcongr; exact (hC z).trans (le_max_left _ _)

/-- Helper: 1D `C^2` nonnegative function vanishing at `0` has `g'' 0 ≥ 0`. -/
lemma second_deriv_nonneg_of_min {g g' g'' : ℝ → ℝ}
    (hd1 : ∀ t, HasDerivAt g (g' t) t) (hd2 : ∀ t, HasDerivAt g' (g'' t) t) (hc2 : Continuous g'')
    (hnn : ∀ t, 0 ≤ g t) (h0 : g 0 = 0) : 0 ≤ g'' 0 := by
  have hg'0 : g' 0 = 0 :=
    (show IsLocalMin g 0 from Filter.Eventually.of_forall fun t => by linarith [hnn t]).hasDerivAt_eq_zero (hd1 0)
  by_contra hneg; push Not at hneg
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), g'' t < 0 := hc2.continuousAt.eventually (isOpen_Iio.mem_nhds hneg)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hsdec : StrictAntiOn g' (Icc 0 (δ / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t _ => (hd2 t).continuousAt.continuousWithinAt) fun s hs => by
        rw [(hd2 s).deriv]
        have hs' := interior_subset hs
        exact hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs'.1]; linarith [hs'.2])
  have hg_neg : ∀ t ∈ Ioo 0 (δ / 2), g' t < 0 := fun t ht => by
    rw [← hg'0]; exact hsdec ⟨le_rfl, by linarith⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  have hdec_g : StrictAntiOn g (Icc 0 (δ / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t _ => (hd1 t).continuousAt.continuousWithinAt) fun s hs => by
        rw [(hd1 s).deriv]; exact hg_neg s (by rwa [interior_Icc] at hs)
  have hlt : g (δ / 2) < g 0 := hdec_g ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  linarith [hnn (δ / 2)]

/-- Explicit radial `C^2` bump function `φ(z) = (max 0 (1 - ‖z‖^2))^3` supported in unit disk. -/
def bumpEta (t : ℝ) : ℝ := if t ≤ 1 then (1 - t) ^ 3 else 0

lemma bumpEta_nonneg (t : ℝ) : 0 ≤ bumpEta t := by
  unfold bumpEta; split_ifs with h <;> [exact pow_nonneg (by linarith) 3; exact le_rfl]

lemma bumpEta_le_one {t : ℝ} (ht : 0 ≤ t) : bumpEta t ≤ 1 := by
  unfold bumpEta; split_ifs with h
  · exact pow_le_one₀ (by linarith) (by linarith)
  · exact zero_le_one

lemma bumpEta_hasDerivAt (t : ℝ) :
    HasDerivAt bumpEta (if t ≤ 1 then -3 * (1 - t) ^ 2 else 0) t := by
  by_cases hlt : t < 1
  · have hev : bumpEta =ᶠ[𝓝 t] fun u => (1 - u) ^ 3 := by
      filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hlt)] with u hu
      exact ite_eq_left (Set.mem_Iio.mp hu).le
    rw [ite_eq_left hlt.le]
    exact ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 3).congr_deriv
      (by simp only [Pi.sub_apply, id_eq]; ring)).congr_of_eventuallyEq hev
  · by_cases hgt : 1 < t
    · have hev : bumpEta =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hgt)] with u hu
        exact ite_eq_right (not_le.mpr (Set.mem_Ioi.mp hu))
      rw [ite_eq_right (not_le.mpr hgt)]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have heq : t = 1 := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      subst heq; simp only [le_refl, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero]
      rw [hasDerivAt_iff_tendsto_slope]
      refine squeeze_zero_norm (a := fun u : ℝ => (u - 1) ^ 2) ?_ ?_
      · intro u; simp only [slope, vsub_eq_sub, smul_eq_mul, bumpEta, le_refl, ↓reduceIte,
          sub_self, zero_pow (by norm_num : 3 ≠ 0), sub_zero]
        by_cases h : u ≤ 1
        · rw [ite_eq_left h, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
          by_cases hu1 : u = 1
          · subst hu1; simp
          · have : |(1 - u) ^ 3| = |u - 1| ^ 3 := by rw [abs_pow, abs_sub_comm]
            rw [this]; field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr hu1)]
            rw [sq_abs]
        · rw [ite_eq_right h, mul_zero, norm_zero]; exact sq_nonneg _
      · have ht1 : Tendsto (fun u : ℝ => (u - 1) ^ 2) (𝓝 (1 : ℝ)) (𝓝 ((1 - 1 : ℝ) ^ 2)) :=
          ((continuous_id.sub continuous_const).pow 2).tendsto 1
        simpa using ht1.mono_left nhdsWithin_le_nhds

def bumpEta' (t : ℝ) : ℝ := if t ≤ 1 then -3 * (1 - t) ^ 2 else 0

lemma bumpEta'_hasDerivAt (t : ℝ) :
    HasDerivAt bumpEta' (if t ≤ 1 then 6 * (1 - t) else 0) t := by
  by_cases hlt : t < 1
  · have hev : bumpEta' =ᶠ[𝓝 t] fun u => -3 * (1 - u) ^ 2 := by
      filter_upwards [isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hlt)] with u hu
      exact ite_eq_left (Set.mem_Iio.mp hu).le
    rw [ite_eq_left hlt.le]
    exact ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2 |>.const_mul (-3)).congr_deriv
      (by simp only [Pi.sub_apply, id_eq]; ring)).congr_of_eventuallyEq hev
  · by_cases hgt : 1 < t
    · have hev : bumpEta' =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hgt)] with u hu
        exact ite_eq_right (not_le.mpr (Set.mem_Ioi.mp hu))
      rw [ite_eq_right (not_le.mpr hgt)]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have heq : t = 1 := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      subst heq; simp only [le_refl, ↓reduceIte, sub_self, mul_zero]
      rw [hasDerivAt_iff_tendsto_slope]
      refine squeeze_zero_norm (a := fun u : ℝ => 3 * |u - 1|) ?_ ?_
      · intro u; simp only [slope, vsub_eq_sub, smul_eq_mul, bumpEta', le_refl, ↓reduceIte,
          sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero]
        by_cases h : u ≤ 1
        · rw [ite_eq_left h]
          by_cases hu1 : u = 1
          · subst hu1; simp
          · rw [norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs]
            have : |-3 * (1 - u) ^ 2| = 3 * |u - 1| ^ 2 := by
              rw [abs_mul, abs_pow, abs_sub_comm]; norm_num
            rw [this]; field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr hu1)]; exact le_rfl
        · rw [ite_eq_right h, mul_zero, norm_zero]; positivity
      · have ht1 : Tendsto (fun u : ℝ => 3 * |u - 1|) (𝓝 (1 : ℝ)) (𝓝 (3 * |(1 : ℝ) - 1|)) :=
          (continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))).tendsto 1
        rw [sub_self, abs_zero, mul_zero] at ht1
        exact ht1.mono_left nhdsWithin_le_nhds

def bumpPhi (z : ℂ) : ℝ := bumpEta (‖z‖ ^ 2)

lemma bumpPhi_nonneg (z : ℂ) : 0 ≤ bumpPhi z := bumpEta_nonneg _
lemma bumpPhi_le_one (z : ℂ) : bumpPhi z ≤ 1 := bumpEta_le_one (sq_nonneg _)
lemma bumpPhi_eq_zero_of_ge {z : ℂ} (hz : 1 ≤ ‖z‖) : bumpPhi z = 0 := by
  unfold bumpPhi bumpEta
  split_ifs with h
  · have : ‖z‖ ^ 2 = 1 := le_antisymm h (by nlinarith)
    rw [this]; norm_num
  · rfl

lemma bumpPhi_continuous : Continuous bumpPhi := by
  have he : Continuous bumpEta := continuous_iff_continuousAt.mpr fun t => (bumpEta_hasDerivAt t).continuousAt
  exact he.comp (continuous_norm.pow 2)

/-- Second-order symmetric difference bound: `|φ(u + z) + φ(u - z) - 2 φ(u)| ≤ 48 * ‖z‖^2` everywhere! -/
lemma bumpPhi_second_diff (u z : ℂ) :
    |bumpPhi (u + z) + bumpPhi (u - z) - 2 * bumpPhi u| ≤ 48 * ‖z‖ ^ 2 := by
  -- Use 1D function g(s) = bumpPhi (u + s • z), |g''(s)| ≤ 24 * ‖z‖^2 for all s!
  let g : ℝ → ℝ := fun s => bumpPhi (u + (s : ℂ) * z)
  let q : ℝ → ℝ := fun s => ‖u + (s : ℂ) * z‖ ^ 2
  have hq_d : ∀ s : ℝ, HasDerivAt q (2 * ((u.re + s * z.re) * z.re + (u.im + s * z.im) * z.im)) s := by
    intro s
    have hre : HasDerivAt (fun s : ℝ => u.re + s * z.re) z.re s := by
      simpa using ((hasDerivAt_id s).mul_const z.re).const_add u.re
    have him : HasDerivAt (fun s : ℝ => u.im + s * z.im) z.im s := by
      simpa using ((hasDerivAt_id s).mul_const z.im).const_add u.im
    have hqq : q = fun s => (u.re + s * z.re) ^ 2 + (u.im + s * z.im) ^ 2 := by
      ext t; dsimp only [q]
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    rw [hqq]
    exact ((hre.pow 2).add (him.pow 2)).congr_deriv (by ring)
  let qp : ℝ → ℝ := fun s => 2 * ((u.re + s * z.re) * z.re + (u.im + s * z.im) * z.im)
  have hqp_d : ∀ s : ℝ, HasDerivAt qp (2 * ‖z‖ ^ 2) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => (u.re + s * z.re) * z.re) (z.re ^ 2) s := by
      simpa [sq] using (((hasDerivAt_id s).mul_const z.re).const_add u.re).mul_const z.re
    have h2 : HasDerivAt (fun s : ℝ => (u.im + s * z.im) * z.im) (z.im ^ 2) s := by
      simpa [sq] using (((hasDerivAt_id s).mul_const z.im).const_add u.im).mul_const z.im
    exact ((h1.add h2).const_mul 2).congr_deriv (by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring)
  let gp : ℝ → ℝ := fun s => bumpEta' (q s) * qp s
  have hg_d : ∀ s : ℝ, HasDerivAt g (gp s) s := fun s =>
    (bumpEta_hasDerivAt (q s)).comp s (hq_d s)
  let gpp : ℝ → ℝ := fun s => (if q s ≤ 1 then 6 * (1 - q s) else 0) * qp s ^ 2 + bumpEta' (q s) * (2 * ‖z‖ ^ 2)
  have hgp_d : ∀ s : ℝ, HasDerivAt gp (gpp s) s := fun s =>
    (((bumpEta'_hasDerivAt (q s)).comp s (hq_d s)).mul (hqp_d s)).congr_deriv
      (by dsimp only [Function.comp_def, gpp, qp]; ring)
  have hgpp_bd : ∀ s : ℝ, |gpp s| ≤ 30 * ‖z‖ ^ 2 := by
    intro s
    by_cases h1 : q s ≤ 1
    · have hqnn : 0 ≤ q s := sq_nonneg _
      have hqp2 : qp s ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
        have hcs : ((u.re + s * z.re) * z.re + (u.im + s * z.im) * z.im) ^ 2 ≤
            ((u.re + s * z.re) ^ 2 + (u.im + s * z.im) ^ 2) * (z.re ^ 2 + z.im ^ 2) := by
          nlinarith [sq_nonneg ((u.re + s * z.re) * z.im - (u.im + s * z.im) * z.re)]
        have hqeq : (u.re + s * z.re) ^ 2 + (u.im + s * z.im) ^ 2 = q s := by
          dsimp only [q]; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
        have hzeq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        dsimp only [qp]; nlinarith
      have ht1 : |(if q s ≤ 1 then 6 * (1 - q s) else 0) * qp s ^ 2| ≤ 24 * ‖z‖ ^ 2 := by
        rw [ite_eq_left h1, abs_of_nonneg (by positivity)]; nlinarith
      have ht2 : |bumpEta' (q s) * (2 * ‖z‖ ^ 2)| ≤ 6 * ‖z‖ ^ 2 := by
        simp only [bumpEta', ite_eq_left h1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ‖z‖ ^ 2)]
        have hle3 : |(-3 : ℝ)| * |(1 - q s) ^ 2| ≤ 3 := by
          rw [abs_of_nonneg (sq_nonneg (1 - q s)), show |(-3 : ℝ)| = 3 by norm_num]
          nlinarith
        nlinarith [sq_nonneg ‖z‖]
      linarith [abs_add_le ((if q s ≤ 1 then 6 * (1 - q s) else 0) * qp s ^ 2) (bumpEta' (q s) * (2 * ‖z‖ ^ 2))]
    · simp only [gpp, ite_eq_right h1, bumpEta', zero_mul, zero_add, abs_zero]; positivity
  -- MVT on gp gives |gp t - gp (-t)| ≤ 60 * t * ‖z‖^2, then MVT on h(t) = g t + g (-t) - 2 g 0!
  have hgp_lip : ∀ a c : ℝ, a ≤ c → |gp c - gp a| ≤ 30 * ‖z‖ ^ 2 * (c - a) := by
    intro a c hac
    have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := gp) (f' := gpp) (s := Icc a c) (C := 30 * ‖z‖ ^ 2)
      (fun s _ => (hgp_d s).hasDerivWithinAt)
      (fun s _ => by rw [Real.norm_eq_abs]; exact hgpp_bd s)
      (convex_Icc a c) ⟨le_rfl, hac⟩ ⟨hac, le_rfl⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hac)] using hb
  let h : ℝ → ℝ := fun t => g t + g (-t) - 2 * g 0
  have hh_d : ∀ t : ℝ, HasDerivAt h (gp t - gp (-t)) t := fun t =>
    (((hg_d t).add ((hg_d (-t)).comp t (hasDerivAt_id t).neg)).sub_const (2 * g 0)).congr_deriv (by ring)
  have hh_int : h 1 - h 0 = ∫ t in (0 : ℝ)..1, (gp t - gp (-t)) := by
    have hc : Continuous (fun t : ℝ => gp t - gp (-t)) :=
      (continuous_iff_continuousAt.mpr fun s => (hgp_d s).continuousAt).sub
        ((continuous_iff_continuousAt.mpr fun s => (hgp_d s).continuousAt).comp continuous_neg)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh_d t) (hc.intervalIntegrable 0 1)).symm
  have hh0 : h 0 = 0 := by simp [h]; ring
  have hh1 : h 1 = bumpPhi (u + z) + bumpPhi (u - z) - 2 * bumpPhi u := by
    simp [h, g, sub_eq_add_neg]
  rw [← hh1, ← sub_zero (h 1), ← hh0, hh_int,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc |∫ t in Ioc (0 : ℝ) 1, (gp t - gp (-t))|
      ≤ ∫ t in Ioc (0 : ℝ) 1, |gp t - gp (-t)| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, (60 * ‖z‖ ^ 2 * t) := by
        refine setIntegral_mono_on ?_ ((continuous_const.mul continuous_id).integrableOn_Ioc)
          measurableSet_Ioc fun t ht => ?_
        · exact ((continuous_iff_continuousAt.mpr fun s => (hgp_d s).continuousAt).sub
            ((continuous_iff_continuousAt.mpr fun s => (hgp_d s).continuousAt).comp continuous_neg)).abs.integrableOn_Ioc
        · have := hgp_lip (-t) t (by linarith [ht.1]); linarith
    _ = 30 * ‖z‖ ^ 2 := by
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_const_mul, integral_id]; norm_num; ring
    _ ≤ 48 * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]

def Aphi1 : ℝ := ∫ z : ℂ, bumpPhi z
def Aphi2 : ℝ := ∫ z : ℂ, bumpPhi z ^ 2

lemma bumpPhi_integrable : Integrable bumpPhi := by
  have hc : Continuous bumpPhi := bumpPhi_continuous
  let K : Set ℂ := cEquiv ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  have hKm : MeasurableSet K := cEquiv.measurable (measurableSet_Icc.prod measurableSet_Icc)
  have hKfin : volume K ≠ ⊤ := by
    rw [cEquiv_mp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine (integrable_indicator_iff hKm |>.mpr (integrableOn_const (C := (1 : ℝ)) (hs := hKfin))).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (bumpPhi_nonneg z)]
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz]; exact bumpPhi_le_one z
  · rw [indicator_of_notMem hz]
    have hgt : 1 ≤ ‖z‖ := by
      by_contra hlt; push Not at hlt; apply hz
      change z.re ∈ Icc (-1) 1 ∧ z.im ∈ Icc (-1) 1
      exact ⟨abs_le.mp ((Complex.abs_re_le_norm z).trans hlt.le),
             abs_le.mp ((Complex.abs_im_le_norm z).trans hlt.le)⟩
    rw [bumpPhi_eq_zero_of_ge hgt]

lemma bumpPhi_sq_integrable : Integrable (fun z : ℂ => bumpPhi z ^ 2) :=
  bumpPhi_integrable.mono' (bumpPhi_continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h0 := bumpPhi_nonneg z; have h1 := bumpPhi_le_one z; nlinarith)

lemma Aphi1_pos : 0 < Aphi1 := by
  refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ bumpPhi_nonneg) bumpPhi_integrable).mpr ?_
  have hsub : Metric.ball (0 : ℂ) (1 / 2) ⊆ Function.support bumpPhi := fun z hz => by
    simp only [Metric.mem_ball, dist_zero_right] at hz
    simp only [Function.mem_support, bumpPhi, bumpEta]
    rw [ite_eq_left (by nlinarith [norm_nonneg z])]
    exact (pow_pos (by nlinarith [norm_nonneg z]) 3).ne'
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : ℂ) (by norm_num)) (measure_mono hsub)

lemma Aphi2_pos : 0 < Aphi2 := by
  refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) bumpPhi_sq_integrable).mpr ?_
  have hsub : Metric.ball (0 : ℂ) (1 / 2) ⊆ Function.support (fun z => bumpPhi z ^ 2) := fun z hz => by
    simp only [Metric.mem_ball, dist_zero_right] at hz
    simp only [Function.mem_support, bumpPhi, bumpEta]
    rw [ite_eq_left (by nlinarith [norm_nonneg z])]
    exact pow_ne_zero 2 (pow_pos (by nlinarith [norm_nonneg z]) 3).ne'
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : ℂ) (by norm_num)) (measure_mono hsub)

/-- Scaling: `∫ z : ℂ, g (z / L) = L^2 * ∫ z : ℂ, g z`. -/
lemma integral_scale_C {g : ℂ → ℝ} (_hint : Integrable g) {L : ℝ} (hL : 0 < L) :
    ∫ z : ℂ, g (z / (L : ℂ)) = L ^ 2 * ∫ z : ℂ, g z := by
  have hrew : (fun z : ℂ => g (z / (L : ℂ))) = fun z => g (L⁻¹ • z) := by
    ext z; congr 1
    rw [Complex.real_smul, div_eq_inv_mul]; push_cast; rfl
  rw [hrew, Measure.integral_comp_inv_smul volume g L]
  rw [Complex.finrank_real_complex, abs_of_pos (pow_pos hL 2), smul_eq_mul]

/-- Convolution error for radial `f` with bump `φ_L(u) = bumpPhi (u / L)`:
    `|(f * φ_L) u - FT(0) * φ_L u| ≤ 48 * π * L^{-2} * v^{-2}`. -/
lemma conv_bump_err {f : ℂ → ℝ} {v L : ℝ} (_hv : 0 < v) (hL : 0 < L)
    (hrad : ∀ x y : ℂ, ‖x‖ = ‖y‖ → f x = f y)
    (hf_cont : Continuous f)
    (hint1 : Integrable f)
    (hint2 : Integrable (fun z : ℂ => ‖z‖ ^ 2 * |f z|))
    (hmom : ∫ z : ℂ, ‖z‖ ^ 2 * |f z| ≤ 2 * Real.pi / v ^ 2) (u : ℂ) :
    |(∫ z : ℂ, f z * bumpPhi ((u - z) / (L : ℂ))) - (∫ z : ℂ, f z) * bumpPhi (u / (L : ℂ))| ≤
      48 * Real.pi / (L ^ 2 * v ^ 2) := by
  have heven : ∀ z : ℂ, f (-z) = f z := fun z => hrad (-z) z (norm_neg z)
  have hsym : ∫ z : ℂ, f z * bumpPhi ((u - z) / (L : ℂ)) =
      ∫ z : ℂ, f z * bumpPhi ((u + z) / (L : ℂ)) := by
    have := (Measure.measurePreserving_neg volume).integral_comp
      (Homeomorph.neg ℂ).measurableEmbedding (fun z : ℂ => f z * bumpPhi ((u + z) / (L : ℂ)))
    simpa [heven, sub_eq_add_neg] using this
  have havg : (∫ z : ℂ, f z * bumpPhi ((u - z) / (L : ℂ))) - (∫ z : ℂ, f z) * bumpPhi (u / (L : ℂ)) =
      (1 / 2 : ℝ) * ∫ z : ℂ, f z * (bumpPhi (u / (L : ℂ) + z / (L : ℂ)) +
        bumpPhi (u / (L : ℂ) - z / (L : ℂ)) - 2 * bumpPhi (u / (L : ℂ))) := by
    have h1 : Integrable (fun z : ℂ => f z * bumpPhi ((u + z) / (L : ℂ))) :=
      hint1.norm.mono' (hf_cont.mul (bumpPhi_continuous.comp (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [norm_mul, Real.norm_of_nonneg (bumpPhi_nonneg _)]
          exact mul_le_of_le_one_right (norm_nonneg _) (bumpPhi_le_one _))
    have h2 : Integrable (fun z : ℂ => f z * bumpPhi ((u - z) / (L : ℂ))) :=
      hint1.norm.mono' (hf_cont.mul (bumpPhi_continuous.comp (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [norm_mul, Real.norm_of_nonneg (bumpPhi_nonneg _)]
          exact mul_le_of_le_one_right (norm_nonneg _) (bumpPhi_le_one _))
    have h3 : Integrable (fun z : ℂ => f z * (2 * bumpPhi (u / (L : ℂ)))) :=
      (hint1.mul_const (2 * bumpPhi (u / (L : ℂ))))
    have hrw : (fun z : ℂ => f z * (bumpPhi (u / (L : ℂ) + z / (L : ℂ)) +
        bumpPhi (u / (L : ℂ) - z / (L : ℂ)) - 2 * bumpPhi (u / (L : ℂ)))) =
        fun z => f z * bumpPhi ((u + z) / (L : ℂ)) + f z * bumpPhi ((u - z) / (L : ℂ)) -
          f z * (2 * bumpPhi (u / (L : ℂ))) := by
      ext z; rw [add_div, sub_div]; ring
    have hsub_int : ∫ z : ℂ, (f z * bumpPhi ((u + z) / (L : ℂ)) + f z * bumpPhi ((u - z) / (L : ℂ)) -
        f z * (2 * bumpPhi (u / (L : ℂ)))) =
        (∫ z : ℂ, f z * bumpPhi ((u + z) / (L : ℂ))) +
        (∫ z : ℂ, f z * bumpPhi ((u - z) / (L : ℂ))) -
        (∫ z : ℂ, f z * (2 * bumpPhi (u / (L : ℂ)))) := by
      have hs1 := integral_sub (h1.add h2) h3
      have ha1 := integral_add h1 h2
      dsimp only [Pi.add_apply, Pi.sub_apply] at hs1 ha1
      exact hs1.trans (by rw [ha1])
    rw [hrw, hsub_int, integral_mul_const, ← hsym]
    ring
  rw [havg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hle : |∫ z : ℂ, f z * (bumpPhi (u / (L : ℂ) + z / (L : ℂ)) +
        bumpPhi (u / (L : ℂ) - z / (L : ℂ)) - 2 * bumpPhi (u / (L : ℂ)))| ≤
      ∫ z : ℂ, (48 / L ^ 2) * (‖z‖ ^ 2 * |f z|) := by
    calc _ ≤ ∫ z : ℂ, |f z * (bumpPhi (u / (L : ℂ) + z / (L : ℂ)) +
              bumpPhi (u / (L : ℂ) - z / (L : ℂ)) - 2 * bumpPhi (u / (L : ℂ)))| :=
            abs_integral_le_integral_abs
      _ ≤ ∫ z : ℂ, (48 / L ^ 2) * (‖z‖ ^ 2 * |f z|) := by
          refine integral_mono ?_ (hint2.const_mul _) fun z => ?_
          · exact (hint2.const_mul (48 / L ^ 2)).mono'
              ((hf_cont.mul ((bumpPhi_continuous.comp (by fun_prop)).add
                (bumpPhi_continuous.comp (by fun_prop)) |>.sub continuous_const)).abs.aestronglyMeasurable)
              (ae_of_all _ fun z => by
                rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
                have hd := bumpPhi_second_diff (u / (L : ℂ)) (z / (L : ℂ))
                rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, div_pow] at hd
                have h := mul_le_mul_of_nonneg_left hd (abs_nonneg (f z))
                calc |f z| * _ ≤ |f z| * (48 * (‖z‖ ^ 2 / L ^ 2)) := h
                  _ = 48 / L ^ 2 * (‖z‖ ^ 2 * |f z|) := by ring)
          · rw [abs_mul]
            have hd := bumpPhi_second_diff (u / (L : ℂ)) (z / (L : ℂ))
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, div_pow] at hd
            have h := mul_le_mul_of_nonneg_left hd (abs_nonneg (f z))
            calc |f z| * _ ≤ |f z| * (48 * (‖z‖ ^ 2 / L ^ 2)) := h
              _ = 48 / L ^ 2 * (‖z‖ ^ 2 * |f z|) := by ring
  rw [integral_const_mul] at hle
  calc (1 / 2 : ℝ) * _ ≤ (1 / 2 : ℝ) * (48 / L ^ 2 * ∫ z : ℂ, ‖z‖ ^ 2 * |f z|) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (48 / L ^ 2 * (2 * Real.pi / v ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmom (by positivity)) (by norm_num)
    _ = 48 * Real.pi / (L ^ 2 * v ^ 2) := by ring

end GeoSmoothMellin
