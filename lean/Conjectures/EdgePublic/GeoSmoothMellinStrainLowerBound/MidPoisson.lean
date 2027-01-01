import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.LowGaussian
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.MidAux

/-!
  Intermediate Gaussian parameter lower bound (LB3: LB5, LB6, LB7, LB8)
  via 2D Poisson summation on the triangular lattice, 2D Fourier inversion
  positivity, and exact Lambert equal-area distortion averaging.
  Follows EDGE-Public D1/paper.md section LB3.
-/

noncomputable section
namespace GeoSmoothMellin

open GeoCD MeasureTheory Set Filter Topology Real
open scoped BigOperators Classical ENNReal RealInnerProductSpace FourierTransform

lemma inner_C_eq (z w : ℂ) : (inner ℝ (z) (w)) = z.re * w.re + z.im * w.im := by
  change (w * starRingEnd ℂ z).re = _
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private lemma lattice_pairing (s t : ℝ) (k l : ℤ) :
    let z : ℂ := ((s + t / 2 : ℝ) : ℂ) + Complex.I * ((b * t : ℝ) : ℂ)
    let w : ℂ := dualL (k, l)
    z.re * w.re + z.im * w.im = (k : ℝ) * s + (l : ℝ) * t := by
  intro z w
  have hb : b ≠ 0 := b_pos.ne'
  have hzre : z.re = s + t / 2 := by
    dsimp only [z]
    simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
  have hzim : z.im = b * t := by
    dsimp only [z]
    simp [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
  have hwre : w.re = (k : ℝ) := by
    dsimp only [w, dualL]
    rw [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hwim : w.im = ((l : ℝ) - (k : ℝ) / 2) / b := by
    dsimp only [w, dualL]
    rw [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [hzre, hzim, hwre, hwim]; field_simp [hb]; ring

private lemma latL_eq_re_im (p : ℤ × ℤ) :
    latL p = (((p.1 : ℝ) + (p.2 : ℝ) / 2 : ℝ) : ℂ) + Complex.I * ((b * (p.2 : ℝ) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [latL, b] <;> ring

lemma fourier_C_real_even {g : ℂ → ℝ} (heven : ∀ z, g (-z) = g z) (hint : Integrable g) (w : ℂ) :
    𝓕 (fun z : ℂ => (g z : ℂ)) w = ((∫ z : ℂ, g z * Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im)) : ℝ) : ℂ) := by
  rw [Real.fourier_eq']
  have hrew : (fun z : ℂ => Complex.exp ((↑(-2 * Real.pi * (inner ℝ (z) (w))) * Complex.I)) • (g z : ℂ)) =
      fun z : ℂ => ((g z * Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im)) : ℝ) : ℂ) -
        ((g z * Real.sin (2 * Real.pi * (z.re * w.re + z.im * w.im)) : ℝ) : ℂ) * Complex.I := by
    ext z
    rw [smul_eq_mul, inner_C_eq,
      show (↑(-2 * Real.pi * (z.re * w.re + z.im * w.im)) * Complex.I) =
        ((↑(-(2 * Real.pi * (z.re * w.re + z.im * w.im))) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hodd : ∫ z : ℂ, g z * Real.sin (2 * Real.pi * (z.re * w.re + z.im * w.im)) = 0 := by
    have hcomp := (Measure.measurePreserving_neg volume).integral_comp
      (Homeomorph.neg ℂ).measurableEmbedding
      (fun z : ℂ => g z * Real.sin (2 * Real.pi * (z.re * w.re + z.im * w.im)))
    have hneg : ∫ z : ℂ, g (-z) * Real.sin (2 * Real.pi * ((-z).re * w.re + (-z).im * w.im)) =
        -(∫ z : ℂ, g z * Real.sin (2 * Real.pi * (z.re * w.re + z.im * w.im))) := by
      have : (fun z : ℂ => g (-z) * Real.sin (2 * Real.pi * ((-z).re * w.re + (-z).im * w.im))) =
          fun z => -(g z * Real.sin (2 * Real.pi * (z.re * w.re + z.im * w.im))) := by
        ext z; rw [heven z, Complex.neg_re, Complex.neg_im,
          show 2 * Real.pi * (-z.re * w.re + -z.im * w.im) = -(2 * Real.pi * (z.re * w.re + z.im * w.im)) by ring,
          Real.sin_neg]; ring
      rw [this, integral_neg]
    linarith [hcomp, hneg]
  have hcos_int : Integrable (fun z : ℂ => g z * Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im))) :=
    hint.norm.mono' (hint.aestronglyMeasurable.mul
      (Real.continuous_cos.comp (by fun_prop : Continuous fun z : ℂ =>
        2 * Real.pi * (z.re * w.re + z.im * w.im))).aestronglyMeasurable)
      (ae_of_all _ fun z => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg (g z)) (Real.abs_cos_le_one _))
  have hsin_int : Integrable (fun z : ℂ => g z * Real.sin (2 * Real.pi * (z.re * w.re + z.im * w.im))) :=
    hint.norm.mono' (hint.aestronglyMeasurable.mul
      (Real.continuous_sin.comp (by fun_prop : Continuous fun z : ℂ =>
        2 * Real.pi * (z.re * w.re + z.im * w.im))).aestronglyMeasurable)
      (ae_of_all _ fun z => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg (g z)) (Real.abs_sin_le_one _))
  have hci : Integrable (fun z : ℂ => ((g z * Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im)) : ℝ) : ℂ)) :=
    hcos_int.ofReal
  have hsi : Integrable (fun z : ℂ => ((g z * Real.sin (2 * Real.pi * (z.re * w.re + z.im * w.im)) : ℝ) : ℂ) * Complex.I) :=
    hsin_int.ofReal.mul_const Complex.I
  rw [hrew, integral_sub hci hsi, integral_mul_const]
  have hc_eq : (∫ z : ℂ, ((g z * Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im)) : ℝ) : ℂ)) =
      ((∫ z : ℂ, g z * Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hcos_int
  have hs_eq : (∫ z : ℂ, ((g z * Real.sin (2 * Real.pi * (z.re * w.re + z.im * w.im)) : ℝ) : ℂ)) =
      ((∫ z : ℂ, g z * Real.sin (2 * Real.pi * (z.re * w.re + z.im * w.im)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hsin_int
  rw [hc_eq, hs_eq, hodd, Complex.ofReal_zero, zero_mul, sub_zero]

/-- 1D integration by parts for Fourier integral:
    `∫ g s * exp(-2π i s ξ) ds = (2π i ξ)⁻¹ * ∫ g' s * exp(-2π i s ξ) ds`. -/
private lemma ibp_fourier_1d {g g' : ℝ → ℂ} {ξ : ℝ} (hξ : ξ ≠ 0)
    (hd : ∀ s : ℝ, HasDerivAt g (g' s) s)
    (hi : Integrable g) (hi' : Integrable g')
    (ht_top : Tendsto g atTop (𝓝 0)) (ht_bot : Tendsto g atBot (𝓝 0)) :
    ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) * g s =
      (2 * Real.pi * Complex.I * (ξ : ℂ))⁻¹ *
        ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) * g' s := by
  let c : ℂ := -(2 * Real.pi * Complex.I * (ξ : ℂ))
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hξ))
  let e : ℝ → ℂ := fun s => Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I)
  have he_norm : ∀ s : ℝ, ‖e s‖ = 1 := fun s => Complex.norm_exp_ofReal_mul_I _
  have he_d : ∀ s : ℝ, HasDerivAt e (c * e s) s := fun s => by
    have hl : HasDerivAt (fun s : ℝ => (↑(-2 * Real.pi * s * ξ) : ℂ) * Complex.I) c s := by
      have h1 : HasDerivAt (fun s : ℝ => -2 * Real.pi * s * ξ) (-2 * Real.pi * ξ) s := by
        have := ((hasDerivAt_id s).const_mul (-2 * Real.pi)).mul_const ξ
        exact this.congr_deriv (by ring)
      exact (h1.ofReal_comp.mul_const Complex.I).congr_deriv (by dsimp only [c]; push_cast; ring)
    exact hl.cexp.congr_deriv (by dsimp only [e]; ring)
  have hprod_d : ∀ s : ℝ, HasDerivAt (fun s => e s * g s) (e s * g' s + c * (e s * g s)) s := fun s =>
    ((he_d s).mul (hd s)).congr_deriv (by ring)
  have hie1 : Integrable (fun s => e s * g' s) :=
    hi'.norm.mono' (((continuous_iff_continuousAt.mpr fun s => (he_d s).continuousAt).aestronglyMeasurable).mul
      hi'.aestronglyMeasurable) (ae_of_all _ fun s => by rw [norm_mul, he_norm, one_mul])
  have hie2 : Integrable (fun s => c * (e s * g s)) :=
    (hi.norm.mono' (((continuous_iff_continuousAt.mpr fun s => (he_d s).continuousAt).aestronglyMeasurable).mul
      hi.aestronglyMeasurable) (ae_of_all _ fun s => by
        dsimp only [Pi.mul_apply]; rw [norm_mul, he_norm, one_mul])).const_mul c
  have htop : Tendsto (fun s => e s * g s) atTop (𝓝 0) :=
    squeeze_zero_norm (fun s => by rw [norm_mul, he_norm, one_mul]) (by simpa using ht_top.norm)
  have hbot : Tendsto (fun s => e s * g s) atBot (𝓝 0) :=
    squeeze_zero_norm (fun s => by rw [norm_mul, he_norm, one_mul]) (by simpa using ht_bot.norm)
  have hftc := integral_of_hasDerivAt_of_tendsto hprod_d (hie1.add hie2) hbot htop
  rw [sub_self, integral_add hie1 hie2, integral_const_mul] at hftc
  have hsolve : (-c) * (∫ s, e s * g s) = ∫ s, e s * g' s := by
    have h0 : (∫ s, e s * g' s) + c * (∫ s, e s * g s) = 0 := hftc
    exact (neg_mul c _).symm ▸ eq_of_sub_eq_zero (by linear_combination -h0)
  have hnegc : -c = 2 * Real.pi * Complex.I * (ξ : ℂ) := by dsimp only [c]; ring
  rw [hnegc] at hsolve
  have hne : (2 * Real.pi * Complex.I * (ξ : ℂ)) ≠ 0 := by rwa [← hnegc, neg_ne_zero]
  rw [← hsolve, inv_mul_cancel_left₀ hne]

/-- Bound on 1D Fourier integral from `C^2` integrability and decay at `±∞`. -/
private lemma norm_fourier_1d_le_inv_sq {g g' g'' : ℝ → ℂ} {ξ : ℝ} (hξ : ξ ≠ 0)
    (hd1 : ∀ s, HasDerivAt g (g' s) s) (hd2 : ∀ s, HasDerivAt g' (g'' s) s)
    (hi0 : Integrable g) (hi1 : Integrable g') (hi2 : Integrable g'')
    (ht0_top : Tendsto g atTop (𝓝 0)) (ht0_bot : Tendsto g atBot (𝓝 0))
    (ht1_top : Tendsto g' atTop (𝓝 0)) (ht1_bot : Tendsto g' atBot (𝓝 0)) :
    ‖∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) * g s‖ ≤
      (∫ s : ℝ, ‖g'' s‖) / (4 * Real.pi ^ 2 * ξ ^ 2) := by
  have h1 := ibp_fourier_1d hξ hd1 hi0 hi1 ht0_top ht0_bot
  have h2 := ibp_fourier_1d hξ hd2 hi1 hi2 ht1_top ht1_bot
  rw [h1, h2, ← mul_assoc, norm_mul, norm_mul, norm_inv]
  have hn : ‖(2 * Real.pi * Complex.I * (ξ : ℂ))‖ = 2 * Real.pi * |ξ| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
  rw [hn]
  have hbd : ‖∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) * g'' s‖ ≤ ∫ s : ℝ, ‖g'' s‖ :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun s => by
      dsimp only; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]))
  calc (2 * Real.pi * |ξ|)⁻¹ * (2 * Real.pi * |ξ|)⁻¹ * _
      ≤ (2 * Real.pi * |ξ|)⁻¹ * (2 * Real.pi * |ξ|)⁻¹ * ∫ s : ℝ, ‖g'' s‖ := by gcongr
    _ = (∫ s : ℝ, ‖g'' s‖) / (4 * Real.pi ^ 2 * ξ ^ 2) := by
        rw [div_eq_mul_inv, mul_comm]; congr 1; rw [← mul_inv, mul_comm]; congr 1
        rw [show (2 * Real.pi * |ξ|) * (2 * Real.pi * |ξ|) = 4 * Real.pi ^ 2 * |ξ| ^ 2 by ring, sq_abs]

private lemma cInf_ne_zero : (WithTop.some (⊤ : WithTop ℕ) : WithTop ℕ∞) ≠ 0 := by
  exact WithTop.coe_ne_zero.mpr ENat.top_ne_zero

private lemma cInf_add_one_le :
    (WithTop.some (⊤ : WithTop ℕ) : WithTop ℕ∞) + 1 ≤ WithTop.some (⊤ : WithTop ℕ) := by
  change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  rw [← WithTop.coe_add, top_add]

private lemma cInf_nat_le (m : ℕ) :
    (m : WithTop ℕ∞) ≤ WithTop.some (⊤ : WithTop ℕ) := by
  change ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.mpr le_top

/-- Directional `C^2` derivatives of a `ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ))` function `g : ℂ → ℝ` with rapid decay. -/
private lemma dir_derivs_of_contDiff {g : ℂ → ℝ} (hg : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) g)
    (hdec : ∀ j k : ℕ, ∃ C : ℝ, ∀ z : ℂ, (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ j g z‖ ≤ C)
    (z w : ℂ) :
    let g1 := fun u : ℂ => fderiv ℝ g u w
    let g2 := fun u : ℂ => fderiv ℝ (fderiv ℝ g) u w w
    HasDerivAt (fun t : ℝ => g (z + (t : ℂ) * w)) (g1 z) 0 ∧
    HasDerivAt (fun t : ℝ => g1 (z + (t : ℂ) * w)) (g2 z) 0 ∧
    (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, (1 + ‖u‖) ^ k * |g u| ≤ C) ∧
    (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, (1 + ‖u‖) ^ k * |g1 u| ≤ C) ∧
    (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, (1 + ‖u‖) ^ k * |g2 u| ≤ C) := by
  intro g1 g2
  have hg_d1 : Differentiable ℝ g := hg.differentiable cInf_ne_zero
  have hfd_s : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fderiv ℝ g) := hg.fderiv_right cInf_add_one_le
  have hg_d2 : Differentiable ℝ (fderiv ℝ g) := hfd_s.differentiable cInf_ne_zero
  have hline : ∀ s : ℝ, HasDerivAt (fun t : ℝ => z + (t : ℂ) * w) w s := fun s =>
    (((hasDerivAt_id s).ofReal_comp.mul_const w).const_add z).congr_deriv (by simp)
  have hd1 : HasDerivAt (fun t : ℝ => g (z + (t : ℂ) * w)) (g1 z) 0 := by
    have := (hg_d1 (z + ((0 : ℝ) : ℂ) * w)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hline 0)
    exact this.congr_deriv (by simp [g1])
  have hd2 : HasDerivAt (fun t : ℝ => g1 (z + (t : ℂ) * w)) (g2 z) 0 := by
    have hcomp := (hg_d2 (z + ((0 : ℝ) : ℂ) * w)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hline 0)
    have hclm := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
    exact hclm.congr_deriv (by simp [g2])
  refine ⟨hd1, hd2, ?_, ?_, ?_⟩
  · intro k; obtain ⟨C, hC⟩ := hdec 0 k
    refine ⟨max C 0, le_max_right _ _, fun u => ?_⟩
    have h := hC u; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · intro k; obtain ⟨C, hC⟩ := hdec 1 k
    refine ⟨max C 0 * ‖w‖, by positivity, fun u => ?_⟩
    have h := hC u; rw [norm_iteratedFDeriv_one] at h
    calc (1 + ‖u‖) ^ k * |fderiv ℝ g u w|
        ≤ (1 + ‖u‖) ^ k * (‖fderiv ℝ g u‖ * ‖w‖) := by
          gcongr; rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
      _ = ((1 + ‖u‖) ^ k * ‖fderiv ℝ g u‖) * ‖w‖ := by ring
      _ ≤ max C 0 * ‖w‖ := by gcongr; exact h.trans (le_max_left _ _)
  · intro k; obtain ⟨C, hC⟩ := hdec 2 k
    refine ⟨max C 0 * ‖w‖ ^ 2, by positivity, fun u => ?_⟩
    have h := hC u
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
    calc (1 + ‖u‖) ^ k * |fderiv ℝ (fderiv ℝ g) u w w|
        ≤ (1 + ‖u‖) ^ k * (‖fderiv ℝ (fderiv ℝ g) u w‖ * ‖w‖) := by
          gcongr; rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 + ‖u‖) ^ k * (‖fderiv ℝ (fderiv ℝ g) u‖ * ‖w‖ * ‖w‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ((1 + ‖u‖) ^ k * ‖fderiv ℝ (fderiv ℝ g) u‖) * ‖w‖ ^ 2 := by ring
      _ ≤ max C 0 * ‖w‖ ^ 2 := by gcongr; exact h.trans (le_max_left _ _)

/-- Helper: 1D rapid-decay integrability `∫ (1 + |s|)^{-2} < ∞`. -/
private lemma integrable_inv_one_add_abs_sq_real :
    Integrable (fun s : ℝ => ((1 + |s|) ^ 2)⁻¹) := by
  have hpos : IntegrableOn (fun x : ℝ => ((1 + x) ^ 2)⁻¹) (Ioi 0) := by
    have h1 := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
    have hpre : (fun x : ℝ => x + 1) ⁻¹' Ioi (1 : ℝ) = Ioi 0 := by ext x; simp
    have hmp : MeasurePreserving (fun x : ℝ => x + 1) volume volume :=
      ⟨measurable_add_const 1, map_add_right_eq_self volume 1⟩
    have hcomp : IntegrableOn (fun x : ℝ => (x + 1) ^ (-2 : ℝ)) (Ioi 0) := by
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

/-- Lower bound comparing lattice coordinates `(s, t)` to `‖(s + t/2) + i b t‖`. -/
private lemma lat_coord_norm_ge (s t : ℝ) :
    let z : ℂ := ((s + t / 2 : ℝ) : ℂ) + Complex.I * ((b * t : ℝ) : ℂ)
    (1 / 4 : ℝ) * (|s| + |t|) ≤ ‖z‖ := by
  intro z
  have hzre : z.re = s + t / 2 := by
    simp [z, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
  have hzim : z.im = b * t := by
    simp [z, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
  have h1 : |s + t / 2| ≤ ‖z‖ := hzre ▸ Complex.abs_re_le_norm z
  have h2 : |b * t| ≤ ‖z‖ := hzim ▸ Complex.abs_im_le_norm z
  have hb_lo : (4 / 5 : ℝ) ≤ b := by
    unfold b
    have hsq : (4 / 5 : ℝ) ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have ht : |t| ≤ (5 / 4 : ℝ) * ‖z‖ := by
    rw [abs_mul, abs_of_pos b_pos] at h2; nlinarith [abs_nonneg t]
  have hs : |s| ≤ (13 / 8 : ℝ) * ‖z‖ := by
    have hsub : |s| ≤ |s + t / 2| + |t| / 2 := by
      have := abs_sub (s + t / 2) (t / 2)
      rw [add_sub_cancel_right, abs_div, show |(2 : ℝ)| = 2 by norm_num] at this; exact this
    linarith
  linarith [norm_nonneg z]

/-- Summability of `1 / (1 + |n|)^2` over `ℤ`. -/
private lemma summable_int_inv_one_add_sq :
    Summable (fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹) := by
  have h : Summable (fun n : ℤ => (|(n : ℝ)|) ^ (-2 : ℝ)) :=
    Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)
  refine ((summable_of_ne_finset_zero (s := ({0} : Finset ℤ))
    (f := fun n : ℤ => if n = 0 then (1 : ℝ) else 0) (fun n hn => by
      simp only [Finset.mem_singleton] at hn; exact ite_eq_right hn)).add h).of_nonneg_of_le
    (fun _ => by positivity) fun n => ?_
  by_cases h0 : n = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte, zero_add]
    have hpos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr h0)
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (by nlinarith)

/-- 1D Fourier integral decay `O(|ξ|^{-4})` from 4× integration by parts. -/
private lemma norm_fourier_1d_le_inv_pow_four {g g1 g2 g3 g4 : ℝ → ℂ} {ξ : ℝ} (hξ : ξ ≠ 0)
    (hd1 : ∀ s, HasDerivAt g (g1 s) s) (hd2 : ∀ s, HasDerivAt g1 (g2 s) s)
    (hd3 : ∀ s, HasDerivAt g2 (g3 s) s) (hd4 : ∀ s, HasDerivAt g3 (g4 s) s)
    (hi0 : Integrable g) (hi1 : Integrable g1) (hi2 : Integrable g2)
    (hi3 : Integrable g3) (hi4 : Integrable g4)
    (ht0 : Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0))
    (ht1 : Tendsto g1 atTop (𝓝 0) ∧ Tendsto g1 atBot (𝓝 0))
    (ht2 : Tendsto g2 atTop (𝓝 0) ∧ Tendsto g2 atBot (𝓝 0))
    (ht3 : Tendsto g3 atTop (𝓝 0) ∧ Tendsto g3 atBot (𝓝 0)) :
    ‖∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) * g s‖ ≤
      (∫ s : ℝ, ‖g4 s‖) / (16 * Real.pi ^ 4 * ξ ^ 4) := by
  have h1 := ibp_fourier_1d hξ hd1 hi0 hi1 ht0.1 ht0.2
  have h2 := ibp_fourier_1d hξ hd2 hi1 hi2 ht1.1 ht1.2
  have h3 := ibp_fourier_1d hξ hd3 hi2 hi3 ht2.1 ht2.2
  have h4 := ibp_fourier_1d hξ hd4 hi3 hi4 ht3.1 ht3.2
  rw [h1, h2, h3, h4]
  have hn : ‖(2 * Real.pi * Complex.I * (ξ : ℂ))‖ = 2 * Real.pi * |ξ| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
  simp only [← mul_assoc]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, hn]
  have hbd : ‖∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) * g4 s‖ ≤ ∫ s : ℝ, ‖g4 s‖ :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun s => by
      dsimp only; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]))
  calc (2 * Real.pi * |ξ|)⁻¹ * (2 * Real.pi * |ξ|)⁻¹ * (2 * Real.pi * |ξ|)⁻¹ * (2 * Real.pi * |ξ|)⁻¹ * _
      ≤ ((2 * Real.pi * |ξ|) ^ 4)⁻¹ * ∫ s : ℝ, ‖g4 s‖ := by
        rw [← inv_pow, show (2 * Real.pi * |ξ|)⁻¹ * (2 * Real.pi * |ξ|)⁻¹ * (2 * Real.pi * |ξ|)⁻¹ * (2 * Real.pi * |ξ|)⁻¹ =
          ((2 * Real.pi * |ξ|)⁻¹) ^ 4 by ring]; gcongr
    _ = (∫ s : ℝ, ‖g4 s‖) / (16 * Real.pi ^ 4 * ξ ^ 4) := by
        rw [div_eq_mul_inv, mul_comm]; congr 2
        have h4x : |ξ| ^ 4 = ξ ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
        rw [mul_pow, mul_pow, h4x]; ring

/-- 2D Fourier transform of a real even `C^∞` rapidly decaying function satisfies
    `(1 + ‖w‖)^4 * |FTg w| ≤ K`, hence `FTg` is integrable on `ℂ` and summable on `dualL`. -/
lemma ft_decay_pow_four {g : ℂ → ℝ} (hg : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) g) (heven : ∀ z, g (-z) = g z)
    (hdec : ∀ j k : ℕ, ∃ C : ℝ, ∀ z : ℂ, (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ j g z‖ ≤ C) :
    let FTg := fun w : ℂ => ∫ z : ℂ, g z * Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im))
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℂ, (1 + ‖w‖) ^ 4 * |FTg w| ≤ K := by
  intro FTg
  have hg_int : Integrable g :=
    (rapid_decay_integrable hg.continuous (fun k => let ⟨C, hC⟩ := hdec 0 k;
      ⟨C, fun z => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC z⟩) 0).mono'
      hg.continuous.aestronglyMeasurable (ae_of_all _ fun z => by simp)
  -- Directional derivative helper up to order 4 along any unit vector `u : ℂ` (`u = 1` or `u = I`)
  have hdir4 : ∀ u : ℂ, ‖u‖ = 1 → ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ,
      (w.re * u.re + w.im * u.im) ^ 4 * |FTg w| ≤ B := by
    intro u hu
    -- Define the 4 iterated directional derivatives of g along u
    let d0 : ℂ → ℝ := g
    let d1 : ℂ → ℝ := fun z => fderiv ℝ d0 z u
    let d2 : ℂ → ℝ := fun z => fderiv ℝ d1 z u
    let d3 : ℂ → ℝ := fun z => fderiv ℝ d2 z u
    let d4 : ℂ → ℝ := fun z => fderiv ℝ d3 z u
    have hsm0 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) d0 := hg
    have hsm1 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) d1 := ((ContinuousLinearMap.apply ℝ ℝ u).contDiff.comp (hsm0.fderiv_right cInf_add_one_le))
    have hsm2 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) d2 := ((ContinuousLinearMap.apply ℝ ℝ u).contDiff.comp (hsm1.fderiv_right cInf_add_one_le))
    have hsm3 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) d3 := ((ContinuousLinearMap.apply ℝ ℝ u).contDiff.comp (hsm2.fderiv_right cInf_add_one_le))
    have hsm4 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) d4 := ((ContinuousLinearMap.apply ℝ ℝ u).contDiff.comp (hsm3.fderiv_right cInf_add_one_le))
    have hd_line : ∀ (f : ℂ → ℝ), ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) f → ∀ (z : ℂ) (s : ℝ),
        HasDerivAt (fun t : ℝ => f (z + (t : ℂ) * u)) (fderiv ℝ f (z + (s : ℂ) * u) u) s := fun f hf z s => by
      have hl : HasDerivAt (fun t : ℝ => z + (t : ℂ) * u) u s :=
        (((hasDerivAt_id s).ofReal_comp.mul_const u).const_add z).congr_deriv (by simp)
      exact (hf.differentiable cInf_ne_zero (z + (s : ℂ) * u)).hasFDerivAt.comp_hasDerivAt s hl
    -- Show iterated directional derivative `d_j` satisfies `‖iteratedFDeriv ℝ k d_j z‖ ≤ ‖iteratedFDeriv ℝ (k+j) g z‖`
    have hstep_dec : ∀ (f : ℂ → ℝ), ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) f →
        (∀ m k : ℕ, ∃ C : ℝ, ∀ z : ℂ, (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ m f z‖ ≤ C) →
        ∀ m k : ℕ, ∃ C : ℝ, ∀ z : ℂ, (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ m (fun z => fderiv ℝ f z u) z‖ ≤ C := by
      intro f hf hfd m k
      obtain ⟨C, hC⟩ := hfd (m + 1) k
      refine ⟨max C 0, fun z => ?_⟩
      -- `iteratedFDeriv m (fun z => (apply u) (fderiv f z)) z` bounded by `‖u‖ * ‖iteratedFDeriv m (fderiv f) z‖`
      let L : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
      have hL_norm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
        calc ‖T u‖ ≤ ‖T‖ * ‖u‖ := ContinuousLinearMap.le_opNorm T u
          _ = 1 * ‖T‖ := by rw [hu]; ring
      have hcomp := L.norm_iteratedFDeriv_comp_left (f := fderiv ℝ f)
        (hf.fderiv_right cInf_add_one_le).contDiffAt (n := m) (x := z) (cInf_nat_le m)
      have h2 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f) (x := z) (n := m)
      calc (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ m (L ∘ fderiv ℝ f) z‖
          ≤ (1 + ‖z‖) ^ k * (‖L‖ * ‖iteratedFDeriv ℝ m (fderiv ℝ f) z‖) := by gcongr
        _ ≤ (1 + ‖z‖) ^ k * (1 * ‖iteratedFDeriv ℝ (m + 1) f z‖) := by
            rw [h2]; gcongr
        _ = (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ (m + 1) f z‖ := by ring
        _ ≤ max C 0 := (hC z).trans (le_max_left _ _)
    have hd1_dec := hstep_dec d0 hsm0 hdec
    have hd2_dec := hstep_dec d1 hsm1 hd1_dec
    have hd3_dec := hstep_dec d2 hsm2 hd2_dec
    have hd4_dec := hstep_dec d3 hsm3 hd3_dec
    have hdj_int : ∀ (f : ℂ → ℝ), Continuous f →
        (∀ m k : ℕ, ∃ C : ℝ, ∀ z : ℂ, (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ m f z‖ ≤ C) →
        Integrable f := fun f hf hfd =>
      (rapid_decay_integrable hf (fun k => let ⟨C, hC⟩ := hfd 0 k;
        ⟨C, fun z => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC z⟩) 0).mono'
        hf.aestronglyMeasurable (ae_of_all _ fun z => by simp)
    have hI0 := hdj_int d0 hsm0.continuous hdec
    have hI1 := hdj_int d1 hsm1.continuous hd1_dec
    have hI2 := hdj_int d2 hsm2.continuous hd2_dec
    have hI3 := hdj_int d3 hsm3.continuous hd3_dec
    have hI4 := hdj_int d4 hsm4.continuous hd4_dec
    let B : ℝ := (∫ z : ℂ, ‖d4 z‖) / (16 * Real.pi ^ 4)
    refine ⟨B, by dsimp only [B]; positivity, fun w => ?_⟩
    set ξ : ℝ := w.re * u.re + w.im * u.im
    by_cases hξ0 : ξ = 0
    · rw [hξ0]; simp; dsimp only [B]; positivity
    · -- Rotate by unitary `u` so `u` becomes `1`, apply Fubini and `norm_fourier_1d_le_inv_pow_four`!
      let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
        { toFun := fun z => u * z
          invFun := fun z => starRingEnd ℂ u * z
          map_add' := fun a c => mul_add u a c
          map_smul' := fun r a => by simp [Complex.real_smul]; ring
          left_inv := fun z => by
            dsimp only
            rw [← mul_assoc, Complex.conj_mul', show (‖u‖ : ℂ) ^ 2 = 1 by rw [hu]; norm_num, one_mul]
          right_inv := fun z => by
            dsimp only
            rw [← mul_assoc, Complex.mul_conj', show (‖u‖ : ℂ) ^ 2 = 1 by rw [hu]; norm_num, one_mul]
          norm_map' := fun z => by
            change ‖u * z‖ = ‖z‖; rw [norm_mul, hu, one_mul] }
      have hrot_eq : ∀ z : ℂ, rot z = (z.re : ℂ) * u + (z.im : ℂ) * (Complex.I * u) := fun z => by
        change u * z = _
        have : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
        conv_lhs => rw [this]
        ring
      have hrot_mp := rot.measurePreserving
      have hFT_eq : (FTg w : ℂ) = 𝓕 (fun z : ℂ => (g z : ℂ)) w := (fourier_C_real_even heven hg_int w).symm
      have hint_p : Integrable (fun p : ℝ × ℝ =>
          Complex.exp (↑(-2 * Real.pi * p.1 * ξ) * Complex.I) *
            (Complex.exp (↑(-2 * Real.pi * p.2 * (w.re * (Complex.I * u).re + w.im * (Complex.I * u).im)) * Complex.I) *
              (d0 ((p.2 : ℂ) * (Complex.I * u) + (p.1 : ℂ) * u) : ℂ))) (volume.prod volume) := by
        have hg_rot : Integrable (fun p : ℝ × ℝ => d0 ((p.2 : ℂ) * (Complex.I * u) + (p.1 : ℂ) * u)) (volume.prod volume) := by
          have h1 := (hrot_mp.integrable_comp_emb rot.toHomeomorph.measurableEmbedding).mpr hI0
          have h2 := (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
            Complex.measurableEquivRealProd.symm.measurableEmbedding
            (g := fun z : ℂ => d0 (rot z))).mpr h1
          exact h2.congr (ae_of_all _ fun ⟨s, y⟩ => by
            change d0 (rot (Complex.measurableEquivRealProd.symm (s, y))) =
              d0 ((y : ℂ) * (Complex.I * u) + (s : ℂ) * u)
            congr 1; rw [hrot_eq]; simp; ring)
        have hc_p : Continuous (fun p : ℝ × ℝ =>
            Complex.exp (↑(-2 * Real.pi * p.1 * ξ) * Complex.I) *
              (Complex.exp (↑(-2 * Real.pi * p.2 * (w.re * (Complex.I * u).re + w.im * (Complex.I * u).im)) * Complex.I) *
                (d0 ((p.2 : ℂ) * (Complex.I * u) + (p.1 : ℂ) * u) : ℂ))) :=
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_fst).mul continuous_const)).mul continuous_const)).mul
          ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_snd).mul continuous_const)).mul continuous_const)).mul
          (Complex.continuous_ofReal.comp (hsm0.continuous.comp
            (((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).add
             ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)))))
        refine hg_rot.norm.mono' hc_p.aestronglyMeasurable (ae_of_all _ fun ⟨s, y⟩ => by
          dsimp only
          rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
            one_mul, one_mul, Complex.norm_real])
      have hFT_rot : (FTg w : ℂ) =
          ∫ y : ℝ, ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) *
            (Complex.exp (↑(-2 * Real.pi * y * (w.re * (Complex.I * u).re + w.im * (Complex.I * u).im)) * Complex.I) *
              (d0 ((y : ℂ) * (Complex.I * u) + (s : ℂ) * u) : ℂ)) := by
        rw [hFT_eq, Real.fourier_eq', ← hrot_mp.integral_comp rot.toHomeomorph.measurableEmbedding]
        have hcomp_eq : (fun z : ℂ => Complex.exp (↑(-2 * Real.pi * (inner ℝ (rot z) (w))) * Complex.I) • (g (rot z) : ℂ)) =
            fun z : ℂ => Complex.exp (↑(-2 * Real.pi * z.re * ξ) * Complex.I) *
              (Complex.exp (↑(-2 * Real.pi * z.im * (w.re * (Complex.I * u).re + w.im * (Complex.I * u).im)) * Complex.I) *
                (d0 ((z.im : ℂ) * (Complex.I * u) + (z.re : ℂ) * u) : ℂ)) := by
          ext z; rw [smul_eq_mul, inner_C_eq]
          have hr := hrot_eq z
          have hre : (rot z).re = z.re * u.re + z.im * (Complex.I * u).re := by
            rw [hr]; simp [Complex.add_re, Complex.mul_re]
          have him : (rot z).im = z.re * u.im + z.im * (Complex.I * u).im := by
            rw [hr]; simp [Complex.add_im, Complex.mul_im]
          have hz_eq : (z.im : ℂ) * (Complex.I * u) + (z.re : ℂ) * u = rot z := by rw [hr]; ring
          rw [hz_eq, ← mul_assoc, ← Complex.exp_add]; congr 2
          rw [hre, him]; dsimp only [ξ]; push_cast; ring
        rw [hcomp_eq, ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
          Complex.measurableEquivRealProd.symm.measurableEmbedding]
        have heq_p : (∫ p : ℝ × ℝ,
            Complex.exp (↑(-2 * Real.pi * (Complex.measurableEquivRealProd.symm p).re * ξ) * Complex.I) *
              (Complex.exp (↑(-2 * Real.pi * (Complex.measurableEquivRealProd.symm p).im * (w.re * (Complex.I * u).re + w.im * (Complex.I * u).im)) * Complex.I) *
                (d0 (((Complex.measurableEquivRealProd.symm p).im : ℂ) * (Complex.I * u) + ((Complex.measurableEquivRealProd.symm p).re : ℂ) * u) : ℂ))
              ∂(volume.prod volume)) =
            ∫ p : ℝ × ℝ,
              Complex.exp (↑(-2 * Real.pi * p.1 * ξ) * Complex.I) *
                (Complex.exp (↑(-2 * Real.pi * p.2 * (w.re * (Complex.I * u).re + w.im * (Complex.I * u).im)) * Complex.I) *
                  (d0 ((p.2 : ℂ) * (Complex.I * u) + (p.1 : ℂ) * u) : ℂ)) ∂(volume.prod volume) :=
          integral_congr_ae (ae_of_all _ fun ⟨s, y⟩ => by simp)
        exact heq_p.trans (MeasureTheory.integral_prod_symm _ hint_p)
      -- Apply 1D IBP×4 to each fixed y : ℝ!
      have hslice : ∀ y : ℝ,
          ‖∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) *
            (Complex.exp (↑(-2 * Real.pi * y * (w.re * (Complex.I * u).re + w.im * (Complex.I * u).im)) * Complex.I) *
              (d0 ((y : ℂ) * (Complex.I * u) + (s : ℂ) * u) : ℂ))‖ ≤
          (∫ s : ℝ, ‖d4 ((y : ℂ) * (Complex.I * u) + (s : ℂ) * u)‖) / (16 * Real.pi ^ 4 * ξ ^ 4) := by
        intro y
        let z0 : ℂ := (y : ℂ) * (Complex.I * u)
        let ec : ℂ := Complex.exp (↑(-2 * Real.pi * y * (w.re * (Complex.I * u).re + w.im * (Complex.I * u).im)) * Complex.I)
        have hslice_int : ∀ (f : ℂ → ℝ), Continuous f →
            (∀ m k : ℕ, ∃ C : ℝ, ∀ z : ℂ, (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ m f z‖ ≤ C) →
            Integrable (fun s : ℝ => (f (z0 + (s : ℂ) * u) : ℂ)) ∧
            Tendsto (fun s : ℝ => (f (z0 + (s : ℂ) * u) : ℂ)) atTop (𝓝 0) ∧
            Tendsto (fun s : ℝ => (f (z0 + (s : ℂ) * u) : ℂ)) atBot (𝓝 0) := by
          intro f hf hfd
          obtain ⟨C, hC⟩ := hfd 0 2
          have hnorm_s : ∀ s : ℝ, |s| ≤ ‖z0 + (s : ℂ) * u‖ + ‖z0‖ := fun s => by
            have := norm_sub_le (z0 + (s : ℂ) * u) z0
            rw [add_sub_cancel_left, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs] at this
            exact this
          have hbd : ∀ s : ℝ, ‖(f (z0 + (s : ℂ) * u) : ℂ)‖ ≤ max C 0 * (1 + ‖z0‖) ^ 2 * ((1 + |s|) ^ 2)⁻¹ := fun s => by
            have hc := hC (z0 + (s : ℂ) * u)
            rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hc
            have h1 : 1 + |s| ≤ (1 + ‖z0‖) * (1 + ‖z0 + (s : ℂ) * u‖) := by
              nlinarith [hnorm_s s, norm_nonneg z0, norm_nonneg (z0 + (s : ℂ) * u)]
            have h2 := pow_le_pow_left₀ (by linarith [abs_nonneg s]) h1 2
            rw [Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
            calc |f (z0 + (s : ℂ) * u)| * (1 + |s|) ^ 2
                ≤ |f (z0 + (s : ℂ) * u)| * ((1 + ‖z0‖) ^ 2 * (1 + ‖z0 + (s : ℂ) * u‖) ^ 2) := by
                  rw [← mul_pow]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
              _ = (1 + ‖z0‖) ^ 2 * ((1 + ‖z0 + (s : ℂ) * u‖) ^ 2 * |f (z0 + (s : ℂ) * u)|) := by ring
              _ ≤ max C 0 * (1 + ‖z0‖) ^ 2 := by nlinarith [hc.trans (le_max_left C 0), sq_nonneg (1 + ‖z0‖)]
          have hi : Integrable (fun s : ℝ => (f (z0 + (s : ℂ) * u) : ℂ)) :=
            (integrable_inv_one_add_abs_sq_real.const_mul _).mono'
              (Complex.continuous_ofReal.comp (hf.comp (by fun_prop))).aestronglyMeasurable
              (ae_of_all _ hbd)
          have htop := squeeze_zero_norm hbd (by
            simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := max C 0 * (1 + ‖z0‖) ^ 2)).div_atTop
              ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
                (tendsto_const_nhds.add_atTop tendsto_abs_atTop_atTop)))
          have hbot := squeeze_zero_norm hbd (by
            simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := max C 0 * (1 + ‖z0‖) ^ 2)).div_atTop
              ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
                (tendsto_const_nhds.add_atTop tendsto_abs_atBot_atTop)))
          exact ⟨hi, htop, hbot⟩
        have hs0 := hslice_int d0 hsm0.continuous hdec
        have hs1 := hslice_int d1 hsm1.continuous hd1_dec
        have hs2 := hslice_int d2 hsm2.continuous hd2_dec
        have hs3 := hslice_int d3 hsm3.continuous hd3_dec
        have hs4 := hslice_int d4 hsm4.continuous hd4_dec
        have hpull : (∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) * (ec * (d0 (z0 + (s : ℂ) * u) : ℂ))) =
            ec * ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) * (d0 (z0 + (s : ℂ) * u) : ℂ) := by
          rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun s => by ring)
        rw [hpull, norm_mul, show ‖ec‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
        have hbd := norm_fourier_1d_le_inv_pow_four hξ0
          (fun s => (hd_line d0 hsm0 z0 s).ofReal_comp)
          (fun s => (hd_line d1 hsm1 z0 s).ofReal_comp)
          (fun s => (hd_line d2 hsm2 z0 s).ofReal_comp)
          (fun s => (hd_line d3 hsm3 z0 s).ofReal_comp)
          hs0.1 hs1.1 hs2.1 hs3.1 hs4.1
          ⟨hs0.2.1, hs0.2.2⟩ ⟨hs1.2.1, hs1.2.2⟩ ⟨hs2.2.1, hs2.2.2⟩ ⟨hs3.2.1, hs3.2.2⟩
        simpa [Complex.norm_real] using hbd
      have hd4_prod : Integrable (fun p : ℝ × ℝ => ‖d4 ((p.2 : ℂ) * (Complex.I * u) + (p.1 : ℂ) * u)‖) (volume.prod volume) := by
        have h1 := (hrot_mp.integrable_comp_emb rot.toHomeomorph.measurableEmbedding).mpr hI4.norm
        have h2 := (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
          Complex.measurableEquivRealProd.symm.measurableEmbedding
          (g := fun z : ℂ => ‖d4 (rot z)‖)).mpr h1
        exact h2.congr (ae_of_all _ fun ⟨s, y⟩ => by
          change ‖d4 (rot (Complex.measurableEquivRealProd.symm (s, y)))‖ =
            ‖d4 ((y : ℂ) * (Complex.I * u) + (s : ℂ) * u)‖
          congr 2; rw [hrot_eq]; simp; ring)
      have hnorm_ft : |FTg w| ≤ (∫ z : ℂ, ‖d4 z‖) / (16 * Real.pi ^ 4 * ξ ^ 4) := by
        have : |FTg w| = ‖(FTg w : ℂ)‖ := (Complex.norm_real _).symm
        rw [this, hFT_rot]
        calc ‖∫ y : ℝ, _‖
            ≤ ∫ y : ℝ, ‖∫ s : ℝ, _‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ y : ℝ, (∫ s : ℝ, ‖d4 ((y : ℂ) * (Complex.I * u) + (s : ℂ) * u)‖) / (16 * Real.pi ^ 4 * ξ ^ 4) := by
              refine integral_mono ?_ (hd4_prod.integral_prod_right.div_const _) hslice
              refine (hd4_prod.integral_prod_right.div_const _).mono'
                hint_p.integral_prod_right.aestronglyMeasurable.norm
                (ae_of_all _ fun y => by
                  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hslice y)
          _ = (∫ y : ℝ, ∫ s : ℝ, ‖d4 ((y : ℂ) * (Complex.I * u) + (s : ℂ) * u)‖) / (16 * Real.pi ^ 4 * ξ ^ 4) :=
              integral_div _ _
          _ = (∫ z : ℂ, ‖d4 z‖) / (16 * Real.pi ^ 4 * ξ ^ 4) := by
              congr 1
              rw [← MeasureTheory.integral_prod_symm _ hd4_prod]
              have h1 : (∫ p : ℝ × ℝ, ‖d4 ((p.2 : ℂ) * (Complex.I * u) + (p.1 : ℂ) * u)‖ ∂(volume.prod volume)) =
                  ∫ p : ℝ × ℝ, ‖d4 (rot (Complex.measurableEquivRealProd.symm p))‖ ∂(volume.prod volume) :=
                integral_congr_ae (ae_of_all _ fun ⟨s, y⟩ => by
                  change ‖d4 ((y : ℂ) * (Complex.I * u) + (s : ℂ) * u)‖ =
                    ‖d4 (rot (Complex.measurableEquivRealProd.symm (s, y)))‖
                  congr 2; rw [hrot_eq]; simp; ring)
              rw [h1, ← Measure.volume_eq_prod ℝ ℝ,
                Complex.volume_preserving_equiv_real_prod.symm.integral_comp
                  Complex.measurableEquivRealProd.symm.measurableEmbedding (fun z : ℂ => ‖d4 (rot z)‖)]
              exact hrot_mp.integral_comp rot.toHomeomorph.measurableEmbedding (fun z : ℂ => ‖d4 z‖)
      have hξ4_pos : 0 < ξ ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact pow_pos (sq_pos_of_ne_zero hξ0) 2
      calc ξ ^ 4 * |FTg w|
          ≤ ξ ^ 4 * ((∫ z : ℂ, ‖d4 z‖) / (16 * Real.pi ^ 4 * ξ ^ 4)) := by gcongr
        _ = B := by dsimp only [B]; field_simp [Real.pi_ne_zero, hξ4_pos.ne']
  obtain ⟨B1, hB1, hre_bd⟩ := hdir4 1 (by simp)
  obtain ⟨B2, hB2, him_bd⟩ := hdir4 Complex.I (by simp)
  let B0 : ℝ := ∫ z : ℂ, |g z|
  refine ⟨12 * (B0 + B1 + B2), by dsimp only [B0]; positivity, fun w => ?_⟩
  have h0 : |FTg w| ≤ B0 := by
    calc |∫ z : ℂ, g z * Real.cos _|
        ≤ ∫ z : ℂ, |g z * Real.cos _| := abs_integral_le_integral_abs
      _ ≤ ∫ z : ℂ, |g z| := by
          refine integral_mono ?_ hg_int.abs fun z => by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
          exact hg_int.abs.mono' (hg.continuous.mul (Real.continuous_cos.comp (by fun_prop))).abs.aestronglyMeasurable
            (ae_of_all _ fun z => by
              rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have h1 : w.re ^ 4 * |FTg w| ≤ B1 := by simpa using hre_bd w
  have h2 : w.im ^ 4 * |FTg w| ≤ B2 := by simpa using him_bd w
  have hnorm_poly : (1 + ‖w‖) ^ 4 ≤ 12 * (1 + w.re ^ 4 + w.im ^ 4) := by
    have hnsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have ha : (1 + ‖w‖) ^ 2 ≤ 2 * (1 + ‖w‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖w‖)]
    have hb : (1 + ‖w‖) ^ 4 ≤ 4 * (1 + ‖w‖ ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) ha 2
      linarith [show ((1 + ‖w‖) ^ 2) ^ 2 = (1 + ‖w‖) ^ 4 by ring,
        show (2 * (1 + ‖w‖ ^ 2)) ^ 2 = 4 * (1 + ‖w‖ ^ 2) ^ 2 by ring]
    have hc : (1 + w.re ^ 2 + w.im ^ 2) ^ 2 ≤ 3 * (1 + w.re ^ 4 + w.im ^ 4) := by
      nlinarith [sq_nonneg (w.re ^ 2 - w.im ^ 2), sq_nonneg (1 - w.re ^ 2), sq_nonneg (1 - w.im ^ 2)]
    rw [hnsq] at hb; linarith
  calc (1 + ‖w‖) ^ 4 * |FTg w|
      ≤ 12 * (1 + w.re ^ 4 + w.im ^ 4) * |FTg w| := mul_le_mul_of_nonneg_right hnorm_poly (abs_nonneg _)
    _ = 12 * (|FTg w| + w.re ^ 4 * |FTg w| + w.im ^ 4 * |FTg w|) := by ring
    _ ≤ 12 * (B0 + B1 + B2) := by linarith

/-- Helper: `1 + |p.1| + |p.2| ≤ 4 * (1 + ‖dualL p‖)` so `‖dualL p‖^{-4}` dominates `((1+|k|)^2 (1+|l|)^2)⁻¹`. -/
private lemma dualL_norm_lower (q : ℤ × ℤ) :
    (1 + |(q.1 : ℝ)|) * (1 + |(q.2 : ℝ)|) ≤ 16 * (1 + ‖dualL q‖) ^ 2 := by
  have hb_le : b ≤ 1 := by
    unfold b
    have : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    linarith
  have h1 : |(q.1 : ℝ)| ≤ ‖dualL q‖ := by
    have hm := Complex.abs_re_le_norm (dualL q)
    have hre : (dualL q).re = (q.1 : ℝ) := by
      dsimp only [dualL]
      rw [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rwa [hre] at hm
  have h2 : |(q.2 : ℝ) - (q.1 : ℝ) / 2| ≤ ‖dualL q‖ := by
    have hm := Complex.abs_im_le_norm (dualL q)
    have him : (dualL q).im = ((q.2 : ℝ) - (q.1 : ℝ) / 2) / b := by
      dsimp only [dualL]
      rw [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [him, abs_div, abs_of_pos b_pos, div_le_iff₀ b_pos] at hm
    nlinarith [norm_nonneg (dualL q), abs_nonneg ((q.2 : ℝ) - (q.1 : ℝ) / 2)]
  have h3 : |(q.2 : ℝ)| ≤ 2 * ‖dualL q‖ := by
    have ha := abs_add_le ((q.2 : ℝ) - (q.1 : ℝ) / 2) ((q.1 : ℝ) / 2)
    rw [sub_add_cancel, abs_div, show |(2 : ℝ)| = 2 by norm_num] at ha
    linarith [h1, h2, norm_nonneg (dualL q)]
  nlinarith [norm_nonneg (dualL q), abs_nonneg (q.1 : ℝ), abs_nonneg (q.2 : ℝ), h1, h3]

/-- Helper: pushforward of Lebesgue measure on `ℝ × ℝ` under `(s, t) ↦ (s + t/2, b*t)`. -/
private lemma map_lat_lin_volume :
    Measure.map (fun p : ℝ × ℝ => (p.1 + p.2 / 2, b * p.2)) volume =
      ENNReal.ofReal b⁻¹ • volume := by
  let shear : (ℝ × ℝ) → (ℝ × ℝ) := fun p => (p.1 + p.2 / 2, p.2)
  let scale : (ℝ × ℝ) → (ℝ × ℝ) := fun p => (p.1, b * p.2)
  have hsh_meas : Measurable shear :=
    (measurable_fst.add (measurable_snd.div_const 2)).prodMk measurable_snd
  have hsc_meas : Measurable scale :=
    measurable_fst.prodMk (measurable_const_mul b |>.comp measurable_snd)
  have hsh_map : Measure.map shear volume = volume := by
    rw [Measure.volume_eq_prod]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf hsh_meas,
      MeasureTheory.lintegral_prod (fun p => f (shear p)) (hf.comp hsh_meas).aemeasurable,
      MeasureTheory.lintegral_prod f hf.aemeasurable]
    have hswap : ∀ (F : ℝ × ℝ → ℝ≥0∞), Measurable F →
        (∫⁻ s, ∫⁻ t, F (s, t)) = ∫⁻ t, ∫⁻ s, F (s, t) := fun F hF =>
      MeasureTheory.lintegral_lintegral_swap hF.aemeasurable
    rw [hswap (fun p => f (shear p)) (hf.comp hsh_meas), hswap f hf]
    exact lintegral_congr fun t => lintegral_add_right_eq_self (fun s => f (s, t)) (t / 2)
  have hsc_map : Measure.map scale volume = ENNReal.ofReal b⁻¹ • volume := by
    rw [Measure.volume_eq_prod]
    have h1 : Measure.map scale (volume.prod volume) =
        (Measure.map id volume).prod (Measure.map (fun t : ℝ => b * t) volume) :=
      (Measure.map_prod_map volume volume measurable_id (measurable_const_mul b)).symm
    rw [h1, Measure.map_id, Real.map_volume_mul_left b_pos.ne', abs_of_pos (inv_pos.mpr b_pos),
      Measure.prod_smul_right]
  have hcomp : (fun p : ℝ × ℝ => (p.1 + p.2 / 2, b * p.2)) = scale ∘ shear := rfl
  rw [hcomp, ← Measure.map_map hsc_meas hsh_meas, hsh_map, hsc_map]

private noncomputable def latE1 : ℂ := 1
private noncomputable def latE2 : ℂ := (1 / 2 : ℂ) + Complex.I * (b : ℂ)
private noncomputable def latPhi (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) * latE1 + (p.2 : ℂ) * latE2
private noncomputable def latHk (g : ℂ → ℝ) (k : ℤ) (t : ℝ) : ℂ :=
  ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * (k : ℝ)) * Complex.I) * (g (latPhi (s, t)) : ℂ)

private lemma latPhi_eq (s t : ℝ) :
    latPhi (s, t) = ((s + t / 2 : ℝ) : ℂ) + Complex.I * ((b * t : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [latPhi, latE1, latE2] <;> ring

private lemma latPhi_cont : Continuous latPhi :=
  ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

private lemma latPhi_s_cont (t : ℝ) : Continuous (fun s : ℝ => latPhi (s, t)) := by
  change Continuous (fun s : ℝ => (s : ℂ) * latE1 + (t : ℂ) * latE2)
  exact (Complex.continuous_ofReal.mul continuous_const).add continuous_const

private lemma latPhi_t_cont (s : ℝ) : Continuous (fun t : ℝ => latPhi (s, t)) := by
  change Continuous (fun t : ℝ => (s : ℂ) * latE1 + (t : ℂ) * latE2)
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private lemma cexp_s_cont (c : ℝ) :
    Continuous (fun s : ℝ => Complex.exp (↑(-2 * Real.pi * s * c) * Complex.I)) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul
      continuous_const)

private lemma lat_coord_bd (s t : ℝ) :
    (1 + |s|) ^ 2 * (1 + |t|) ^ 2 ≤ 256 * (1 + ‖latPhi (s, t)‖) ^ 4 := by
  have hge : (1 / 4 : ℝ) * (|s| + |t|) ≤ ‖latPhi (s, t)‖ := by
    rw [latPhi_eq]; exact lat_coord_norm_ge s t
  have h1 : 1 + |s| ≤ 4 * (1 + ‖latPhi (s, t)‖) := by linarith [abs_nonneg t]
  have h2 : 1 + |t| ≤ 4 * (1 + ‖latPhi (s, t)‖) := by linarith [abs_nonneg s]
  calc (1 + |s|) ^ 2 * (1 + |t|) ^ 2
      ≤ (4 * (1 + ‖latPhi (s, t)‖)) ^ 2 * (4 * (1 + ‖latPhi (s, t)‖)) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2) (pow_le_pow_left₀ (by positivity) h2 2)
          (by positivity) (by positivity)
    _ = 256 * (1 + ‖latPhi (s, t)‖) ^ 4 := by ring

private lemma lat_exists_M {g : ℂ → ℝ}
    (hdec : ∀ j k : ℕ, ∃ C : ℝ, ∀ z : ℂ, (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ j g z‖ ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s t : ℝ,
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |g (latPhi (s, t))| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ g (latPhi (s, t)) latE1| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ (fderiv ℝ g) (latPhi (s, t)) latE1 latE1| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ g (latPhi (s, t)) latE2| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ (fderiv ℝ g) (latPhi (s, t)) latE2 latE2| ≤ M := by
  have hbd_deriv : ∀ (w1 w2 : ℂ) (C0 C1 C2 : ℝ),
      (∀ z, (1 + ‖z‖) ^ 4 * ‖iteratedFDeriv ℝ 0 g z‖ ≤ C0) →
      (∀ z, (1 + ‖z‖) ^ 4 * ‖iteratedFDeriv ℝ 1 g z‖ ≤ C1) →
      (∀ z, (1 + ‖z‖) ^ 4 * ‖iteratedFDeriv ℝ 2 g z‖ ≤ C2) →
      0 ≤ C0 → 0 ≤ C1 → 0 ≤ C2 →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ s t : ℝ,
        (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |g (latPhi (s, t))| ≤ M ∧
        (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ g (latPhi (s, t)) w1| ≤ M ∧
        (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ (fderiv ℝ g) (latPhi (s, t)) w1 w2| ≤ M := by
    intro w1 w2 C0 C1 C2 h0 h1 h2 hC0 hC1 hC2
    let M := 256 * max C0 (max (C1 * ‖w1‖) (C2 * ‖w1‖ * ‖w2‖))
    refine ⟨M, by positivity, fun s t => ⟨?_, ?_, ?_⟩⟩
    · have ha := h0 (latPhi (s, t)); rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at ha
      calc _ ≤ 256 * (1 + ‖latPhi (s, t)‖) ^ 4 * |g (latPhi (s, t))| :=
            mul_le_mul_of_nonneg_right (lat_coord_bd s t) (abs_nonneg _)
        _ = 256 * ((1 + ‖latPhi (s, t)‖) ^ 4 * |g (latPhi (s, t))|) := by ring
        _ ≤ 256 * C0 := by gcongr
        _ ≤ M := by dsimp only [M]; gcongr; exact le_max_left _ _
    · have ha := h1 (latPhi (s, t)); rw [norm_iteratedFDeriv_one] at ha
      calc _ ≤ 256 * (1 + ‖latPhi (s, t)‖) ^ 4 * (‖fderiv ℝ g (latPhi (s, t))‖ * ‖w1‖) := by
            refine mul_le_mul (lat_coord_bd s t) ?_ (abs_nonneg _) (by positivity)
            rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
        _ = 256 * (((1 + ‖latPhi (s, t)‖) ^ 4 * ‖fderiv ℝ g (latPhi (s, t))‖) * ‖w1‖) := by ring
        _ ≤ 256 * (C1 * ‖w1‖) := by gcongr
        _ ≤ M := by dsimp only [M]; gcongr; exact le_trans (le_max_left _ _) (le_max_right _ _)
    · have ha := h2 (latPhi (s, t))
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at ha
      calc _ ≤ 256 * (1 + ‖latPhi (s, t)‖) ^ 4 * (‖fderiv ℝ (fderiv ℝ g) (latPhi (s, t))‖ * ‖w1‖ * ‖w2‖) := by
            refine mul_le_mul (lat_coord_bd s t) ?_ (abs_nonneg _) (by positivity)
            calc |fderiv ℝ (fderiv ℝ g) (latPhi (s, t)) w1 w2|
                ≤ ‖fderiv ℝ (fderiv ℝ g) (latPhi (s, t)) w1‖ * ‖w2‖ := by
                  rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
              _ ≤ ‖fderiv ℝ (fderiv ℝ g) (latPhi (s, t))‖ * ‖w1‖ * ‖w2‖ := by
                  gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = 256 * (((1 + ‖latPhi (s, t)‖) ^ 4 * ‖fderiv ℝ (fderiv ℝ g) (latPhi (s, t))‖) * ‖w1‖ * ‖w2‖) := by ring
        _ ≤ 256 * (C2 * ‖w1‖ * ‖w2‖) := by gcongr
        _ ≤ M := by dsimp only [M]; gcongr; exact le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨c0, hc0⟩ := hdec 0 4
  obtain ⟨c1, hc1⟩ := hdec 1 4
  obtain ⟨c2, hc2⟩ := hdec 2 4
  obtain ⟨M1, hM1, h1⟩ := hbd_deriv latE1 latE1 (max c0 0) (max c1 0) (max c2 0)
    (fun z => (hc0 z).trans (le_max_left _ _)) (fun z => (hc1 z).trans (le_max_left _ _))
    (fun z => (hc2 z).trans (le_max_left _ _)) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
  obtain ⟨M2, _, h2⟩ := hbd_deriv latE2 latE2 (max c0 0) (max c1 0) (max c2 0)
    (fun z => (hc0 z).trans (le_max_left _ _)) (fun z => (hc1 z).trans (le_max_left _ _))
    (fun z => (hc2 z).trans (le_max_left _ _)) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
  exact ⟨max M1 M2, le_trans hM1 (le_max_left _ _), fun s t =>
    ⟨(h1 s t).1.trans (le_max_left _ _), (h1 s t).2.1.trans (le_max_left _ _),
      (h1 s t).2.2.trans (le_max_left _ _), (h2 s t).2.1.trans (le_max_right _ _),
      (h2 s t).2.2.trans (le_max_right _ _)⟩⟩

private lemma lat_hint_s {f : ℝ → ℂ} {A : ℝ} (hc : Continuous f)
    (hbd : ∀ s, (1 + |s|) ^ 2 * ‖f s‖ ≤ A) : Integrable f :=
  (integrable_inv_one_add_abs_sq_real.const_mul (max A 0)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun s => by
      have hp : 0 < (1 + |s|) ^ 2 := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ hp]; linarith [hbd s, le_max_left A 0])

private lemma lat_htend_s {f : ℝ → ℂ} {A : ℝ} (hbd : ∀ s, (1 + |s|) ^ 2 * ‖f s‖ ≤ A) :
    Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) := by
  have htop : Tendsto (fun s : ℝ => max A 0 / (1 + |s|) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (Filter.tendsto_atTop_add_const_left atTop 1 tendsto_abs_atTop_atTop))
  have hbot : Tendsto (fun s : ℝ => max A 0 / (1 + |s|) ^ 2) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (Filter.tendsto_atTop_add_const_left atBot 1 tendsto_abs_atBot_atTop))
  exact ⟨squeeze_zero_norm (fun s => by
      rw [le_div_iff₀ (by positivity : 0 < (1 + |s|) ^ 2)]; linarith [hbd s, le_max_left A 0]) htop,
    squeeze_zero_norm (fun s => by
      rw [le_div_iff₀ (by positivity : 0 < (1 + |s|) ^ 2)]; linarith [hbd s, le_max_left A 0]) hbot⟩

private lemma latPhi_d1 (s t : ℝ) : HasDerivAt (fun u : ℝ => latPhi (u, t)) latE1 s :=
  (((hasDerivAt_id s).ofReal_comp.mul_const latE1).add_const ((t : ℂ) * latE2)).congr_deriv (by simp)

private lemma latPhi_d2 (s t : ℝ) : HasDerivAt (fun u : ℝ => latPhi (s, u)) latE2 t :=
  (((hasDerivAt_id t).ofReal_comp.mul_const latE2).const_add ((s : ℂ) * latE1)).congr_deriv (by simp)

private lemma lat_Hk_bound_gen {e1 e2 : ℂ} {φ : ℝ × ℝ → ℂ} {Hk : ℤ → ℝ → ℂ} {g : ℂ → ℝ}
    (hg : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) g)
    (hφ_d1 : ∀ s t : ℝ, HasDerivAt (fun u : ℝ => φ (u, t)) e1 s)
    (hφ_sc : ∀ t : ℝ, Continuous (fun s : ℝ => φ (s, t)))
    (hHk : ∀ k t, Hk k t = ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * (k : ℝ)) * Complex.I) * (g (φ (s, t)) : ℂ))
    {M : ℝ} (hM : 0 ≤ M)
    (hMbd : ∀ s t : ℝ,
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |g (φ (s, t))| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ g (φ (s, t)) e1| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ (fderiv ℝ g) (φ (s, t)) e1 e1| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ g (φ (s, t)) e2| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ (fderiv ℝ g) (φ (s, t)) e2 e2| ≤ M) :
    Summable (fun p : ℤ × ℤ => Hk p.1 (p.2 : ℝ)) := by
  have hfd_s : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fderiv ℝ g) := hg.fderiv_right cInf_add_one_le
  have hg_d1 : Differentiable ℝ g := hg.differentiable cInf_ne_zero
  have hg_d2 : Differentiable ℝ (fderiv ℝ g) := hfd_s.differentiable cInf_ne_zero
  have hI1 := integrable_inv_one_add_abs_sq_real
  let I1 : ℝ := ∫ s : ℝ, ((1 + |s|) ^ 2)⁻¹
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ => by positivity
  let Kh : ℝ := max (M * I1) (M * I1 / (4 * Real.pi ^ 2)) * 2
  let h : ℝ → ℝ → ℂ := fun s t => (g (φ (s, t)) : ℂ)
  let h_s : ℝ → ℝ → ℂ := fun s t => (fderiv ℝ g (φ (s, t)) e1 : ℂ)
  let h_ss : ℝ → ℝ → ℂ := fun s t => (fderiv ℝ (fderiv ℝ g) (φ (s, t)) e1 e1 : ℂ)
  have hhs_d : ∀ s t : ℝ, HasDerivAt (fun u => h u t) (h_s s t) s := fun s t =>
    ((hg_d1 (φ (s, t))).hasFDerivAt.comp_hasDerivAt s (hφ_d1 s t)).ofReal_comp
  have hhss_d : ∀ s t : ℝ, HasDerivAt (fun u => h_s u t) (h_ss s t) s := fun s t => by
    let ev : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e1
    exact (ev.hasFDerivAt.comp_hasDerivAt s
      ((hg_d2 (φ (s, t))).hasFDerivAt.comp_hasDerivAt s (hφ_d1 s t))).ofReal_comp
  refine ((summable_int_inv_one_add_sq.mul_of_nonneg summable_int_inv_one_add_sq
    (fun _ => by positivity) (fun _ => by positivity)).mul_left Kh).of_norm_bounded fun ⟨k, n⟩ => ?_
  set t : ℝ := (n : ℝ)
  have h0_bd : ∀ s, (1 + |s|) ^ 2 * ‖h s t‖ ≤ M * ((1 + |t|) ^ 2)⁻¹ := fun s => by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    dsimp only [h]; rw [Complex.norm_real, Real.norm_eq_abs]; linarith [(hMbd s t).1]
  have h1_bd : ∀ s, (1 + |s|) ^ 2 * ‖h_s s t‖ ≤ M * ((1 + |t|) ^ 2)⁻¹ := fun s => by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    dsimp only [h_s]; rw [Complex.norm_real, Real.norm_eq_abs]; linarith [(hMbd s t).2.1]
  have h2_bd : ∀ s, (1 + |s|) ^ 2 * ‖h_ss s t‖ ≤ M * ((1 + |t|) ^ 2)⁻¹ := fun s => by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    dsimp only [h_ss]; rw [Complex.norm_real, Real.norm_eq_abs]; linarith [(hMbd s t).2.2.1]
  have hc0 : Continuous (fun s => h s t) :=
    Complex.continuous_ofReal.comp (hg.continuous.comp (hφ_sc t))
  have hc1 : Continuous (fun s => h_s s t) :=
    Complex.continuous_ofReal.comp (((ContinuousLinearMap.apply ℝ ℝ e1).continuous).comp
      (hfd_s.continuous.comp (hφ_sc t)))
  have hc2 : Continuous (fun s => h_ss s t) :=
    Complex.continuous_ofReal.comp (((ContinuousLinearMap.apply ℝ ℝ e1).continuous).comp
      (((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) e1).continuous).comp
        ((hfd_s.fderiv_right (m := WithTop.some (⊤ : WithTop ℕ)) cInf_add_one_le).continuous.comp (hφ_sc t))))
  rw [hHk k t]
  have hbd0 : ‖∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * (k : ℝ)) * Complex.I) * h s t‖ ≤ M * I1 * ((1 + |t|) ^ 2)⁻¹ := by
    calc _ ≤ ∫ s : ℝ, ‖h s t‖ :=
          (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun s => by
            dsimp only; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]))
      _ ≤ ∫ s : ℝ, M * ((1 + |t|) ^ 2)⁻¹ * ((1 + |s|) ^ 2)⁻¹ :=
          integral_mono (lat_hint_s hc0 h0_bd).norm (hI1.const_mul _) fun s => by
            rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith [h0_bd s]
      _ = M * I1 * ((1 + |t|) ^ 2)⁻¹ := by rw [integral_const_mul]; dsimp only [I1]; ring
  by_cases hk0 : k = 0
  · subst hk0; simp only [Int.cast_zero, abs_zero, add_zero, one_pow, inv_one, one_mul]
    have : M * I1 ≤ Kh := by
      dsimp only [Kh]
      linarith [le_max_left (M * I1) (M * I1 / (4 * Real.pi ^ 2)), mul_nonneg hM hI1_nn]
    exact hbd0.trans (mul_le_mul_of_nonneg_right this (by positivity))
  · have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    have hbd2 := norm_fourier_1d_le_inv_sq hk_ne (fun s => hhs_d s t) (fun s => hhss_d s t)
      (lat_hint_s hc0 h0_bd) (lat_hint_s hc1 h1_bd) (lat_hint_s hc2 h2_bd)
      (lat_htend_s h0_bd).1 (lat_htend_s h0_bd).2 (lat_htend_s h1_bd).1 (lat_htend_s h1_bd).2
    have hi2_le : (∫ s : ℝ, ‖h_ss s t‖) ≤ M * I1 * ((1 + |t|) ^ 2)⁻¹ := by
      calc _ ≤ ∫ s : ℝ, M * ((1 + |t|) ^ 2)⁻¹ * ((1 + |s|) ^ 2)⁻¹ :=
            integral_mono (lat_hint_s hc2 h2_bd).norm (hI1.const_mul _) fun s => by
              rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith [h2_bd s]
        _ = M * I1 * ((1 + |t|) ^ 2)⁻¹ := by rw [integral_const_mul]; dsimp only [I1]; ring
    have hk1 : (1 + |(k : ℝ)|) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      nlinarith [sq_abs (k : ℝ)]
    have hk_bd : ‖∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * (k : ℝ)) * Complex.I) * h s t‖ ≤
        4 * (M * I1 / (4 * Real.pi ^ 2)) * (((1 + |(k : ℝ)|) ^ 2)⁻¹ * ((1 + |t|) ^ 2)⁻¹) := by
      calc _ ≤ (∫ s, ‖h_ss s t‖) / (4 * Real.pi ^ 2 * (k : ℝ) ^ 2) := hbd2
        _ ≤ (M * I1 * ((1 + |t|) ^ 2)⁻¹) / (4 * Real.pi ^ 2 * (k : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right hi2_le (by positivity)
        _ = (M * I1 / (4 * Real.pi ^ 2)) * ((k : ℝ) ^ 2)⁻¹ * ((1 + |t|) ^ 2)⁻¹ := by
            field_simp [Real.pi_ne_zero, hk_ne]
        _ ≤ (M * I1 / (4 * Real.pi ^ 2)) * (4 * ((1 + |(k : ℝ)|) ^ 2)⁻¹) * ((1 + |t|) ^ 2)⁻¹ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        _ = 4 * (M * I1 / (4 * Real.pi ^ 2)) * (((1 + |(k : ℝ)|) ^ 2)⁻¹ * ((1 + |t|) ^ 2)⁻¹) := by ring
    have hcoef : 4 * (M * I1 / (4 * Real.pi ^ 2)) ≤ Kh := by
      have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have h1 : 4 * (M * I1 / (4 * Real.pi ^ 2)) = M * I1 / Real.pi ^ 2 := by field_simp [Real.pi_ne_zero]
      rw [h1]
      have h2 : M * I1 / Real.pi ^ 2 ≤ M * I1 := div_le_self (mul_nonneg hM hI1_nn) hpi2
      dsimp only [Kh]; linarith [le_max_left (M * I1) (M * I1 / (4 * Real.pi ^ 2)), mul_nonneg hM hI1_nn]
    exact hk_bd.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))

private lemma fourier_real_eq_exp_mul (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) * f s := by
  rw [Real.fourier_real_eq]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 1; congr 1; push_cast; ring

private lemma lat_row_poisson_gen {e1 e2 : ℂ} {φ : ℝ × ℝ → ℂ} {Hk : ℤ → ℝ → ℂ} {g : ℂ → ℝ}
    (hg : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) g)
    (hφ_d1 : ∀ s t : ℝ, HasDerivAt (fun u : ℝ => φ (u, t)) e1 s)
    (hφ_sc : ∀ t : ℝ, Continuous (fun s : ℝ => φ (s, t)))
    (hHk : ∀ k t, Hk k t = ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * (k : ℝ)) * Complex.I) * (g (φ (s, t)) : ℂ))
    {M : ℝ} (hM : 0 ≤ M)
    (hMbd : ∀ s t : ℝ,
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |g (φ (s, t))| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ g (φ (s, t)) e1| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ (fderiv ℝ g) (φ (s, t)) e1 e1| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ g (φ (s, t)) e2| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ (fderiv ℝ g) (φ (s, t)) e2 e2| ≤ M) (n : ℤ) :
    (∑' m : ℤ, (g (φ ((m : ℝ), (n : ℝ))) : ℂ)) = ∑' k : ℤ, Hk k (n : ℝ) := by
  have hfd_s : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fderiv ℝ g) := hg.fderiv_right cInf_add_one_le
  have hg_d1 : Differentiable ℝ g := hg.differentiable cInf_ne_zero
  have hg_d2 : Differentiable ℝ (fderiv ℝ g) := hfd_s.differentiable cInf_ne_zero
  have hI1 := integrable_inv_one_add_abs_sq_real
  let I1 : ℝ := ∫ s : ℝ, ((1 + |s|) ^ 2)⁻¹
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ => by positivity
  let h : ℝ → ℝ → ℂ := fun s t => (g (φ (s, t)) : ℂ)
  let h_s : ℝ → ℝ → ℂ := fun s t => (fderiv ℝ g (φ (s, t)) e1 : ℂ)
  let h_ss : ℝ → ℝ → ℂ := fun s t => (fderiv ℝ (fderiv ℝ g) (φ (s, t)) e1 e1 : ℂ)
  have hhs_d : ∀ s t : ℝ, HasDerivAt (fun u => h u t) (h_s s t) s := fun s t =>
    ((hg_d1 (φ (s, t))).hasFDerivAt.comp_hasDerivAt s (hφ_d1 s t)).ofReal_comp
  have hhss_d : ∀ s t : ℝ, HasDerivAt (fun u => h_s u t) (h_ss s t) s := fun s t => by
    let ev : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e1
    exact (ev.hasFDerivAt.comp_hasDerivAt s
      ((hg_d2 (φ (s, t))).hasFDerivAt.comp_hasDerivAt s (hφ_d1 s t))).ofReal_comp
  have hc : Continuous (fun s : ℝ => h s (n : ℝ)) :=
    Complex.continuous_ofReal.comp (hg.continuous.comp (hφ_sc (n : ℝ)))
  have hfo : (fun s : ℝ => h s (n : ℝ)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound M ?_
    filter_upwards [Filter.mem_cocompact.mpr ⟨Icc (-1 : ℝ) 1, isCompact_Icc, subset_refl _⟩] with s hs
    have h1 : (1 : ℝ) < |s| := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hs
      rcases hs with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _),
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    dsimp only [h]; rw [Complex.norm_real, Real.norm_eq_abs]
    have h1s : |s| ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s]
    have h1t : (1 : ℝ) ≤ (1 + |(n : ℝ)|) ^ 2 := by nlinarith [abs_nonneg (n : ℝ)]
    calc |g (φ (s, (n : ℝ)))| * |s| ^ 2
        ≤ |g (φ (s, (n : ℝ)))| * ((1 + |s|) ^ 2 * (1 + |(n : ℝ)|) ^ 2) := by gcongr; nlinarith
      _ ≤ M := by linarith [(hMbd s (n : ℝ)).1]
  have hFfo : (𝓕 (fun s : ℝ => h s (n : ℝ))) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (M * I1 / (4 * Real.pi ^ 2)) ?_
    filter_upwards [Filter.mem_cocompact.mpr ⟨Icc (-1 : ℝ) 1, isCompact_Icc, subset_refl _⟩] with ξ hξ
    have h1 : (1 : ℝ) < |ξ| := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hξ
      rcases hξ with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hξ_ne : ξ ≠ 0 := fun h0 => by rw [h0, abs_zero] at h1; linarith
    have hfeq : 𝓕 (fun s : ℝ => h s (n : ℝ)) ξ =
        ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * ξ) * Complex.I) * h s (n : ℝ) :=
      fourier_real_eq_exp_mul _ _
    have h0_bd : ∀ s, (1 + |s|) ^ 2 * ‖h s (n : ℝ)‖ ≤ M := fun s => by
      dsimp only [h]; rw [Complex.norm_real, Real.norm_eq_abs]
      nlinarith [(hMbd s (n : ℝ)).1, show (1 : ℝ) ≤ (1 + |(n : ℝ)|) ^ 2 by nlinarith [abs_nonneg (n : ℝ)], abs_nonneg (g (φ (s, (n : ℝ))))]
    have h1_bd : ∀ s, (1 + |s|) ^ 2 * ‖h_s s (n : ℝ)‖ ≤ M := fun s => by
      dsimp only [h_s]; rw [Complex.norm_real, Real.norm_eq_abs]
      nlinarith [(hMbd s (n : ℝ)).2.1, show (1 : ℝ) ≤ (1 + |(n : ℝ)|) ^ 2 by nlinarith [abs_nonneg (n : ℝ)], abs_nonneg (fderiv ℝ g (φ (s, (n : ℝ))) e1)]
    have h2_bd : ∀ s, (1 + |s|) ^ 2 * ‖h_ss s (n : ℝ)‖ ≤ M := fun s => by
      dsimp only [h_ss]; rw [Complex.norm_real, Real.norm_eq_abs]
      nlinarith [(hMbd s (n : ℝ)).2.2.1, show (1 : ℝ) ≤ (1 + |(n : ℝ)|) ^ 2 by nlinarith [abs_nonneg (n : ℝ)], abs_nonneg (fderiv ℝ (fderiv ℝ g) (φ (s, (n : ℝ))) e1 e1)]
    have hc1 : Continuous (fun s => h_s s (n : ℝ)) :=
      Complex.continuous_ofReal.comp (((ContinuousLinearMap.apply ℝ ℝ e1).continuous).comp
        (hfd_s.continuous.comp (hφ_sc (n : ℝ))))
    have hc2 : Continuous (fun s => h_ss s (n : ℝ)) :=
      Complex.continuous_ofReal.comp (((ContinuousLinearMap.apply ℝ ℝ e1).continuous).comp
        (((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) e1).continuous).comp
          ((hfd_s.fderiv_right (m := WithTop.some (⊤ : WithTop ℕ)) cInf_add_one_le).continuous.comp (hφ_sc (n : ℝ)))))
    rw [hfeq]
    have hbd := norm_fourier_1d_le_inv_sq hξ_ne (fun s => hhs_d s (n : ℝ)) (fun s => hhss_d s (n : ℝ))
      (lat_hint_s hc h0_bd) (lat_hint_s hc1 h1_bd) (lat_hint_s hc2 h2_bd)
      (lat_htend_s h0_bd).1 (lat_htend_s h0_bd).2 (lat_htend_s h1_bd).1 (lat_htend_s h1_bd).2
    have hi2_le : (∫ s : ℝ, ‖h_ss s (n : ℝ)‖) ≤ M * I1 := by
      calc _ ≤ ∫ s : ℝ, M * ((1 + |s|) ^ 2)⁻¹ :=
            integral_mono (lat_hint_s hc2 h2_bd).norm (hI1.const_mul M) fun s => by
              rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (1 + |s|) ^ 2)]; linarith [h2_bd s]
        _ = M * I1 := integral_const_mul _ _
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _),
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast]
    calc _ ≤ (∫ s : ℝ, ‖h_ss s (n : ℝ)‖) / (4 * Real.pi ^ 2 * ξ ^ 2) := hbd
      _ ≤ (M * I1) / (4 * Real.pi ^ 2 * ξ ^ 2) := div_le_div_of_nonneg_right hi2_le (by positivity)
      _ = (M * I1 / (4 * Real.pi ^ 2)) * (|ξ| ^ 2)⁻¹ := by rw [sq_abs]; field_simp [Real.pi_ne_zero, hξ_ne]
  have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay hc one_lt_two hfo hFfo 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one] at hp
  refine hp.trans (tsum_congr fun k => ?_)
  rw [hHk k (n : ℝ), fourier_real_eq_exp_mul]

private lemma lat_col_poisson_gen {e1 e2 : ℂ} {φ : ℝ × ℝ → ℂ} {Hk : ℤ → ℝ → ℂ} {g : ℂ → ℝ}
    {F : ℤ → ℂ}
    (hg : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) g)
    (hφ_d2 : ∀ s t : ℝ, HasDerivAt (fun u : ℝ => φ (s, u)) e2 t)
    (hφ_sc : ∀ t : ℝ, Continuous (fun s : ℝ => φ (s, t)))
    (hφ_tc : ∀ s : ℝ, Continuous (fun t : ℝ => φ (s, t)))
    (hHk : ∀ k t, Hk k t = ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * (k : ℝ)) * Complex.I) * (g (φ (s, t)) : ℂ))
    (k : ℤ)
    (hcov : ∀ l : ℤ, (∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * (l : ℝ)) * Complex.I) * Hk k t) = F l)
    {M : ℝ} (hM : 0 ≤ M)
    (hMbd : ∀ s t : ℝ,
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |g (φ (s, t))| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ g (φ (s, t)) e1| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ (fderiv ℝ g) (φ (s, t)) e1 e1| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ g (φ (s, t)) e2| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ (fderiv ℝ g) (φ (s, t)) e2 e2| ≤ M) :
    (∑' n : ℤ, Hk k (n : ℝ)) = ∑' l : ℤ, F l := by
  have hfd_s : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fderiv ℝ g) := hg.fderiv_right cInf_add_one_le
  have hg_d1 : Differentiable ℝ g := hg.differentiable cInf_ne_zero
  have hg_d2 : Differentiable ℝ (fderiv ℝ g) := hfd_s.differentiable cInf_ne_zero
  have hI1 := integrable_inv_one_add_abs_sq_real
  let I1 : ℝ := ∫ s : ℝ, ((1 + |s|) ^ 2)⁻¹
  let h : ℝ → ℝ → ℂ := fun s t => (g (φ (s, t)) : ℂ)
  let h_t : ℝ → ℝ → ℂ := fun s t => (fderiv ℝ g (φ (s, t)) e2 : ℂ)
  let h_tt : ℝ → ℝ → ℂ := fun s t => (fderiv ℝ (fderiv ℝ g) (φ (s, t)) e2 e2 : ℂ)
  have hht_d : ∀ s t : ℝ, HasDerivAt (fun u => h s u) (h_t s t) t := fun s t =>
    ((hg_d1 (φ (s, t))).hasFDerivAt.comp_hasDerivAt t (hφ_d2 s t)).ofReal_comp
  have hhtt_d : ∀ s t : ℝ, HasDerivAt (fun u => h_t s u) (h_tt s t) t := fun s t => by
    let ev : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e2
    exact (ev.hasFDerivAt.comp_hasDerivAt t
      ((hg_d2 (φ (s, t))).hasFDerivAt.comp_hasDerivAt t (hφ_d2 s t))).ofReal_comp
  let Hk' : ℝ → ℂ := fun t => ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * (k : ℝ)) * Complex.I) * h_t s t
  let Hk'' : ℝ → ℂ := fun t => ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * (k : ℝ)) * Complex.I) * h_tt s t
  have hHk_eq : Hk k = fun t => ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * (k : ℝ)) * Complex.I) * h s t :=
    funext fun t => hHk k t
  have hHk_d1 : ∀ t : ℝ, HasDerivAt (Hk k) (Hk' t) t := fun t => by
    rw [hHk_eq]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u s => Complex.exp (↑(-2 * Real.pi * s * (k : ℝ)) * Complex.I) * h s u)
      (F' := fun u s => Complex.exp (↑(-2 * Real.pi * s * (k : ℝ)) * Complex.I) * h_t s u)
      (bound := fun s => M * ((1 + |s|) ^ 2)⁻¹) (x₀ := t) (s := univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun u =>
        ((cexp_s_cont (k : ℝ)).mul (Complex.continuous_ofReal.comp (hg.continuous.comp (hφ_sc u)))).aestronglyMeasurable)
      (lat_hint_s ((cexp_s_cont (k : ℝ)).mul (Complex.continuous_ofReal.comp (hg.continuous.comp (hφ_sc t))))
        fun s => by
          dsimp only [h]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          nlinarith [(hMbd s t).1, show (1 : ℝ) ≤ (1 + |t|) ^ 2 by nlinarith [abs_nonneg t], abs_nonneg (g (φ (s, t)))])
      (((cexp_s_cont (k : ℝ)).mul (Complex.continuous_ofReal.comp
        (((ContinuousLinearMap.apply ℝ ℝ e2).continuous).comp (hfd_s.continuous.comp (hφ_sc t))))).aestronglyMeasurable)
      (ae_of_all _ fun s u _ => by
        dsimp only [h_t]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith [(hMbd s u).2.2.2.1, show (1 : ℝ) ≤ (1 + |u|) ^ 2 by nlinarith [abs_nonneg u], abs_nonneg (fderiv ℝ g (φ (s, u)) e2)])
      (hI1.const_mul M)
      (ae_of_all _ fun s u _ => (hht_d s u).const_mul _)).2
  have hHk_d2 : ∀ t : ℝ, HasDerivAt Hk' (Hk'' t) t := fun t =>
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u s => Complex.exp (↑(-2 * Real.pi * s * (k : ℝ)) * Complex.I) * h_t s u)
      (F' := fun u s => Complex.exp (↑(-2 * Real.pi * s * (k : ℝ)) * Complex.I) * h_tt s u)
      (bound := fun s => M * ((1 + |s|) ^ 2)⁻¹) (x₀ := t) (s := univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun u =>
        ((cexp_s_cont (k : ℝ)).mul (Complex.continuous_ofReal.comp
          (((ContinuousLinearMap.apply ℝ ℝ e2).continuous).comp (hfd_s.continuous.comp (hφ_sc u))))).aestronglyMeasurable)
      (lat_hint_s ((cexp_s_cont (k : ℝ)).mul (Complex.continuous_ofReal.comp
          (((ContinuousLinearMap.apply ℝ ℝ e2).continuous).comp (hfd_s.continuous.comp (hφ_sc t)))))
        fun s => by
          dsimp only [h_t]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          nlinarith [(hMbd s t).2.2.2.1, show (1 : ℝ) ≤ (1 + |t|) ^ 2 by nlinarith [abs_nonneg t], abs_nonneg (fderiv ℝ g (φ (s, t)) e2)])
      (((cexp_s_cont (k : ℝ)).mul (Complex.continuous_ofReal.comp
        (((ContinuousLinearMap.apply ℝ ℝ e2).continuous).comp
          (((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) e2).continuous).comp
            ((hfd_s.fderiv_right (m := WithTop.some (⊤ : WithTop ℕ)) cInf_add_one_le).continuous.comp (hφ_sc t)))))).aestronglyMeasurable)
      (ae_of_all _ fun s u _ => by
        dsimp only [h_tt]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith [(hMbd s u).2.2.2.2, show (1 : ℝ) ≤ (1 + |u|) ^ 2 by nlinarith [abs_nonneg u],
          abs_nonneg (fderiv ℝ (fderiv ℝ g) (φ (s, u)) e2 e2)])
      (hI1.const_mul M)
      (ae_of_all _ fun s u _ => (hhtt_d s u).const_mul _)).2
  have haux : ∀ (u : ℝ → ℝ → ℂ) (t : ℝ)
      (hu : ∀ s, (1 + |s|) ^ 2 * ((1 + |t|) ^ 2 * ‖u s t‖) ≤ M)
      (huc : Continuous (fun s => u s t)),
      (1 + |t|) ^ 2 * ‖∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * (k : ℝ)) * Complex.I) * u s t‖ ≤ M * I1 := by
    intro u t hu huc
    have hint_u : Integrable (fun s : ℝ => Complex.exp (↑(-2 * Real.pi * s * (k : ℝ)) * Complex.I) * u s t) :=
      lat_hint_s ((cexp_s_cont (k : ℝ)).mul huc) fun s => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        nlinarith [hu s, show (1 : ℝ) ≤ (1 + |t|) ^ 2 by nlinarith [abs_nonneg t], norm_nonneg (u s t)]
    calc (1 + |t|) ^ 2 * ‖∫ s, _‖
        ≤ (1 + |t|) ^ 2 * ∫ s, ‖u s t‖ := by
          gcongr; exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun s => by
            dsimp only; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]))
      _ = ∫ s, (1 + |t|) ^ 2 * ‖u s t‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ s, M * ((1 + |s|) ^ 2)⁻¹ :=
          integral_mono (hint_u.norm.congr (ae_of_all _ fun s => by
              dsimp only; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]) |>.const_mul _)
            (hI1.const_mul M) fun s => by
              rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (1 + |s|) ^ 2)]; linarith [hu s]
      _ = M * I1 := integral_const_mul _ _
  have h0b : ∀ t, (1 + |t|) ^ 2 * ‖Hk k t‖ ≤ M * I1 := fun t => by
    rw [hHk k t]
    exact haux h t (fun s => by dsimp only [h]; rw [Complex.norm_real, Real.norm_eq_abs]; linarith [(hMbd s t).1])
      (Complex.continuous_ofReal.comp (hg.continuous.comp (hφ_sc t)))
  have h1b : ∀ t, (1 + |t|) ^ 2 * ‖Hk' t‖ ≤ M * I1 := fun t =>
    haux h_t t (fun s => by dsimp only [h_t]; rw [Complex.norm_real, Real.norm_eq_abs]; linarith [(hMbd s t).2.2.2.1])
      (Complex.continuous_ofReal.comp (((ContinuousLinearMap.apply ℝ ℝ e2).continuous).comp (hfd_s.continuous.comp (hφ_sc t))))
  have h2b : ∀ t, (1 + |t|) ^ 2 * ‖Hk'' t‖ ≤ M * I1 := fun t =>
    haux h_tt t (fun s => by dsimp only [h_tt]; rw [Complex.norm_real, Real.norm_eq_abs]; linarith [(hMbd s t).2.2.2.2])
      (Complex.continuous_ofReal.comp (((ContinuousLinearMap.apply ℝ ℝ e2).continuous).comp
        (((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) e2).continuous).comp ((hfd_s.fderiv_right (m := WithTop.some (⊤ : WithTop ℕ)) cInf_add_one_le).continuous.comp (hφ_sc t)))))
  have hc : Continuous (Hk k) := continuous_iff_continuousAt.mpr fun t => (hHk_d1 t).continuousAt
  have hfo : Hk k =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (M * I1) ?_
    filter_upwards [Filter.mem_cocompact.mpr ⟨Icc (-1 : ℝ) 1, isCompact_Icc, subset_refl _⟩] with t ht
    have h1 : (1 : ℝ) < |t| := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _),
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith [h0b t, norm_nonneg (Hk k t), show |t| ^ 2 ≤ (1 + |t|) ^ 2 by nlinarith [abs_nonneg t]]
  have hFfo : (𝓕 (Hk k)) =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (M * I1 * I1 / (4 * Real.pi ^ 2)) ?_
    filter_upwards [Filter.mem_cocompact.mpr ⟨Icc (-1 : ℝ) 1, isCompact_Icc, subset_refl _⟩] with ξ hξ
    have h1 : (1 : ℝ) < |ξ| := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hξ
      rcases hξ with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hξ_ne : ξ ≠ 0 := fun h0 => by rw [h0, abs_zero] at h1; linarith
    have hfeq : 𝓕 (Hk k) ξ = ∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) * Hk k t :=
      fourier_real_eq_exp_mul _ _
    rw [hfeq]
    have hcont_Hk'' : Continuous Hk'' :=
      continuous_of_dominated (bound := fun s => M * ((1 + |s|) ^ 2)⁻¹)
        (fun t => ((cexp_s_cont (k : ℝ)).mul
          (Complex.continuous_ofReal.comp (((ContinuousLinearMap.apply ℝ ℝ e2).continuous).comp
            (((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) e2).continuous).comp
              ((hfd_s.fderiv_right (m := WithTop.some (⊤ : WithTop ℕ)) cInf_add_one_le).continuous.comp (hφ_sc t)))))).aestronglyMeasurable)
        (fun t => ae_of_all _ fun s => by
          dsimp only [h_tt]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          nlinarith [(hMbd s t).2.2.2.2, show (1 : ℝ) ≤ (1 + |t|) ^ 2 by nlinarith [abs_nonneg t],
            abs_nonneg (fderiv ℝ (fderiv ℝ g) (φ (s, t)) e2 e2)])
        (hI1.const_mul M)
        (ae_of_all _ fun s => continuous_const.mul (Complex.continuous_ofReal.comp
          (((ContinuousLinearMap.apply ℝ ℝ e2).continuous).comp
            (((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) e2).continuous).comp
              ((hfd_s.fderiv_right (m := WithTop.some (⊤ : WithTop ℕ)) cInf_add_one_le).continuous.comp (hφ_tc s))))))
    have hbd := norm_fourier_1d_le_inv_sq hξ_ne hHk_d1 hHk_d2
      (lat_hint_s hc h0b)
      (lat_hint_s (continuous_iff_continuousAt.mpr fun t => (hHk_d2 t).continuousAt) h1b)
      (lat_hint_s hcont_Hk'' h2b)
      (lat_htend_s h0b).1 (lat_htend_s h0b).2 (lat_htend_s h1b).1 (lat_htend_s h1b).2
    have hi2_le : (∫ t : ℝ, ‖Hk'' t‖) ≤ M * I1 * I1 := by
      calc _ ≤ ∫ t : ℝ, M * I1 * ((1 + |t|) ^ 2)⁻¹ :=
            integral_mono (lat_hint_s hcont_Hk'' h2b).norm (hI1.const_mul _) fun t => by
              rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ 2)]; linarith [h2b t]
        _ = M * I1 * I1 := integral_const_mul _ _
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _),
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast]
    calc _ ≤ (∫ t : ℝ, ‖Hk'' t‖) / (4 * Real.pi ^ 2 * ξ ^ 2) := hbd
      _ ≤ (M * I1 * I1) / (4 * Real.pi ^ 2 * ξ ^ 2) := div_le_div_of_nonneg_right hi2_le (by positivity)
      _ = (M * I1 * I1 / (4 * Real.pi ^ 2)) * (|ξ| ^ 2)⁻¹ := by rw [sq_abs]; field_simp [Real.pi_ne_zero, hξ_ne]
  have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay hc one_lt_two hfo hFfo 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one] at hp
  refine hp.trans (tsum_congr fun l => ?_)
  have hfeq : 𝓕 (Hk k) (l : ℝ) = ∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * (l : ℝ)) * Complex.I) * Hk k t :=
    fourier_real_eq_exp_mul _ _
  rw [hfeq, hcov l]

private lemma lat_row_data {g : ℂ → ℝ} (hg : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) g) {M : ℝ} (hM : 0 ≤ M)
    (hMbd : ∀ s t : ℝ,
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |g (latPhi (s, t))| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ g (latPhi (s, t)) latE1| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ (fderiv ℝ g) (latPhi (s, t)) latE1 latE1| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ g (latPhi (s, t)) latE2| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ (fderiv ℝ g) (latPhi (s, t)) latE2 latE2| ≤ M) :
    Summable (fun p : ℤ × ℤ => g (latL p)) ∧
    Summable (fun p : ℤ × ℤ => latHk g p.1 (p.2 : ℝ)) ∧
    ∀ n : ℤ, (∑' m : ℤ, (g (latPhi ((m : ℝ), (n : ℝ))) : ℂ)) = ∑' k : ℤ, latHk g k (n : ℝ) := by
  have hsum_L : Summable (fun p : ℤ × ℤ => g (latL p)) := by
    have hmaj := (summable_int_inv_one_add_sq.mul_of_nonneg summable_int_inv_one_add_sq
      (fun _ => by positivity) (fun _ => by positivity)).mul_left M
    refine hmaj.of_norm_bounded fun p => ?_
    rw [Real.norm_eq_abs, latL_eq_re_im, ← latPhi_eq]
    have hp : 0 < (1 + |(p.1 : ℝ)|) ^ 2 * (1 + |(p.2 : ℝ)|) ^ 2 := by positivity
    rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hp]
    linarith [(hMbd (p.1 : ℝ) (p.2 : ℝ)).1]
  exact ⟨hsum_L,
    lat_Hk_bound_gen hg latPhi_d1 latPhi_s_cont (fun _ _ => rfl) hM hMbd,
    fun n => lat_row_poisson_gen hg latPhi_d1 latPhi_s_cont (fun _ _ => rfl) hM hMbd n⟩

private lemma lat_cov_eq {g : ℂ → ℝ} (hg : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) g)
    (heven : ∀ z, g (-z) = g z) (hg_int : Integrable g) {M : ℝ} (_hM : 0 ≤ M)
    (h0bd : ∀ s t : ℝ, (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |g (latPhi (s, t))| ≤ M) (k l : ℤ) :
    (∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * (l : ℝ)) * Complex.I) * latHk g k t) =
      ((b⁻¹ * ∫ z : ℂ, g z * Real.cos (2 * Real.pi * (z.re * (dualL (k, l)).re + z.im * (dualL (k, l)).im)) : ℝ) : ℂ) := by
  have hI1 := integrable_inv_one_add_abs_sq_real
  have hcexp_p : Continuous (fun p : ℝ × ℝ => Complex.exp (↑(-2 * Real.pi * ((k : ℝ) * p.1 + (l : ℝ) * p.2)) * Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))).mul continuous_const)
  have hi_p : Integrable (fun p : ℝ × ℝ =>
      Complex.exp (↑(-2 * Real.pi * ((k : ℝ) * p.1 + (l : ℝ) * p.2)) * Complex.I) * (g (latPhi (p.1, p.2)) : ℂ)) volume := by
    have hmaj : Integrable (fun p : ℝ × ℝ => M * (((1 + |p.1|) ^ 2)⁻¹ * ((1 + |p.2|) ^ 2)⁻¹)) volume := by
      have := (hI1.mul_prod hI1).const_mul M; rwa [Measure.volume_eq_prod]
    refine hmaj.mono' (hcexp_p.mul (Complex.continuous_ofReal.comp (hg.continuous.comp latPhi_cont))).aestronglyMeasurable
      (ae_of_all _ fun ⟨s, t⟩ => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        linarith [h0bd s t])
  have hFub : (∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * (l : ℝ)) * Complex.I) * latHk g k t) =
      ∫ p : ℝ × ℝ, Complex.exp (↑(-2 * Real.pi * ((k : ℝ) * p.1 + (l : ℝ) * p.2)) * Complex.I) * (g (latPhi (p.1, p.2)) : ℂ) := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hi_p]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [latHk]; rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add]; congr 1; congr 1; push_cast; ring
  rw [hFub, Complex.ofReal_mul, ← fourier_C_real_even heven hg_int (dualL (k, l)), Real.fourier_eq']
  have hcont_lin : Continuous (fun p : ℝ × ℝ => (p.1 + p.2 / 2, b * p.2)) :=
    (continuous_fst.add (continuous_snd.div_const 2)).prodMk (continuous_const.mul continuous_snd)
  have hcont_rhs : Continuous (fun q : ℝ × ℝ =>
      Complex.exp (↑(-2 * Real.pi * (inner ℝ (Complex.measurableEquivRealProd.symm q) (dualL (k, l)))) * Complex.I) •
        (g (Complex.measurableEquivRealProd.symm q) : ℂ)) :=
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).comp
      Complex.equivRealProdCLM.symm.continuous).smul
      (Complex.continuous_ofReal.comp (hg.continuous.comp Complex.equivRealProdCLM.symm.continuous))
  have heq_f : ∀ p : ℝ × ℝ,
      Complex.exp (↑(-2 * Real.pi * ((k : ℝ) * p.1 + (l : ℝ) * p.2)) * Complex.I) * (g (latPhi (p.1, p.2)) : ℂ) =
      Complex.exp (↑(-2 * Real.pi * (inner ℝ (Complex.measurableEquivRealProd.symm (p.1 + p.2 / 2, b * p.2)) (dualL (k, l)))) * Complex.I) •
        (g (Complex.measurableEquivRealProd.symm (p.1 + p.2 / 2, b * p.2)) : ℂ) := fun ⟨s, t⟩ => by
    rw [smul_eq_mul, inner_C_eq]
    have hcz : Complex.measurableEquivRealProd.symm (s + t / 2, b * t) = latPhi (s, t) := by
      rw [latPhi_eq]; apply Complex.ext <;> simp
    rw [hcz, latPhi_eq, lattice_pairing s t k l]
  simp_rw [heq_f]
  have hmap := integral_map (μ := volume) (φ := fun p : ℝ × ℝ => (p.1 + p.2 / 2, b * p.2))
    (f := fun q : ℝ × ℝ =>
      Complex.exp (↑(-2 * Real.pi * (inner ℝ (Complex.measurableEquivRealProd.symm q) (dualL (k, l)))) * Complex.I) •
        (g (Complex.measurableEquivRealProd.symm q) : ℂ))
    hcont_lin.aemeasurable hcont_rhs.aestronglyMeasurable
  rw [← hmap, map_lat_lin_volume, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr b_pos.le),
    Complex.real_smul]
  congr 1
  exact Complex.volume_preserving_equiv_real_prod.symm.integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding
    (fun v : ℂ => Complex.exp (↑(-2 * Real.pi * (inner ℝ v (dualL (k, l)))) * Complex.I) • (g v : ℂ))

private lemma lat_col_poisson {g : ℂ → ℝ} (hg : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) g)
    (heven : ∀ z, g (-z) = g z) (hg_int : Integrable g) {M : ℝ} (hM : 0 ≤ M)
    (hMbd : ∀ s t : ℝ,
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |g (latPhi (s, t))| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ g (latPhi (s, t)) latE1| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ (fderiv ℝ g) (latPhi (s, t)) latE1 latE1| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ g (latPhi (s, t)) latE2| ≤ M ∧
      (1 + |s|) ^ 2 * (1 + |t|) ^ 2 * |fderiv ℝ (fderiv ℝ g) (latPhi (s, t)) latE2 latE2| ≤ M) (k : ℤ) :
    (∑' n : ℤ, latHk g k (n : ℝ)) =
      ∑' l : ℤ, ((b⁻¹ * ∫ z : ℂ, g z * Real.cos (2 * Real.pi * (z.re * (dualL (k, l)).re + z.im * (dualL (k, l)).im)) : ℝ) : ℂ) :=
  lat_col_poisson_gen hg latPhi_d2 latPhi_s_cont latPhi_t_cont (fun _ _ => rfl) k
    (fun l => lat_cov_eq hg heven hg_int hM (fun s t => (hMbd s t).1) k l) hM hMbd

private lemma tsum_swap_gen {A B : ℤ × ℤ → ℂ} {F : ℤ × ℤ → ℝ} {c : ℝ}
    (hA : Summable A)
    (hB : Summable B) (hF : Summable F)
    (hrow : ∀ n : ℤ, (∑' m : ℤ, A (m, n)) = ∑' k : ℤ, B (k, n))
    (hcol : ∀ k : ℤ, (∑' n : ℤ, B (k, n)) = ∑' l : ℤ, ((c * F (k, l) : ℝ) : ℂ)) :
    (∑' p : ℤ × ℤ, A p) = (c : ℂ) * ∑' q : ℤ × ℤ, (F q : ℂ) := by
  have hAc : Summable (fun p : ℤ × ℤ => A (p.2, p.1)) :=
    hA.comp_injective (Equiv.prodComm ℤ ℤ).injective
  have hFc : Summable (fun q : ℤ × ℤ => ((c * F q : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (hF.mul_left c)
  calc ∑' p : ℤ × ℤ, A p
      = ∑' p : ℤ × ℤ, A (p.2, p.1) := ((Equiv.prodComm ℤ ℤ).tsum_eq _).symm
    _ = ∑' n : ℤ, ∑' m : ℤ, A (m, n) := hAc.tsum_prod
    _ = ∑' n : ℤ, ∑' k : ℤ, B (k, n) := tsum_congr hrow
    _ = ∑' k : ℤ, ∑' n : ℤ, B (k, n) := (Summable.tsum_comm (f := fun k n => B (k, n)) hB)
    _ = ∑' k : ℤ, ∑' l : ℤ, ((c * F (k, l) : ℝ) : ℂ) := tsum_congr hcol
    _ = ∑' q : ℤ × ℤ, ((c * F q : ℝ) : ℂ) := hFc.tsum_prod.symm
    _ = (c : ℂ) * ∑' q : ℤ × ℤ, (F q : ℂ) := by
        simp_rw [Complex.ofReal_mul]; exact tsum_mul_left

/-- 2D Poisson summation formula on `latL` for an even real rapidly decaying `C^∞` function `g`. -/
lemma poisson_latL_even {g : ℂ → ℝ} (hg : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) g)
    (heven : ∀ z, g (-z) = g z)
    (hdec : ∀ j k : ℕ, ∃ C : ℝ, ∀ z : ℂ, (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ j g z‖ ≤ C) :
    let FTg := fun w : ℂ => ∫ z : ℂ, g z * Real.cos (2 * Real.pi * (z.re * w.re + z.im * w.im))
    Summable (fun p : ℤ × ℤ => g (latL p)) ∧
    Summable (fun q : ℤ × ℤ => FTg (dualL q)) ∧
    (∑' p : ℤ × ℤ, g (latL p)) = b⁻¹ * ∑' q : ℤ × ℤ, FTg (dualL q) := by
  intro FTg
  obtain ⟨M, hM, hMbd⟩ := lat_exists_M hdec
  obtain ⟨hsum_L, hsum_Hk, hrow⟩ := lat_row_data hg hM hMbd
  have hg_int : Integrable g :=
    (rapid_decay_integrable hg.continuous (fun k => let ⟨C, hC⟩ := hdec 0 k;
      ⟨C, fun z => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC z⟩) 0).mono'
      hg.continuous.aestronglyMeasurable (ae_of_all _ fun z => by simp)
  have hcol := lat_col_poisson hg heven hg_int hM hMbd
  have hFT_sum : Summable (fun q : ℤ × ℤ => FTg (dualL q)) := by
    obtain ⟨K, _, hKbd⟩ := ft_decay_pow_four hg heven hdec
    have hmaj := (summable_int_inv_one_add_sq.mul_of_nonneg summable_int_inv_one_add_sq
      (fun _ => by positivity) (fun _ => by positivity)).mul_left (256 * K)
    refine hmaj.of_norm_bounded fun q => ?_
    rw [Real.norm_eq_abs]
    have hl := pow_le_pow_left₀ (by positivity) (dualL_norm_lower q) 2
    have hpos : 0 < (1 + |(q.1 : ℝ)|) ^ 2 * (1 + |(q.2 : ℝ)|) ^ 2 := by positivity
    rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hpos]
    calc |FTg (dualL q)| * ((1 + |(q.1 : ℝ)|) ^ 2 * (1 + |(q.2 : ℝ)|) ^ 2)
        = |FTg (dualL q)| * ((1 + |(q.1 : ℝ)|) * (1 + |(q.2 : ℝ)|)) ^ 2 := by ring
      _ ≤ |FTg (dualL q)| * (16 * (1 + ‖dualL q‖) ^ 2) ^ 2 := by gcongr
      _ = 256 * ((1 + ‖dualL q‖) ^ 4 * |FTg (dualL q)|) := by ring
      _ ≤ 256 * K := by gcongr; exact hKbd (dualL q)
  refine ⟨hsum_L, hFT_sum, ?_⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_tsum]
  have hrow' : ∀ n : ℤ, (∑' m : ℤ, (g (latL (m, n)) : ℂ)) = ∑' k : ℤ, latHk g k (n : ℝ) := fun n =>
    (tsum_congr fun m => by rw [latL_eq_re_im, ← latPhi_eq]).trans (hrow n)
  exact tsum_swap_gen (Complex.ofRealCLM.summable hsum_L) hsum_Hk hFT_sum hrow' hcol

end GeoSmoothMellin
