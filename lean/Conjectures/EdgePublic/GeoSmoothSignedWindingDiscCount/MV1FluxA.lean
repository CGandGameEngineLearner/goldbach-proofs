import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1Phase

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators

namespace GeoMV1

open GeoFreeBdy

private lemma mv1_hasDerivAt_xc {g : ℂ → ℂ} (hg : ContDiff ℝ sm g) (z : ℂ) :
    HasDerivAt (fun t : ℝ => g (z + (t : ℂ))) (dxc g z) 0 :=
  ((hg.comp (contDiff_const.add Complex.ofRealCLM.contDiff)).differentiable smTop_ne_zero 0).hasDerivAt

private lemma mv1_hasDerivAt_yc {g : ℂ → ℂ} (hg : ContDiff ℝ sm g) (z : ℂ) :
    HasDerivAt (fun t : ℝ => g (z + Complex.I * (t : ℂ))) (dyc g z) 0 :=
  ((hg.comp (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff))).differentiable smTop_ne_zero 0).hasDerivAt

private lemma mv1_contDiffAt_div_c {f g : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ sm f z) (hg : ContDiffAt ℝ sm g z) (hnz : g z ≠ 0) :
    ContDiffAt ℝ sm (fun w => f w / g w) z := by
  have hns_pos : 0 < (g z).re ^ 2 + (g z).im ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply]
    exact Complex.normSq_pos.mpr hnz
  have hf1 : ContDiffAt ℝ sm (fun w => (f w).re) z := Complex.reCLM.contDiff.contDiffAt.comp z hf
  have hf2 : ContDiffAt ℝ sm (fun w => (f w).im) z := Complex.imCLM.contDiff.contDiffAt.comp z hf
  have hg1 : ContDiffAt ℝ sm (fun w => (g w).re) z := Complex.reCLM.contDiff.contDiffAt.comp z hg
  have hg2 : ContDiffAt ℝ sm (fun w => (g w).im) z := Complex.imCLM.contDiff.contDiffAt.comp z hg
  have hden : ContDiffAt ℝ sm (fun w => (g w).re ^ 2 + (g w).im ^ 2) z := (hg1.pow 2).add (hg2.pow 2)
  have hre : ContDiffAt ℝ sm (fun w => ((f w).re * (g w).re + (f w).im * (g w).im) / ((g w).re ^ 2 + (g w).im ^ 2)) z :=
    ((hf1.mul hg1).add (hf2.mul hg2)).div hden hns_pos.ne'
  have him : ContDiffAt ℝ sm (fun w => ((f w).im * (g w).re - (f w).re * (g w).im) / ((g w).re ^ 2 + (g w).im ^ 2)) z :=
    ((hf2.mul hg1).sub (hf1.mul hg2)).div hden hns_pos.ne'
  have heq : (fun w => f w / g w) = fun w =>
      (((f w).re * (g w).re + (f w).im * (g w).im) / ((g w).re ^ 2 + (g w).im ^ 2) : ℝ) • (1 : ℂ) +
      (((f w).im * (g w).re - (f w).re * (g w).im) / ((g w).re ^ 2 + (g w).im ^ 2) : ℝ) • Complex.I :=
    funext fun w => by
      by_cases h0 : (g w).re * (g w).re + (g w).im * (g w).im = 0
      · apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply, sq, h0]
      · apply Complex.ext <;>
          simp only [Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.add_re,
            Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
            mul_one, mul_zero, add_zero, zero_add, sub_zero, sq] <;>
          field_simp [h0]
  rw [heq]; exact (hre.smul contDiffAt_const).add (him.smul contDiffAt_const)

/-! ### `MV4` Part A: Gauge-invariant 1-form, Green's theorem on rectangles and polar squares -/

/-- Directional phase derivative `Im(d/dt f(z₀ + t v) / f(z₀ + t v))`. -/
noncomputable def dargLine (f : ℂ → ℂ) (z₀ v : ℂ) (t : ℝ) : ℝ :=
  (deriv (fun s : ℝ => f (z₀ + (s : ℂ) * v)) t / f (z₀ + (t : ℂ) * v)).im

/-- Gauge-invariant 1-form `darg ψ - A` evaluated along the line `t ↦ z₀ + t v`. -/
noncomputable def segForm (W : Field) (z₀ v : ℂ) (t : ℝ) : ℝ :=
  dargLine W.1 z₀ v t - (v.re * W.2.1 (z₀ + (t : ℂ) * v) + v.im * W.2.2 (z₀ + (t : ℂ) * v))

/-- Cartesian `x`-component of `darg ψ - A`. -/
noncomputable def formX (W : Field) (z : ℂ) : ℝ :=
  (dxc W.1 z / W.1 z).im - W.2.1 z

/-- Cartesian `y`-component of `darg ψ - A`. -/
noncomputable def formY (W : Field) (z : ℂ) : ℝ :=
  (dyc W.1 z / W.1 z).im - W.2.2 z

/-- Counterclockwise boundary integral of `formX dx + formY dy` around `[x₀, x₁] × [y₀, y₁]`. -/
noncomputable def sqBd (W : Field) (x₀ y₀ x₁ y₁ : ℝ) : ℝ :=
  (∫ x in x₀..x₁, formX W ((x : ℂ) + (y₀ : ℂ) * Complex.I)) +
  (∫ y in y₀..y₁, formY W ((x₁ : ℂ) + (y : ℂ) * Complex.I)) -
  (∫ x in x₀..x₁, formX W ((x : ℂ) + (y₁ : ℂ) * Complex.I)) -
  (∫ y in y₀..y₁, formY W ((x₀ : ℂ) + (y : ℂ) * Complex.I))

/-- Double integral of `B W` over the rectangle `[x₀, x₁] × [y₀, y₁]`. -/
noncomputable def rectB (W : Field) (x₀ y₀ x₁ y₁ : ℝ) : ℝ :=
  ∫ x in x₀..x₁, ∫ y in y₀..y₁, B W ((x : ℂ) + (y : ℂ) * Complex.I)

/-- Double integral of `f` over the rectangle `[x₀, x₁] × [y₀, y₁]`. -/
noncomputable def rectInt (f : ℂ → ℝ) (x₀ y₀ x₁ y₁ : ℝ) : ℝ :=
  ∫ x in x₀..x₁, ∫ y in y₀..y₁, f ((x : ℂ) + (y : ℂ) * Complex.I)

/-- Pointwise directional derivative of `f : ℂ → ℂ` along `v`. -/
lemma deriv_line_eq_dxc_dyc {f : ℂ → ℂ} (hf : ContDiff ℝ sm f) (z₀ v : ℂ) (t : ℝ) :
    deriv (fun s : ℝ => f (z₀ + (s : ℂ) * v)) t =
      (v.re : ℂ) * dxc f (z₀ + (t : ℂ) * v) + (v.im : ℂ) * dyc f (z₀ + (t : ℂ) * v) := by
  have hg : HasDerivAt (fun s : ℝ => z₀ + (s : ℂ) * v) v t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add z₀
  have hfd := HasFDerivAt.comp_hasDerivAt t (diff_of_sm hf _).hasFDerivAt hg
  change deriv (f ∘ fun s : ℝ => z₀ + (s : ℂ) * v) t = _
  rw [hfd.deriv]
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  have happ : fderiv ℝ f (z₀ + (t : ℂ) * v) v =
      (v.re : ℂ) * dxc f (z₀ + (t : ℂ) * v) + (v.im : ℂ) * dyc f (z₀ + (t : ℂ) * v) := by
    have h := congrArg (fderiv ℝ f (z₀ + (t : ℂ) * v)) hv
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
        ← deriv_x_eq_fderiv (diff_of_sm hf (z₀ + (t : ℂ) * v)),
        ← deriv_y_eq_fderiv (diff_of_sm hf (z₀ + (t : ℂ) * v))] at h
    exact h
  exact happ

/-- `segForm` equals `v.re * formX + v.im * formY`. -/
lemma segForm_eq_forms {W : Field} (hW : okS W) (z₀ v : ℂ) (t : ℝ) :
    segForm W z₀ v t =
      v.re * formX W (z₀ + (t : ℂ) * v) + v.im * formY W (z₀ + (t : ℂ) * v) := by
  unfold segForm dargLine formX formY
  rw [deriv_line_eq_dxc_dyc hW.1 z₀ v t, add_div, mul_div_assoc, mul_div_assoc,
      Complex.add_im, Complex.mul_im, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  ring

/-- `segForm` is unchanged by any smooth gauge transformation `exp(i φ)`. -/
lemma segForm_gauge_inv {W : Field} (hW : okS W) {φ : ℂ → ℝ} (hφ : ContDiff ℝ sm φ)
    (z₀ v : ℂ) (t : ℝ) (hnz : W.1 (z₀ + (t : ℂ) * v) ≠ 0) :
    segForm (fun X => Complex.exp (Complex.I * (φ X : ℂ)) * W.1 X,
      fun X => W.2.1 X + dx φ X, fun X => W.2.2 X + dy φ X) z₀ v t =
    segForm W z₀ v t := by
  unfold segForm dargLine
  set z := z₀ + (t : ℂ) * v
  have hlin : HasDerivAt (fun s : ℝ => z₀ + (s : ℂ) * v) v t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add z₀
  have hφ_d : HasDerivAt (fun s : ℝ => φ (z₀ + (s : ℂ) * v))
      (v.re * dx φ z + v.im * dy φ z) t := by
    have hfd := HasFDerivAt.comp_hasDerivAt t (diff_of_sm hφ z).hasFDerivAt hlin
    refine hfd.congr_deriv ?_
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← dx_eq_fderiv (diff_of_sm hφ z), ← dy_eq_fderiv (diff_of_sm hφ z)]
  have he_d : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (φ (z₀ + (s : ℂ) * v) : ℂ)))
      (Complex.exp (Complex.I * (φ z : ℂ)) *
        (Complex.I * ((v.re * dx φ z + v.im * dy φ z : ℝ) : ℂ))) t := by
    have heq_e : (fun s : ℝ => Complex.exp (Complex.I * (φ (z₀ + (s : ℂ) * v) : ℂ))) =
        fun s : ℝ => (Real.cos (φ (z₀ + (s : ℂ) * v)) : ℂ) + (Real.sin (φ (z₀ + (s : ℂ) * v)) : ℂ) * Complex.I :=
      funext fun s => by
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [heq_e]
    have hc := ((Real.hasDerivAt_cos (φ z)).comp t hφ_d).ofReal_comp
    have hs := (((Real.hasDerivAt_sin (φ z)).comp t hφ_d).ofReal_comp).mul_const Complex.I
    exact (hc.add hs).congr_deriv (by
      rw [mul_comm Complex.I (φ z : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg]
      ring_nf; rw [Complex.I_sq]; ring)
  have hw_d : HasDerivAt (fun s : ℝ => W.1 (z₀ + (s : ℂ) * v))
      (deriv (fun s : ℝ => W.1 (z₀ + (s : ℂ) * v)) t) t := by
    have hcd : ContDiff ℝ sm (fun s : ℝ => W.1 (z₀ + (s : ℂ) * v)) :=
      hW.1.comp (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))
    exact (hcd.differentiable smTop_ne_zero t).hasDerivAt
  have hd_prod : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (φ (z₀ + (s : ℂ) * v) : ℂ)) * W.1 (z₀ + (s : ℂ) * v))
      (Complex.exp (Complex.I * (φ z : ℂ)) *
        (Complex.I * ((v.re * dx φ z + v.im * dy φ z : ℝ) : ℂ)) * W.1 z +
       Complex.exp (Complex.I * (φ z : ℂ)) * deriv (fun s : ℝ => W.1 (z₀ + (s : ℂ) * v)) t) t :=
    he_d.mul hw_d
  rw [hd_prod.deriv]
  have he_nz := Complex.exp_ne_zero (Complex.I * (φ z : ℂ))
  have hdiv :
      (Complex.exp (Complex.I * (φ z : ℂ)) *
          (Complex.I * ((v.re * dx φ z + v.im * dy φ z : ℝ) : ℂ)) * W.1 z +
        Complex.exp (Complex.I * (φ z : ℂ)) *
          deriv (fun s : ℝ => W.1 (z₀ + (s : ℂ) * v)) t) /
      (Complex.exp (Complex.I * (φ z : ℂ)) * W.1 z) =
      Complex.I * ((v.re * dx φ z + v.im * dy φ z : ℝ) : ℂ) +
        deriv (fun s : ℝ => W.1 (z₀ + (s : ℂ) * v)) t / W.1 z := by
    field_simp [he_nz, hnz]
    rw [show (fun s : ℝ => W.1 (z₀ + v * (s : ℂ))) = fun s : ℝ => W.1 (z₀ + (s : ℂ) * v) from
      funext fun s => by ring_nf]
  change ((Complex.exp (Complex.I * (φ z : ℂ)) *
        (Complex.I * ((v.re * dx φ z + v.im * dy φ z : ℝ) : ℂ)) * W.1 z +
      Complex.exp (Complex.I * (φ z : ℂ)) *
        deriv (fun s : ℝ => W.1 (z₀ + (s : ℂ) * v)) t) /
    (Complex.exp (Complex.I * (φ z : ℂ)) * W.1 z)).im -
    (v.re * (W.2.1 z + dx φ z) + v.im * (W.2.2 z + dy φ z)) = _
  rw [hdiv]; simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul]
  ring

/-- `segForm` is invariant under `radGauge`. -/
lemma segForm_radGauge {W : Field} (hW : okS W) (z₀ v : ℂ) (t : ℝ)
    (hnz : W.1 (z₀ + (t : ℂ) * v) ≠ 0) :
    segForm (radGauge W) z₀ v t = segForm W z₀ v t := by
  have hφ := (contDiff_radGaugePhase hW).neg
  have heq : radGauge W =
      (fun X => Complex.exp (Complex.I * ((-radGaugePhase W X) : ℂ)) * W.1 X,
       fun X => W.2.1 X + dx (fun Y => -radGaugePhase W Y) X,
       fun X => W.2.2 X + dy (fun Y => -radGaugePhase W Y) X) := by
    unfold radGauge
    have hdx_neg : ∀ X, dx (fun Y => -radGaugePhase W Y) X = -dx (radGaugePhase W) X := fun X => by
      simp [dx]
    have hdy_neg : ∀ X, dy (fun Y => -radGaugePhase W Y) X = -dy (radGaugePhase W) X := fun X => by
      simp [dy]
    refine Prod.ext (funext fun X => ?_) (Prod.ext (funext fun X => ?_) (funext fun X => ?_))
    · simp [mul_neg, neg_mul]
    · dsimp only; rw [hdx_neg]; exact (grad_radGaugePhase hW X).1.symm.trans (by ring)
    · dsimp only; rw [hdy_neg]; exact (grad_radGaugePhase hW X).2.symm.trans (by ring)
  rw [heq]; exact segForm_gauge_inv hW hφ z₀ v t hnz

/-- `segForm` shifts by translation. -/
lemma segForm_shift (W : Field) (z₀ v : ℂ) (t : ℝ) :
    segForm W z₀ v t = segForm (fun X => W.1 (z₀ + X), fun X => W.2.1 (z₀ + X),
      fun X => W.2.2 (z₀ + X)) 0 v t := by
  simp [segForm, dargLine]

/-- Orientation reversal for `segForm` along a segment of length `L`. -/
lemma integral_segForm_rev (W : Field) (z₀ v : ℂ) (L : ℝ) :
    ∫ t in (0 : ℝ)..L, segForm W (z₀ + (L : ℂ) * v) (-v) t =
      -∫ t in (0 : ℝ)..L, segForm W z₀ v t := by
  have hpt : ∀ t : ℝ, segForm W (z₀ + (L : ℂ) * v) (-v) t = -segForm W z₀ v (L - t) := fun t => by
    unfold segForm dargLine
    have hz_eq : z₀ + (L : ℂ) * v + (t : ℂ) * (-v) = z₀ + ((L - t : ℝ) : ℂ) * v := by
      push_cast; ring
    have hd_eq : deriv (fun s : ℝ => W.1 (z₀ + (L : ℂ) * v + (s : ℂ) * (-v))) t =
        -deriv (fun s : ℝ => W.1 (z₀ + (s : ℂ) * v)) (L - t) := by
      have hfn : (fun s : ℝ => W.1 (z₀ + (L : ℂ) * v + (s : ℂ) * (-v))) =
          fun s : ℝ => W.1 (z₀ + ((L - s : ℝ) : ℂ) * v) := funext fun s => by
        push_cast; ring_nf
      rw [hfn]
      exact deriv_comp_const_sub (fun s : ℝ => W.1 (z₀ + (s : ℂ) * v)) L t
    rw [hz_eq, hd_eq, neg_div, Complex.neg_im, Complex.neg_re, Complex.neg_im]
    ring
  rw [intervalIntegral.integral_congr fun t _ => hpt t, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left (fun t => segForm W z₀ v t) L, sub_zero, sub_self]

/-- Continuity of `formX` and `formY` wherever `W.1 ≠ 0`. -/
lemma form_contDiffAt {W : Field} (hW : okS W) {z : ℂ} (hnz : W.1 z ≠ 0) :
    ContDiffAt ℝ sm (formX W) z ∧ ContDiffAt ℝ sm (formY W) z := by
  have hdivx : ContDiffAt ℝ sm (fun w => dxc W.1 w / W.1 w) z :=
    mv1_contDiffAt_div_c (contDiff_dxc hW.1).contDiffAt hW.1.contDiffAt hnz
  have hdivy : ContDiffAt ℝ sm (fun w => dyc W.1 w / W.1 w) z :=
    mv1_contDiffAt_div_c (contDiff_dyc hW.1).contDiffAt hW.1.contDiffAt hnz
  exact ⟨(Complex.imCLM.contDiff.contDiffAt.comp z hdivx).sub hW.2.1.contDiffAt,
         (Complex.imCLM.contDiff.contDiffAt.comp z hdivy).sub hW.2.2.contDiffAt⟩

/-- Exact curl identity: `dx (formY W) - dy (formX W) = - B W` wherever `W.1 ≠ 0`. -/
lemma curl_form_eq_neg_B {W : Field} (hW : okS W) {z : ℂ} (hnz : W.1 z ≠ 0) :
    dx (formY W) z - dy (formX W) z = -B W z := by
  have hd_x_quot : dx (fun w => (dyc W.1 w / W.1 w).im) z =
      ((dxc (dyc W.1) z * W.1 z - dyc W.1 z * dxc W.1 z) / W.1 z ^ 2).im := by
    have h1 : HasDerivAt (fun t : ℝ => dyc W.1 (z + (t : ℂ))) (dxc (dyc W.1) z) 0 :=
      mv1_hasDerivAt_xc (contDiff_dyc hW.1) z
    have h2 : HasDerivAt (fun t : ℝ => W.1 (z + (t : ℂ))) (dxc W.1 z) 0 :=
      mv1_hasDerivAt_xc hW.1 z
    have hq := h1.div h2 (by simpa using hnz)
    simpa [dx, Function.comp_def] using (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hq).deriv
  have hd_y_quot : dy (fun w => (dxc W.1 w / W.1 w).im) z =
      ((dyc (dxc W.1) z * W.1 z - dxc W.1 z * dyc W.1 z) / W.1 z ^ 2).im := by
    have h1 : HasDerivAt (fun t : ℝ => dxc W.1 (z + Complex.I * (t : ℂ))) (dyc (dxc W.1) z) 0 :=
      mv1_hasDerivAt_yc (contDiff_dxc hW.1) z
    have h2 : HasDerivAt (fun t : ℝ => W.1 (z + Complex.I * (t : ℂ))) (dyc W.1 z) 0 :=
      mv1_hasDerivAt_yc hW.1 z
    have hq := h1.div h2 (by simpa using hnz)
    simpa [dy, Function.comp_def] using (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hq).deriv
  have hdx_sub : dx (formY W) z = dx (fun w => (dyc W.1 w / W.1 w).im) z - dx W.2.2 z := by
    have h1 : HasDerivAt (fun t : ℝ => (dyc W.1 (z + (t : ℂ)) / W.1 (z + (t : ℂ))).im)
        (dx (fun w => (dyc W.1 w / W.1 w).im) z) 0 := by
      have hc := (Complex.imCLM.contDiff.contDiffAt.comp z
        (mv1_contDiffAt_div_c (contDiff_dyc hW.1).contDiffAt hW.1.contDiffAt hnz)).differentiableAt smTop_ne_zero
      have hg : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
      have hd := HasFDerivAt.comp_hasDerivAt 0 (by simpa using hc.hasFDerivAt) hg
      exact hd.congr_deriv hd.deriv.symm
    have h2 := hasDerivAt_x hW.2.2 z 0
    have hsub := (h1.sub h2).deriv
    change deriv ((fun t : ℝ => (dyc W.1 (z + (t : ℂ)) / W.1 (z + (t : ℂ))).im) -
      (fun s : ℝ => W.2.2 (z + (s : ℂ)))) 0 = _
    simpa [dx] using hsub
  have hdy_sub : dy (formX W) z = dy (fun w => (dxc W.1 w / W.1 w).im) z - dy W.2.1 z := by
    have h1 : HasDerivAt (fun t : ℝ => (dxc W.1 (z + Complex.I * (t : ℂ)) / W.1 (z + Complex.I * (t : ℂ))).im)
        (dy (fun w => (dxc W.1 w / W.1 w).im) z) 0 := by
      have hc := (Complex.imCLM.contDiff.contDiffAt.comp z
        (mv1_contDiffAt_div_c (contDiff_dxc hW.1).contDiffAt hW.1.contDiffAt hnz)).differentiableAt smTop_ne_zero
      have hg : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add z
      have hd := HasFDerivAt.comp_hasDerivAt 0 (by simpa using hc.hasFDerivAt) hg
      exact hd.congr_deriv hd.deriv.symm
    have h2 := hasDerivAt_y hW.2.1 z 0
    have hsub := (h1.sub h2).deriv
    change deriv ((fun t : ℝ => (dxc W.1 (z + Complex.I * (t : ℂ)) / W.1 (z + Complex.I * (t : ℂ))).im) -
      (fun s : ℝ => W.2.1 (z + Complex.I * (s : ℂ)))) 0 = _
    simpa [dy] using hsub
  have hcomm : dxc (dyc W.1) z = dyc (dxc W.1) z := by
    have hre : dx (dy (fun w => (W.1 w).re)) z = dy (dx (fun w => (W.1 w).re)) z :=
      dx_dy_comm (Complex.reCLM.contDiff.comp hW.1) z
    have him : dx (dy (fun w => (W.1 w).im)) z = dy (dx (fun w => (W.1 w).im)) z :=
      dx_dy_comm (Complex.imCLM.contDiff.comp hW.1) z
    have hsplit_x : ∀ (g : ℂ → ℂ), ContDiff ℝ sm g → ∀ w : ℂ,
        (dxc g w).re = dx (fun y => (g y).re) w ∧ (dxc g w).im = dx (fun y => (g y).im) w :=
      fun g hg w => by
        have hd := mv1_hasDerivAt_xc hg w
        exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).deriv.symm,
               (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd).deriv.symm⟩
    have hsplit_y : ∀ (g : ℂ → ℂ), ContDiff ℝ sm g → ∀ w : ℂ,
        (dyc g w).re = dy (fun y => (g y).re) w ∧ (dyc g w).im = dy (fun y => (g y).im) w :=
      fun g hg w => by
        have hd := mv1_hasDerivAt_yc hg w
        exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).deriv.symm,
               (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd).deriv.symm⟩
    apply Complex.ext
    · rw [(hsplit_x _ (contDiff_dyc hW.1) z).1, (hsplit_y _ (contDiff_dxc hW.1) z).1,
          show (fun w => (dyc W.1 w).re) = dy (fun w => (W.1 w).re) from
            funext fun w => (hsplit_y _ hW.1 w).1,
          show (fun w => (dxc W.1 w).re) = dx (fun w => (W.1 w).re) from
            funext fun w => (hsplit_x _ hW.1 w).1, hre]
    · rw [(hsplit_x _ (contDiff_dyc hW.1) z).2, (hsplit_y _ (contDiff_dxc hW.1) z).2,
          show (fun w => (dyc W.1 w).im) = dy (fun w => (W.1 w).im) from
            funext fun w => (hsplit_y _ hW.1 w).2,
          show (fun w => (dxc W.1 w).im) = dx (fun w => (W.1 w).im) from
            funext fun w => (hsplit_x _ hW.1 w).2, him]
  rw [hdx_sub, hdy_sub, hd_x_quot, hd_y_quot, hcomm]
  unfold B; ring

/-- `sqBd` expressed in terms of `segForm` along the 4 edges. -/
lemma sqBd_eq_segForms {W : Field} (hW : okS W) (x₀ y₀ x₁ y₁ : ℝ) :
    sqBd W x₀ y₀ x₁ y₁ =
      (∫ t in (0 : ℝ)..(x₁ - x₀), segForm W ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I) 1 t) +
      (∫ t in (0 : ℝ)..(y₁ - y₀), segForm W ((x₁ : ℂ) + (y₀ : ℂ) * Complex.I) Complex.I t) -
      (∫ t in (0 : ℝ)..(x₁ - x₀), segForm W ((x₀ : ℂ) + (y₁ : ℂ) * Complex.I) 1 t) -
      (∫ t in (0 : ℝ)..(y₁ - y₀), segForm W ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I) Complex.I t) := by
  unfold sqBd
  have hh : ∀ y : ℝ,
      ∫ t in (0 : ℝ)..(x₁ - x₀), segForm W ((x₀ : ℂ) + (y : ℂ) * Complex.I) 1 t =
      ∫ x in x₀..x₁, formX W ((x : ℂ) + (y : ℂ) * Complex.I) := fun y => by
    rw [intervalIntegral.integral_congr fun t _ => by rw [segForm_eq_forms hW]]
    simpa [add_assoc, add_comm, add_left_comm] using
      intervalIntegral.integral_comp_add_left
        (fun x : ℝ => formX W ((x : ℂ) + (y : ℂ) * Complex.I)) x₀ (a := 0) (b := x₁ - x₀)
  have hv : ∀ x : ℝ,
      ∫ t in (0 : ℝ)..(y₁ - y₀), segForm W ((x : ℂ) + (y₀ : ℂ) * Complex.I) Complex.I t =
      ∫ y in y₀..y₁, formY W ((x : ℂ) + (y : ℂ) * Complex.I) := fun x => by
    rw [intervalIntegral.integral_congr fun t _ => by rw [segForm_eq_forms hW]]
    simpa [add_mul, add_assoc] using
      intervalIntegral.integral_comp_add_left
        (fun y : ℝ => formY W ((x : ℂ) + (y : ℂ) * Complex.I)) y₀ (a := 0) (b := y₁ - y₀)
  rw [hh y₀, hv x₁, hh y₁, hv x₀]

/-- `sqBd` is invariant under `radGauge` when `W.1 ≠ 0` on the boundary. -/
lemma sqBd_radGauge {W : Field} (hW : okS W) {x₀ y₀ x₁ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hbx : ∀ x ∈ Set.Icc x₀ x₁,
      W.1 ((x : ℂ) + (y₀ : ℂ) * Complex.I) ≠ 0 ∧ W.1 ((x : ℂ) + (y₁ : ℂ) * Complex.I) ≠ 0)
    (hby : ∀ y ∈ Set.Icc y₀ y₁,
      W.1 ((x₀ : ℂ) + (y : ℂ) * Complex.I) ≠ 0 ∧ W.1 ((x₁ : ℂ) + (y : ℂ) * Complex.I) ≠ 0) :
    sqBd (radGauge W) x₀ y₀ x₁ y₁ = sqBd W x₀ y₀ x₁ y₁ := by
  rw [sqBd_eq_segForms (okS_radGauge hW), sqBd_eq_segForms hW]
  have e1 : ∫ t in (0 : ℝ)..(x₁ - x₀), segForm (radGauge W) ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I) 1 t =
      ∫ t in (0 : ℝ)..(x₁ - x₀), segForm W ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I) 1 t :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le (sub_nonneg.mpr hx)] at ht
      refine segForm_radGauge hW _ 1 t ?_
      have heq : (x₀ : ℂ) + (y₀ : ℂ) * Complex.I + (t : ℂ) * 1 = ((x₀ + t : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq]; exact (hbx (x₀ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
  have e2 : ∫ t in (0 : ℝ)..(y₁ - y₀), segForm (radGauge W) ((x₁ : ℂ) + (y₀ : ℂ) * Complex.I) Complex.I t =
      ∫ t in (0 : ℝ)..(y₁ - y₀), segForm W ((x₁ : ℂ) + (y₀ : ℂ) * Complex.I) Complex.I t :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le (sub_nonneg.mpr hy)] at ht
      refine segForm_radGauge hW _ Complex.I t ?_
      have heq : (x₁ : ℂ) + (y₀ : ℂ) * Complex.I + (t : ℂ) * Complex.I = (x₁ : ℂ) + ((y₀ + t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq]; exact (hby (y₀ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
  have e3 : ∫ t in (0 : ℝ)..(x₁ - x₀), segForm (radGauge W) ((x₀ : ℂ) + (y₁ : ℂ) * Complex.I) 1 t =
      ∫ t in (0 : ℝ)..(x₁ - x₀), segForm W ((x₀ : ℂ) + (y₁ : ℂ) * Complex.I) 1 t :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le (sub_nonneg.mpr hx)] at ht
      refine segForm_radGauge hW _ 1 t ?_
      have heq : (x₀ : ℂ) + (y₁ : ℂ) * Complex.I + (t : ℂ) * 1 = ((x₀ + t : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq]; exact (hbx (x₀ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
  have e4 : ∫ t in (0 : ℝ)..(y₁ - y₀), segForm (radGauge W) ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I) Complex.I t =
      ∫ t in (0 : ℝ)..(y₁ - y₀), segForm W ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I) Complex.I t :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le (sub_nonneg.mpr hy)] at ht
      refine segForm_radGauge hW _ Complex.I t ?_
      have heq : (x₀ : ℂ) + (y₀ : ℂ) * Complex.I + (t : ℂ) * Complex.I = (x₀ : ℂ) + ((y₀ + t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq]; exact (hby (y₀ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
  rw [e1, e2, e3, e4]

private lemma mv1_ftc_horiz {g : ℂ → ℝ} {x₀ x₁ y : ℝ} (hx : x₀ ≤ x₁)
    (hd : ∀ x ∈ Set.Icc x₀ x₁, DifferentiableAt ℝ g ((x : ℂ) + (y : ℂ) * Complex.I))
    (hint : IntervalIntegrable (fun x : ℝ => dx g ((x : ℂ) + (y : ℂ) * Complex.I)) volume x₀ x₁) :
    ∫ x in x₀..x₁, dx g ((x : ℂ) + (y : ℂ) * Complex.I) =
      g ((x₁ : ℂ) + (y : ℂ) * Complex.I) - g ((x₀ : ℂ) + (y : ℂ) * Complex.I) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I)) (fun x hx_m => ?_) hint
  rw [Set.uIcc_of_le hx] at hx_m
  have hgx : HasDerivAt (fun s : ℝ => (s : ℂ) + (y : ℂ) * Complex.I) (1 : ℂ) x := by
    convert (hasDerivAt_id x).ofReal_comp.add_const ((y : ℂ) * Complex.I) using 1
    simp
  have hfg : HasFDerivAt g (fderiv ℝ g ((x : ℂ) + (y : ℂ) * Complex.I)) ((x : ℂ) + (y : ℂ) * Complex.I) :=
    (hd x hx_m).hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => g ((s : ℂ) + (y : ℂ) * Complex.I))
      (fderiv ℝ g ((x : ℂ) + (y : ℂ) * Complex.I) 1) x :=
    HasFDerivAt.comp_hasDerivAt x hfg hgx
  exact hcomp.congr_deriv (dx_eq_fderiv (hd x hx_m)).symm

private lemma mv1_ftc_vert {g : ℂ → ℝ} {x y₀ y₁ : ℝ} (hy : y₀ ≤ y₁)
    (hd : ∀ y ∈ Set.Icc y₀ y₁, DifferentiableAt ℝ g ((x : ℂ) + (y : ℂ) * Complex.I))
    (hint : IntervalIntegrable (fun y : ℝ => dy g ((x : ℂ) + (y : ℂ) * Complex.I)) volume y₀ y₁) :
    ∫ y in y₀..y₁, dy g ((x : ℂ) + (y : ℂ) * Complex.I) =
      g ((x : ℂ) + (y₁ : ℂ) * Complex.I) - g ((x : ℂ) + (y₀ : ℂ) * Complex.I) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ => g ((x : ℂ) + (y : ℂ) * Complex.I)) (fun y hy_m => ?_) hint
  rw [Set.uIcc_of_le hy] at hy_m
  have hgy : HasDerivAt (fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I) Complex.I y := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I y := by
      simpa using ((hasDerivAt_id y).ofReal_comp).mul_const Complex.I
    convert h1.const_add (x : ℂ) using 1
    all_goals simp
  have hfg : HasFDerivAt g (fderiv ℝ g ((x : ℂ) + (y : ℂ) * Complex.I)) ((x : ℂ) + (y : ℂ) * Complex.I) :=
    (hd y hy_m).hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => g ((x : ℂ) + (s : ℂ) * Complex.I))
      (fderiv ℝ g ((x : ℂ) + (y : ℂ) * Complex.I) Complex.I) y :=
    HasFDerivAt.comp_hasDerivAt y hfg hgy
  exact hcomp.congr_deriv (dy_eq_fderiv (hd y hy_m)).symm

/-- Green's theorem on a zero-free closed rectangle `[x₀, x₁] × [y₀, y₁]`. -/
theorem sqBd_add_rectB_eq_zero {W : Field} (hW : okS W) {x₀ y₀ x₁ y₁ : ℝ}
    (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hnz : ∀ x ∈ Set.Icc x₀ x₁, ∀ y ∈ Set.Icc y₀ y₁,
      W.1 ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0) :
    sqBd W x₀ y₀ x₁ y₁ + rectB W x₀ y₀ x₁ y₁ = 0 := by
  have hc_rect : ContinuousOn (fun p : ℝ × ℝ => B W ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁) :=
    ((cont_of_sm (contDiff_B hW)).comp (by fun_prop)).continuousOn
  have hmap_cd : ContDiff ℝ sm (fun w : ℝ × ℝ => (w.1 : ℂ) + (w.2 : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have hcx : ContinuousOn (fun p : ℝ × ℝ => dx (formY W) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁) := by
    have hfun : ∀ p ∈ Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁,
        ContDiffAt ℝ sm (fun w : ℝ × ℝ => dx (formY W) ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)) p := by
      intro p hp
      have hcd := (form_contDiffAt hW (hnz p.1 hp.1 p.2 hp.2)).2
      have hd_cd : ContDiffAt ℝ sm (dx (formY W)) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
        have heq : dx (formY W) =ᶠ[𝓝 ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)]
            fun z => fderiv ℝ (formY W) z 1 := by
          have ho : ∀ᶠ z in 𝓝 ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), W.1 z ≠ 0 :=
            (hW.1.continuous.isOpen_preimage {0}ᶜ isOpen_compl_singleton).mem_nhds
              (hnz p.1 hp.1 p.2 hp.2)
          exact ho.mono fun z hz => dx_eq_fderiv ((form_contDiffAt hW hz).2.differentiableAt smTop_ne_zero)
        exact ContDiffAt.congr_of_eventuallyEq
          ((hcd.fderiv_right (by rw [sm_add_one])).clm_apply contDiffAt_const) heq
      exact hd_cd.comp p hmap_cd.contDiffAt
    exact fun p hp => (hfun p hp).continuousAt.continuousWithinAt
  have hcy : ContinuousOn (fun p : ℝ × ℝ => dy (formX W) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁) := by
    have hfun : ∀ p ∈ Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁,
        ContDiffAt ℝ sm (fun w : ℝ × ℝ => dy (formX W) ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)) p := by
      intro p hp
      have hcd := (form_contDiffAt hW (hnz p.1 hp.1 p.2 hp.2)).1
      have hd_cd : ContDiffAt ℝ sm (dy (formX W)) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
        have heq : dy (formX W) =ᶠ[𝓝 ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)]
            fun z => fderiv ℝ (formX W) z Complex.I := by
          have ho : ∀ᶠ z in 𝓝 ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I), W.1 z ≠ 0 :=
            (hW.1.continuous.isOpen_preimage {0}ᶜ isOpen_compl_singleton).mem_nhds
              (hnz p.1 hp.1 p.2 hp.2)
          exact ho.mono fun z hz => dy_eq_fderiv ((form_contDiffAt hW hz).1.differentiableAt smTop_ne_zero)
        exact ContDiffAt.congr_of_eventuallyEq
          ((hcd.fderiv_right (by rw [sm_add_one])).clm_apply contDiffAt_const) heq
      exact hd_cd.comp p hmap_cd.contDiffAt
    exact fun p hp => (hfun p hp).continuousAt.continuousWithinAt
  have hi_cx : IntegrableOn (fun p : ℝ × ℝ => dx (formY W) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁) (volume.prod volume) :=
    hcx.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hi_cy : IntegrableOn (fun p : ℝ × ℝ => dy (formX W) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁) (volume.prod volume) :=
    hcy.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h1 : ∫ x in x₀..x₁, ∫ y in y₀..y₁, dx (formY W) ((x : ℂ) + (y : ℂ) * Complex.I) =
      (∫ y in y₀..y₁, formY W ((x₁ : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y in y₀..y₁, formY W ((x₀ : ℂ) + (y : ℂ) * Complex.I)) := by
    have hsw : ∫ x in x₀..x₁, ∫ y in y₀..y₁, dx (formY W) ((x : ℂ) + (y : ℂ) * Complex.I) =
        ∫ y in y₀..y₁, ∫ x in x₀..x₁, dx (formY W) ((x : ℂ) + (y : ℂ) * Complex.I) := by
      have hi : Integrable (fun p : ℝ × ℝ => dx (formY W) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
          ((volume.restrict (Set.Ioc x₀ x₁)).prod (volume.restrict (Set.Ioc y₀ y₁))) := by
        rw [Measure.prod_restrict]
        exact hi_cx.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      simp_rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hy]
      exact integral_integral_swap hi
    rw [hsw]
    have hfy_c : ∀ y ∈ Set.Icc y₀ y₁,
        ∫ x in x₀..x₁, dx (formY W) ((x : ℂ) + (y : ℂ) * Complex.I) =
          formY W ((x₁ : ℂ) + (y : ℂ) * Complex.I) - formY W ((x₀ : ℂ) + (y : ℂ) * Complex.I) :=
      fun y hy_m => mv1_ftc_horiz hx
        (fun x hx_m => (form_contDiffAt hW (hnz x hx_m y hy_m)).2.differentiableAt smTop_ne_zero)
        ((hcx.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x hx_m => ⟨hx_m, hy_m⟩).intervalIntegrable_of_Icc hx)
    rw [intervalIntegral.integral_congr fun y hy_m => hfy_c y (by rwa [Set.uIcc_of_le hy] at hy_m)]
    have hc_edge : ∀ x ∈ Set.Icc x₀ x₁,
        IntervalIntegrable (fun y : ℝ => formY W ((x : ℂ) + (y : ℂ) * Complex.I)) volume y₀ y₁ := fun x hx_m => by
      have hc : ContinuousOn (fun y : ℝ => formY W ((x : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc y₀ y₁) :=
        fun (y : ℝ) hy_m => ((form_contDiffAt hW (hnz x hx_m y hy_m)).2.continuousAt.comp
          (f := fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I)
          (by fun_prop : Continuous fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I).continuousAt).continuousWithinAt
      exact hc.intervalIntegrable_of_Icc hy
    exact intervalIntegral.integral_sub (hc_edge x₁ ⟨hx, le_rfl⟩) (hc_edge x₀ ⟨le_rfl, hx⟩)
  have h2 : ∫ x in x₀..x₁, ∫ y in y₀..y₁, dy (formX W) ((x : ℂ) + (y : ℂ) * Complex.I) =
      (∫ x in x₀..x₁, formX W ((x : ℂ) + (y₁ : ℂ) * Complex.I)) -
      (∫ x in x₀..x₁, formX W ((x : ℂ) + (y₀ : ℂ) * Complex.I)) := by
    have hfx_c : ∀ x ∈ Set.Icc x₀ x₁,
        ∫ y in y₀..y₁, dy (formX W) ((x : ℂ) + (y : ℂ) * Complex.I) =
          formX W ((x : ℂ) + (y₁ : ℂ) * Complex.I) - formX W ((x : ℂ) + (y₀ : ℂ) * Complex.I) :=
      fun x hx_m => mv1_ftc_vert hy
        (fun y hy_m => (form_contDiffAt hW (hnz x hx_m y hy_m)).1.differentiableAt smTop_ne_zero)
        ((hcy.comp (continuous_const.prodMk continuous_id).continuousOn
          fun y hy_m => ⟨hx_m, hy_m⟩).intervalIntegrable_of_Icc hy)
    rw [intervalIntegral.integral_congr fun x hx_m => hfx_c x (by rwa [Set.uIcc_of_le hx] at hx_m)]
    have hc_edge : ∀ y ∈ Set.Icc y₀ y₁,
        IntervalIntegrable (fun x : ℝ => formX W ((x : ℂ) + (y : ℂ) * Complex.I)) volume x₀ x₁ := fun y hy_m => by
      have hc : ContinuousOn (fun x : ℝ => formX W ((x : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc x₀ x₁) :=
        fun (x : ℝ) hx_m => ((form_contDiffAt hW (hnz x hx_m y hy_m)).1.continuousAt.comp
          (f := fun s : ℝ => (s : ℂ) + (y : ℂ) * Complex.I)
          (by fun_prop : Continuous fun s : ℝ => (s : ℂ) + (y : ℂ) * Complex.I).continuousAt).continuousWithinAt
      exact hc.intervalIntegrable_of_Icc hx
    exact intervalIntegral.integral_sub (hc_edge y₁ ⟨hy, le_rfl⟩) (hc_edge y₀ ⟨le_rfl, hy⟩)
  have hsub_eq : rectB W x₀ y₀ x₁ y₁ =
      -(∫ x in x₀..x₁, ∫ y in y₀..y₁,
        (dx (formY W) ((x : ℂ) + (y : ℂ) * Complex.I) -
         dy (formX W) ((x : ℂ) + (y : ℂ) * Complex.I))) := by
    unfold rectB
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx_m => ?_
    rw [Set.uIcc_of_le hx] at hx_m
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y hy_m => ?_
    rw [Set.uIcc_of_le hy] at hy_m
    linarith [curl_form_eq_neg_B hW (hnz x hx_m y hy_m)]
  have hsplit : ∫ x in x₀..x₁, ∫ y in y₀..y₁,
      (dx (formY W) ((x : ℂ) + (y : ℂ) * Complex.I) -
       dy (formX W) ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ x in x₀..x₁, ∫ y in y₀..y₁, dx (formY W) ((x : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ x in x₀..x₁, ∫ y in y₀..y₁, dy (formX W) ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    have hix : ∀ x ∈ Set.Icc x₀ x₁,
        IntervalIntegrable (fun y => dx (formY W) ((x : ℂ) + (y : ℂ) * Complex.I)) volume y₀ y₁ :=
      fun x hx_m => (hcx.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy_m => ⟨hx_m, hy_m⟩).intervalIntegrable_of_Icc hy
    have hiy : ∀ x ∈ Set.Icc x₀ x₁,
        IntervalIntegrable (fun y => dy (formX W) ((x : ℂ) + (y : ℂ) * Complex.I)) volume y₀ y₁ :=
      fun x hx_m => (hcy.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy_m => ⟨hx_m, hy_m⟩).intervalIntegrable_of_Icc hy
    have hi_x_out : IntervalIntegrable
        (fun x => ∫ y in y₀..y₁, dx (formY W) ((x : ℂ) + (y : ℂ) * Complex.I)) volume x₀ x₁ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
      have hi_p : IntegrableOn (fun p : ℝ × ℝ => dx (formY W) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
          (Set.Ioc x₀ x₁ ×ˢ Set.Ioc y₀ y₁) (volume.prod volume) :=
        hi_cx.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [IntegrableOn, ← Measure.prod_restrict] at hi_p
      simpa only [IntegrableOn, intervalIntegral.integral_of_le hy] using hi_p.integral_prod_left
    have hi_y_out : IntervalIntegrable
        (fun x => ∫ y in y₀..y₁, dy (formX W) ((x : ℂ) + (y : ℂ) * Complex.I)) volume x₀ x₁ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
      have hi_p : IntegrableOn (fun p : ℝ × ℝ => dy (formX W) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
          (Set.Ioc x₀ x₁ ×ˢ Set.Ioc y₀ y₁) (volume.prod volume) :=
        hi_cy.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [IntegrableOn, ← Measure.prod_restrict] at hi_p
      simpa only [IntegrableOn, intervalIntegral.integral_of_le hy] using hi_p.integral_prod_left
    exact (intervalIntegral.integral_congr fun x hx_m => by
      rw [Set.uIcc_of_le hx] at hx_m
      exact intervalIntegral.integral_sub (hix x hx_m) (hiy x hx_m)).trans
      (intervalIntegral.integral_sub hi_x_out hi_y_out)
  unfold sqBd; rw [hsub_eq, hsplit, h1, h2]; ring

/-- Leibniz rule for `θ ↦ ∫ r in r₀..g θ, f r θ` with `C¹` upper limit `g`. -/
private lemma hasDerivAt_integral_var_upper {r₀ θ α β : ℝ} (hθ : θ ∈ Set.Icc α β)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hrg : ∀ s ∈ Set.Icc α β, r₀ ≤ g s)
    {f df : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hUo : IsOpen U)
    (hsub : ∀ s ∈ Set.Icc α β, ∀ r ∈ Set.Icc r₀ (g s), (r, s) ∈ U)
    (hf_c : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) U)
    (hdf_c : ContinuousOn (fun p : ℝ × ℝ => df p.1 p.2) U)
    (hder : ∀ p ∈ U, HasDerivAt (fun s => f p.1 s) (df p.1 p.2) p.2)
    (hθ_int : θ ∈ Set.Ioo α β) :
    HasDerivAt (fun s => ∫ r in r₀..g s, f r s)
      (f (g θ) θ * deriv g θ + ∫ r in r₀..g θ, df r θ) θ := by
  -- Choose a compact neighborhood `[r₀ - δ, g θ + δ] × [θ - δ, θ + δ] ⊆ U`
  have hK : IsCompact (Set.Icc r₀ (g θ) ×ˢ ({θ} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
  have hKU : Set.Icc r₀ (g θ) ×ˢ ({θ} : Set ℝ) ⊆ U := fun p hp => by
    rw [show p = (p.1, θ) from Prod.ext rfl hp.2]; exact hsub θ hθ p.1 hp.1
  obtain ⟨δ₀, hδ₀, hthick⟩ := hK.exists_thickening_subset_open hUo hKU
  set δ := δ₀ / 2
  have hδ : 0 < δ := by positivity
  set R_hi := g θ + δ
  set R_lo := r₀ - δ
  set S_box := Set.Icc R_lo R_hi ×ˢ Set.Icc (θ - δ) (θ + δ)
  have hS_sub : S_box ⊆ U := fun p hp => hthick <| by
    rw [Metric.mem_thickening_iff]
    refine ⟨(max r₀ (min (g θ) p.1), θ), ⟨⟨le_max_left _ _, max_le (hrg θ hθ) (min_le_left _ _)⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq]
      have h1 : |p.1 - max r₀ (min (g θ) p.1)| ≤ δ := by
        rcases le_or_gt p.1 r₀ with hle | hgt
        · rw [max_eq_left (le_trans (min_le_right _ _) hle), abs_of_nonpos (by linarith)]; linarith [hp.1.1]
        · rcases le_or_gt p.1 (g θ) with hle | hgt'
          · rw [min_eq_right hle, max_eq_right hgt.le, sub_self, abs_zero]; exact hδ.le
          · rw [min_eq_left hgt'.le, max_eq_right (hrg θ hθ), abs_of_nonneg (by linarith)]; linarith [hp.1.2]
      dsimp only [δ] at h1 ⊢; linarith
    · rw [Real.dist_eq]
      have h2 : |p.2 - θ| ≤ δ := abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      have hd_eq : δ = δ₀ / 2 := rfl
      linarith [h2, hδ₀, hd_eq]
  have hS_comp : IsCompact S_box := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Mdf, hMdf⟩ := hS_comp.exists_bound_of_continuousOn (hdf_c.mono hS_sub)
  have hMdf_nn : 0 ≤ Mdf := (norm_nonneg _).trans (hMdf (r₀, θ)
    ⟨⟨by dsimp [R_lo]; linarith, by dsimp [R_hi]; linarith [hrg θ hθ]⟩, ⟨by linarith, by linarith⟩⟩)
  -- Split `(∫ r₀..g s, f r s) = (∫ r₀..g θ, f r s) + (∫ g θ..g s, f r s)`
  have hg_d : HasDerivAt g (deriv g θ) θ := (hg.differentiable one_ne_zero θ).hasDerivAt
  have hpart1 : HasDerivAt (fun s => ∫ r in r₀..g θ, f r s) (∫ r in r₀..g θ, df r θ) θ := by
    have hlo : ∀ᶠ s in 𝓝 θ, s ∈ Set.Ioo (θ - δ) (θ + δ) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    simp_rw [intervalIntegral.integral_of_le (hrg θ hθ)]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s r => f r s)
      (F' := fun s r => df r s) (bound := fun _ => Mdf)
      (μ := volume.restrict (Set.Ioc r₀ (g θ))) hlo ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact hlo.mono fun s hs =>
        ((hf_c.mono hS_sub).comp (continuous_id.prodMk continuous_const).continuousOn
          fun r hr => ⟨⟨by dsimp [R_lo]; linarith [hr.1], by dsimp [R_hi]; linarith [hr.2]⟩,
            ⟨hs.1.le, hs.2.le⟩⟩).aestronglyMeasurable
          measurableSet_Icc |>.mono_set Set.Ioc_subset_Icc_self
    · exact ((hf_c.mono hS_sub).comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr => ⟨⟨by dsimp [R_lo]; linarith [hr.1], by dsimp [R_hi]; linarith [hr.2]⟩,
          ⟨by linarith, by linarith⟩⟩
        ).integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
    · exact ((hdf_c.mono hS_sub).comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr => ⟨⟨by dsimp [R_lo]; linarith [hr.1], by dsimp [R_hi]; linarith [hr.2]⟩,
          ⟨by linarith, by linarith⟩⟩).aestronglyMeasurable
        measurableSet_Icc |>.mono_set Set.Ioc_subset_Icc_self
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr s hs =>
        hMdf (r, s) ⟨⟨by dsimp [R_lo]; linarith [hr.1], by dsimp [R_hi]; linarith [hr.2]⟩,
          ⟨hs.1.le, hs.2.le⟩⟩
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr s hs =>
        hder (r, s) (hS_sub ⟨⟨by dsimp [R_lo]; linarith [hr.1], by dsimp [R_hi]; linarith [hr.2]⟩,
          ⟨hs.1.le, hs.2.le⟩⟩)
  have hpart2 : HasDerivAt (fun s => ∫ r in g θ..g s, f r s) (f (g θ) θ * deriv g θ) θ := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hf_cont : ContinuousAt (fun p : ℝ × ℝ => f p.1 p.2) (g θ, θ) :=
      hf_c.continuousAt (hUo.mem_nhds (hS_sub ⟨⟨by dsimp [R_lo]; linarith [hrg θ hθ], by dsimp [R_hi]; linarith⟩,
        ⟨by linarith, by linarith⟩⟩))
    obtain ⟨η, hη, hη_bd⟩ := Metric.continuousAt_iff.mp hf_cont
      (ε / (2 * (|deriv g θ| + 1))) (div_pos hε (by positivity))
    have hg_cont : ContinuousAt g θ := hg.continuous.continuousAt
    have hg_sl : Tendsto (fun t : ℝ => t⁻¹ * (g (θ + t) - g θ)) (𝓝[≠] 0) (𝓝 (deriv g θ)) := by
      simpa [smul_eq_mul, slope_def_field] using (hasDerivAt_iff_tendsto_slope_zero.mp hg_d)
    have h1_ev : ∀ᶠ t in 𝓝[≠] 0, |t| < min δ (η / 2) := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ (half_pos hη)))] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact ht
    have h2_ev : ∀ᶠ t in 𝓝[≠] 0, |g (θ + t) - g θ| < min δ (η / 2) := by
      have hc : ContinuousAt (fun t : ℝ => g (θ + t)) 0 :=
        ContinuousAt.comp (by simpa only [add_zero] using hg_cont) (f := fun t : ℝ => θ + t)
          (continuous_const.add continuous_id).continuousAt
      have hmem := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))).eventually
        (Filter.eventually_of_mem
          (by simpa only [add_zero] using Metric.ball_mem_nhds (g θ) (lt_min hδ (half_pos hη)))
          fun y hy => Metric.mem_ball.mp hy)
      exact hmem.mono fun t ht => by simpa only [Real.dist_eq] using ht
    have h3_ev : ∀ᶠ t in 𝓝[≠] 0, |t⁻¹ * (g (θ + t) - g θ) - deriv g θ| <
        ε / (2 * (|f (g θ) θ| + 1)) :=
      (hg_sl.eventually (Metric.ball_mem_nhds _
        (div_pos hε (mul_pos two_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos))))).mono fun t ht => by
        rw [Real.dist_eq] at ht; exact ht
    have h4_ev : ∀ᶠ t in 𝓝[≠] 0, |t⁻¹ * (g (θ + t) - g θ)| < |deriv g θ| + 1 :=
      (hg_sl.eventually (Metric.ball_mem_nhds (deriv g θ) one_pos)).mono fun t ht => by
        rw [Real.dist_eq] at ht
        linarith [abs_sub_abs_le_abs_sub (t⁻¹ * (g (θ + t) - g θ)) (deriv g θ)]
    refine (h1_ev.and (h2_ev.and (h3_ev.and h4_ev))).mono fun t ⟨ht1, ht2, ht3, ht4⟩ => ?_
    rw [Real.dist_eq, smul_eq_mul, intervalIntegral.integral_same, sub_zero]
    have hrew : t⁻¹ * (∫ r in g θ..g (θ + t), f r (θ + t)) - f (g θ) θ * deriv g θ =
        t⁻¹ * (∫ r in g θ..g (θ + t), (f r (θ + t) - f (g θ) θ)) +
        f (g θ) θ * (t⁻¹ * (g (θ + t) - g θ) - deriv g θ) := by
      have hi_f : IntervalIntegrable (fun r => f r (θ + t)) volume (g θ) (g (θ + t)) :=
        ((hf_c.mono hS_sub).comp (continuous_id.prodMk continuous_const).continuousOn
          fun r hr => by
            have hr_b : |r - g θ| ≤ |g (θ + t) - g θ| := by
              rcases le_total (g θ) (g (θ + t)) with hle | hle
              · rw [Set.uIcc_of_le hle] at hr; rw [abs_of_nonneg (by linarith [hr.1]), abs_of_nonneg (by linarith)]; linarith [hr.2]
              · rw [Set.uIcc_of_ge hle] at hr; rw [abs_of_nonpos (by linarith [hr.2]), abs_of_nonpos (by linarith)]; linarith [hr.1]
            have htd : |g (θ + t) - g θ| < δ := lt_of_lt_of_le ht2 (min_le_left _ _)
            have htt : |t| < δ := lt_of_lt_of_le ht1 (min_le_left _ _)
            have hrl := abs_le.mp (hr_b.trans htd.le)
            have htl := abs_le.mp htt.le
            exact ⟨⟨by dsimp [R_lo]; linarith [hrg θ hθ], by dsimp [R_hi]; linarith⟩,
              ⟨by linarith, by linarith⟩⟩).intervalIntegrable
      rw [intervalIntegral.integral_sub hi_f intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hrew]
    have hbd_int : |∫ r in g θ..g (θ + t), (f r (θ + t) - f (g θ) θ)| ≤
        (ε / (2 * (|deriv g θ| + 1))) * |g (θ + t) - g θ| := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := g θ) (b := g (θ + t))
        (C := ε / (2 * (|deriv g θ| + 1))) (fun r hr => by
          have hr_mem : r ∈ Set.uIcc (g θ) (g (θ + t)) := Set.uIoc_subset_uIcc hr
          have hr_d : |r - g θ| < η / 2 := by
            have hle : |r - g θ| ≤ |g (θ + t) - g θ| := by
              rcases le_total (g θ) (g (θ + t)) with h | h
              · rw [Set.uIcc_of_le h] at hr_mem; rw [abs_of_nonneg (by linarith [hr_mem.1]), abs_of_nonneg (by linarith)]; linarith [hr_mem.2]
              · rw [Set.uIcc_of_ge h] at hr_mem; rw [abs_of_nonpos (by linarith [hr_mem.2]), abs_of_nonpos (by linarith)]; linarith [hr_mem.1]
            exact lt_of_le_of_lt hle (lt_of_lt_of_le ht2 (min_le_right _ _))
          have htd : |t| < η / 2 := lt_of_lt_of_le ht1 (min_le_right _ _)
          have hdist : dist (r, θ + t) (g θ, θ) < η := by
            rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
            exact ⟨by linarith, by simpa using (by linarith : |t| < η)⟩
          rw [Real.norm_eq_abs]
          simpa [Real.dist_eq] using (hη_bd hdist).le)
      simpa [Real.norm_eq_abs] using this
    have hE1 : |t⁻¹ * (∫ r in g θ..g (θ + t), (f r (θ + t) - f (g θ) θ))| < ε / 2 := by
      rw [abs_mul, abs_inv]
      calc |t|⁻¹ * |∫ r in g θ..g (θ + t), (f r (θ + t) - f (g θ) θ)|
          ≤ |t|⁻¹ * ((ε / (2 * (|deriv g θ| + 1))) * |g (θ + t) - g θ|) :=
            mul_le_mul_of_nonneg_left hbd_int (inv_nonneg.mpr (abs_nonneg t))
        _ = (ε / (2 * (|deriv g θ| + 1))) * |t⁻¹ * (g (θ + t) - g θ)| := by rw [abs_mul, abs_inv]; ring
        _ < (ε / (2 * (|deriv g θ| + 1))) * (|deriv g θ| + 1) :=
            mul_lt_mul_of_pos_left ht4 (div_pos hε (by positivity))
        _ = ε / 2 := by field_simp [(by positivity : (|deriv g θ| + 1 : ℝ) ≠ 0)]
    have hE2 : |f (g θ) θ * (t⁻¹ * (g (θ + t) - g θ) - deriv g θ)| < ε / 2 := by
      rw [abs_mul]
      calc |f (g θ) θ| * |t⁻¹ * (g (θ + t) - g θ) - deriv g θ|
          ≤ (|f (g θ) θ| + 1) * |t⁻¹ * (g (θ + t) - g θ) - deriv g θ| := by nlinarith [abs_nonneg (t⁻¹ * (g (θ + t) - g θ) - deriv g θ)]
        _ < (|f (g θ) θ| + 1) * (ε / (2 * (|f (g θ) θ| + 1))) :=
            mul_lt_mul_of_pos_left ht3 (by positivity)
        _ = ε / 2 := by field_simp [(by positivity : (|f (g θ) θ| + 1 : ℝ) ≠ 0)]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hsum := hpart1.add hpart2
  refine (hsum.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  have hlo : ∀ᶠ s in 𝓝 θ, s ∈ Set.Ioo (θ - δ) (θ + δ) ∩ Set.Ioo α β :=
    Filter.inter_mem (Ioo_mem_nhds (by linarith) (by linarith)) (Ioo_mem_nhds hθ_int.1 hθ_int.2)
  refine hlo.mono fun s ⟨hs1, hs2⟩ => ?_
  have hs_sub : ∀ r ∈ Set.uIcc r₀ (g θ) ∪ Set.uIcc (g θ) (g s), (r, s) ∈ U := by
    intro r hr
    have hgs_lo := hrg s ⟨hs2.1.le, hs2.2.le⟩
    rcases hr with hr | hr
    · rw [Set.uIcc_of_le (hrg θ hθ)] at hr
      exact hS_sub ⟨⟨by dsimp [R_lo]; linarith [hr.1], by dsimp [R_hi]; linarith [hr.2]⟩,
        ⟨hs1.1.le, hs1.2.le⟩⟩
    · exact (by
        rcases le_total (g θ) (g s) with h | h
        · rw [Set.uIcc_of_le h] at hr
          exact hsub s ⟨hs2.1.le, hs2.2.le⟩ r ⟨by linarith [hrg θ hθ, hr.1], hr.2⟩
        · rw [Set.uIcc_of_ge h] at hr
          exact hS_sub ⟨⟨by dsimp [R_lo]; linarith [hgs_lo, hr.1], by dsimp [R_hi]; linarith [hr.2]⟩,
            ⟨hs1.1.le, hs1.2.le⟩⟩)
  have hi1 : IntervalIntegrable (fun r => f r s) volume r₀ (g θ) := by
    have hc : ContinuousOn (fun r => f r s) (Set.uIcc r₀ (g θ)) :=
      fun r hr => ((hf_c.continuousAt (hUo.mem_nhds (hs_sub r (Or.inl hr)))).comp
        (f := fun u : ℝ => (u, s))
        (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
    exact hc.intervalIntegrable
  have hi2 : IntervalIntegrable (fun r => f r s) volume (g θ) (g s) := by
    have hmem : ∀ r ∈ Set.uIcc (g θ) (g s), (r, s) ∈ U := fun r hr => hs_sub r (Or.inr hr)
    have hc : ContinuousOn (fun r => f r s) (Set.uIcc (g θ) (g s)) :=
      fun r hr => ((hf_c.continuousAt (hUo.mem_nhds (hmem r hr))).comp
        (f := fun u : ℝ => (u, s))
        (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
    exact hc.intervalIntegrable
  exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm

/-- Continuity of `θ ↦ ∫ r in r₀..g θ, f r θ` on `[α, β]` when `f` is continuous on an open
    neighborhood `U` of the polar strip. -/
private lemma continuousOn_int_var_upper {r₀ α β : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hrg : ∀ θ ∈ Set.Icc α β, r₀ ≤ g θ) {f : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hUo : IsOpen U)
    (hsub : ∀ s ∈ Set.Icc α β, ∀ r ∈ Set.Icc r₀ (g s), (r, s) ∈ U)
    (hf_c : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) U) :
    ContinuousOn (fun θ => ∫ r in r₀..g θ, f r θ) (Set.Icc α β) := by
  intro θ hθ
  have hgr : r₀ ≤ g θ := hrg θ hθ
  obtain ⟨δ, hδ, hth⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open hUo
    (fun p hp => by rw [show p = (p.1, θ) from Prod.ext rfl hp.2]; exact hsub θ hθ p.1 hp.1)
  have hbox : Set.Icc (r₀ - δ / 2) (g θ + δ / 2) ×ˢ Set.Icc (θ - δ / 2) (θ + δ / 2) ⊆ U :=
    fun p hp => hth <| by
      rw [Metric.mem_thickening_iff]
      refine ⟨(max r₀ (min (g θ) p.1), θ), ⟨⟨le_max_left _ _, max_le hgr (min_le_left _ _)⟩, rfl⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      constructor
      · rcases le_or_gt p.1 r₀ with hle | hgt
        · rw [max_eq_left (le_trans (min_le_right _ _) hle), abs_of_nonpos (by linarith)]; linarith [hp.1.1]
        · rcases le_or_gt p.1 (g θ) with hle | hgt'
          · rw [min_eq_right hle, max_eq_right hgt.le, sub_self, abs_zero]; linarith
          · rw [min_eq_left hgt'.le, max_eq_right hgr, abs_of_nonneg (by linarith)]; linarith [hp.1.2]
      · have h2 : |p.2 - θ| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
        linarith [h2, hδ]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hf_c.mono hbox)
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hc1 : ContinuousOn (fun s => ∫ r in r₀..g θ, f r s) (Set.Icc (θ - δ / 2) (θ + δ / 2)) := by
    intro s hs
    have hcont_at : ContinuousWithinAt (fun s => ∫ r in Set.Ioc r₀ (g θ), f r s) (Set.Icc (θ - δ / 2) (θ + δ / 2)) s := by
      refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ => M) ?_ ?_ ?_ ?_
      · exact Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
          (((hf_c.mono hbox).comp (continuous_id.prodMk continuous_const).continuousOn
            fun r hr => ⟨⟨by dsimp only [id]; linarith [hr.1], by dsimp only [id]; linarith [hr.2]⟩, ht⟩).aestronglyMeasurable
            measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
      · exact Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
          (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
            hM (r, t) ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, ht⟩
      · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      · exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
          (hf_c.mono hbox).comp (continuous_const.prodMk continuous_id).continuousOn
            (fun t ht => ⟨⟨by dsimp only [id]; linarith [hr.1], by dsimp only [id]; linarith [hr.2]⟩, ht⟩) s hs
    simpa only [intervalIntegral.integral_of_le hgr] using hcont_at
  obtain ⟨η₁, hη₁, hη₁_bd⟩ := Metric.continuousWithinAt_iff.mp
    (hc1 θ ⟨by linarith, by linarith⟩) (ε / 2) (half_pos hε)
  obtain ⟨η₂, hη₂, hη₂_bd⟩ := Metric.continuousAt_iff.mp hg.continuousAt
    (min (δ / 2) (ε / (2 * (|M| + 1))))
    (lt_min (half_pos hδ) (div_pos hε (mul_pos two_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos))))
  refine ⟨min (δ / 2) (min η₁ η₂), lt_min (half_pos hδ) (lt_min hη₁ hη₂), fun s hs hds => ?_⟩
  have hs_box : s ∈ Set.Icc (θ - δ / 2) (θ + δ / 2) := by
    rw [Real.dist_eq] at hds; have := abs_le.mp (hds.le.trans (min_le_left _ _)); exact ⟨by linarith, by linarith⟩
  have hgs_bd : |g s - g θ| < min (δ / 2) (ε / (2 * (|M| + 1))) := by
    simpa [Real.dist_eq] using hη₂_bd (lt_of_lt_of_le hds (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hgs_lo : r₀ ≤ g s := hrg s hs
  have hi1 : IntervalIntegrable (fun r => f r s) volume r₀ (g θ) :=
    ((hf_c.mono hbox).comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr => ⟨⟨by dsimp only [id]; linarith [hr.1], by dsimp only [id]; linarith [hr.2]⟩, hs_box⟩).intervalIntegrable_of_Icc hgr
  have hi2 : IntervalIntegrable (fun r => f r s) volume (g θ) (g s) :=
    ((hf_c.mono hbox).comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr => by
        have hb := abs_le.mp (lt_of_lt_of_le hgs_bd (min_le_left _ _)).le
        rcases le_total (g θ) (g s) with h | h
        · rw [Set.uIcc_of_le h] at hr; exact ⟨⟨by dsimp only [id]; linarith [hr.1], by dsimp only [id]; linarith [hr.2]⟩, hs_box⟩
        · rw [Set.uIcc_of_ge h] at hr; exact ⟨⟨by dsimp only [id]; linarith [hr.1, hgs_lo], by dsimp only [id]; linarith [hr.2]⟩, hs_box⟩).intervalIntegrable
  have hsp : (∫ r in r₀..g s, f r s) - (∫ r in r₀..g θ, f r θ) =
      ((∫ r in r₀..g θ, f r s) - (∫ r in r₀..g θ, f r θ)) + ∫ r in g θ..g s, f r s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]; ring
  rw [Real.dist_eq, hsp]
  have hE1 : |(∫ r in r₀..g θ, f r s) - (∫ r in r₀..g θ, f r θ)| < ε / 2 := by
    simpa [Real.dist_eq] using hη₁_bd hs_box (lt_of_lt_of_le hds (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hE2 : |∫ r in g θ..g s, f r s| < ε / 2 := by
    have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (a := g θ) (b := g s) (C := M)
      fun r hr => by
        have hr_m := Set.uIoc_subset_uIcc hr
        have hb := abs_le.mp (lt_of_lt_of_le hgs_bd (min_le_left _ _)).le
        rcases le_total (g θ) (g s) with h | h
        · rw [Set.uIcc_of_le h] at hr_m; exact hM (r, s) ⟨⟨by linarith [hr_m.1], by linarith [hr_m.2]⟩, hs_box⟩
        · rw [Set.uIcc_of_ge h] at hr_m; exact hM (r, s) ⟨⟨by linarith [hr_m.1], by linarith [hr_m.2]⟩, hs_box⟩
    rw [Real.norm_eq_abs] at hnb
    calc _ ≤ M * |g s - g θ| := hnb
      _ ≤ (|M| + 1) * |g s - g θ| := mul_le_mul_of_nonneg_right (by linarith [le_abs_self M]) (abs_nonneg _)
      _ < (|M| + 1) * (ε / (2 * (|M| + 1))) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hgs_bd (min_le_right _ _)) (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : (|M| + 1 : ℝ) ≠ 0)]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- General polar-strip Green's theorem on `{z₀ + r e^{iθ} : θ ∈ [α, β], r₀ ≤ r ≤ g θ}`. -/
theorem polar_strip_green {z₀ : ℂ} {r₀ α β : ℝ} (_hr₀ : 0 ≤ r₀) (hαβ : α ≤ β)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hrg : ∀ θ ∈ Set.Icc α β, r₀ ≤ g θ)
    {ωx ωy : ℂ → ℝ} {V : Set ℂ} (hVo : IsOpen V)
    (hVsub : ∀ θ ∈ Set.Icc α β, ∀ r ∈ Set.Icc r₀ (g θ),
      z₀ + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ V)
    (hωx : ∀ z ∈ V, ContDiffAt ℝ sm ωx z)
    (hωy : ∀ z ∈ V, ContDiffAt ℝ sm ωy z) :
    let Φ : ℝ → ℝ → ℂ := fun r θ => z₀ + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    let ωr : ℝ → ℝ → ℝ := fun r θ => Real.cos θ * ωx (Φ r θ) + Real.sin θ * ωy (Φ r θ)
    let ωt : ℝ → ℝ → ℝ := fun r θ => -r * Real.sin θ * ωx (Φ r θ) + r * Real.cos θ * ωy (Φ r θ)
    (∫ θ in α..β, (ωt (g θ) θ + deriv g θ * ωr (g θ) θ)) -
    (∫ θ in α..β, ωt r₀ θ) -
    (∫ r in r₀..g β, ωr r β) +
    (∫ r in r₀..g α, ωr r α) =
    ∫ θ in α..β, ∫ r in r₀..g θ, r * (dx ωy (Φ r θ) - dy ωx (Φ r θ)) := by
  intro Φ ωr ωt
  let U : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => Φ p.1 p.2) ⁻¹' V
  have hΦ_c : Continuous (fun p : ℝ × ℝ => Φ p.1 p.2) := by fun_prop
  have hUo : IsOpen U := hVo.preimage hΦ_c
  have hsub : ∀ s ∈ Set.Icc α β, ∀ r ∈ Set.Icc r₀ (g s), (r, s) ∈ U := hVsub
  have hΦ_r : ∀ r θ : ℝ, HasDerivAt (fun s : ℝ => Φ s θ) (Complex.exp (Complex.I * (θ : ℂ))) r := fun r θ => by
    simpa [Φ] using ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (Complex.exp (Complex.I * (θ : ℂ)))).const_add z₀
  have hΦ_t : ∀ r θ : ℝ, HasDerivAt (fun s : ℝ => Φ r s)
      ((r : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * Complex.I)) θ := fun r θ => by
    have he : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
        (Complex.exp (Complex.I * (θ : ℂ)) * Complex.I) θ := by
      have heq : (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ))) =
          fun s : ℝ => (Real.cos s : ℂ) + (Real.sin s : ℂ) * Complex.I :=
        funext fun s => by rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [heq]
      exact (((Real.hasDerivAt_cos θ).ofReal_comp).add
        (((Real.hasDerivAt_sin θ).ofReal_comp).mul_const Complex.I)).congr_deriv (by
          rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.ofReal_neg]
          linear_combination -(Real.sin θ : ℂ) * Complex.I_mul_I)
    exact (he.const_mul (r : ℂ)).const_add z₀
  have hchain_r : ∀ (f : ℂ → ℝ) (r θ : ℝ), (r, θ) ∈ U → (∀ z ∈ V, ContDiffAt ℝ sm f z) →
      HasDerivAt (fun s => f (Φ s θ)) (Real.cos θ * dx f (Φ r θ) + Real.sin θ * dy f (Φ r θ)) r :=
    fun f r θ hm hf => by
      have hd := (hf _ hm).differentiableAt smTop_ne_zero
      refine (HasFDerivAt.comp_hasDerivAt r hd.hasFDerivAt (hΦ_r r θ)).congr_deriv ?_
      have he : Complex.exp (Complex.I * (θ : ℂ)) = Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
        rw [mul_comm, Complex.exp_mul_I]; apply Complex.ext <;> simp
      rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          ← dx_eq_fderiv hd, ← dy_eq_fderiv hd]
  have hchain_t : ∀ (f : ℂ → ℝ) (r θ : ℝ), (r, θ) ∈ U → (∀ z ∈ V, ContDiffAt ℝ sm f z) →
      HasDerivAt (fun s => f (Φ r s)) (-r * Real.sin θ * dx f (Φ r θ) + r * Real.cos θ * dy f (Φ r θ)) θ :=
    fun f r θ hm hf => by
      have hd := (hf _ hm).differentiableAt smTop_ne_zero
      refine (HasFDerivAt.comp_hasDerivAt θ hd.hasFDerivAt (hΦ_t r θ)).congr_deriv ?_
      have he : (r : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) * Complex.I) =
          (-r * Real.sin θ) • (1 : ℂ) + (r * Real.cos θ) • Complex.I := by
        rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]; apply Complex.ext <;> simp [mul_comm]
      rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          ← dx_eq_fderiv hd, ← dy_eq_fderiv hd]
  let dωt_r : ℝ → ℝ → ℝ := fun r θ =>
    -Real.sin θ * ωx (Φ r θ) + Real.cos θ * ωy (Φ r θ) -
    r * Real.sin θ * (Real.cos θ * dx ωx (Φ r θ) + Real.sin θ * dy ωx (Φ r θ)) +
    r * Real.cos θ * (Real.cos θ * dx ωy (Φ r θ) + Real.sin θ * dy ωy (Φ r θ))
  let dωr_t : ℝ → ℝ → ℝ := fun r θ =>
    -Real.sin θ * ωx (Φ r θ) + Real.cos θ * ωy (Φ r θ) +
    Real.cos θ * (-r * Real.sin θ * dx ωx (Φ r θ) + r * Real.cos θ * dy ωx (Φ r θ)) +
    Real.sin θ * (-r * Real.sin θ * dx ωy (Φ r θ) + r * Real.cos θ * dy ωy (Φ r θ))
  have hdiff_eq : ∀ r θ, dωt_r r θ - dωr_t r θ = r * (dx ωy (Φ r θ) - dy ωx (Φ r θ)) := fun r θ => by
    dsimp [dωt_r, dωr_t]
    linear_combination r * (dx ωy (Φ r θ) - dy ωx (Φ r θ)) * Real.sin_sq_add_cos_sq θ
  have hd_t_r : ∀ p ∈ U, HasDerivAt (fun s => ωt s p.2) (dωt_r p.1 p.2) p.1 := fun p hp => by
    have h1 := ((hasDerivAt_id p.1).neg.mul_const (Real.sin p.2)).mul (hchain_r ωx p.1 p.2 hp hωx)
    have h2 := ((hasDerivAt_id p.1).mul_const (Real.cos p.2)).mul (hchain_r ωy p.1 p.2 hp hωy)
    exact (h1.add h2).congr_deriv (by dsimp [dωt_r]; ring)
  have hd_r_t : ∀ p ∈ U, HasDerivAt (fun s => ωr p.1 s) (dωr_t p.1 p.2) p.2 := fun p hp => by
    have h1 := (Real.hasDerivAt_cos p.2).mul (hchain_t ωx p.1 p.2 hp hωx)
    have h2 := (Real.hasDerivAt_sin p.2).mul (hchain_t ωy p.1 p.2 hp hωy)
    exact (h1.add h2).congr_deriv (by dsimp [dωr_t]; ring)
  have hcont_d : ∀ (f : ℂ → ℝ), (∀ z ∈ V, ContDiffAt ℝ sm f z) →
      ContinuousOn (fun p : ℝ × ℝ => dx f (Φ p.1 p.2)) U ∧
      ContinuousOn (fun p : ℝ × ℝ => dy f (Φ p.1 p.2)) U := fun f hf => by
    constructor <;> intro p hp
    · have hpV : Φ p.1 p.2 ∈ V := hp
      have hcd : ContDiffAt ℝ sm (dx f) (Φ p.1 p.2) := by
        have heq : dx f =ᶠ[𝓝 (Φ p.1 p.2)] fun z => fderiv ℝ f z 1 := by
          filter_upwards [hVo.mem_nhds hpV] with z hz
          exact dx_eq_fderiv ((hf z hz).differentiableAt smTop_ne_zero)
        exact ContDiffAt.congr_of_eventuallyEq
          (((hf _ hpV).fderiv_right (by rw [sm_add_one])).clm_apply contDiffAt_const) heq
      exact (hcd.continuousAt.comp (f := fun q : ℝ × ℝ => Φ q.1 q.2) hΦ_c.continuousAt).continuousWithinAt
    · have hpV : Φ p.1 p.2 ∈ V := hp
      have hcd : ContDiffAt ℝ sm (dy f) (Φ p.1 p.2) := by
        have heq : dy f =ᶠ[𝓝 (Φ p.1 p.2)] fun z => fderiv ℝ f z Complex.I := by
          filter_upwards [hVo.mem_nhds hpV] with z hz
          exact dy_eq_fderiv ((hf z hz).differentiableAt smTop_ne_zero)
        exact ContDiffAt.congr_of_eventuallyEq
          (((hf _ hpV).fderiv_right (by rw [sm_add_one])).clm_apply contDiffAt_const) heq
      exact (hcd.continuousAt.comp (f := fun q : ℝ × ℝ => Φ q.1 q.2) hΦ_c.continuousAt).continuousWithinAt
  have hωx_c : ContinuousOn (fun p : ℝ × ℝ => ωx (Φ p.1 p.2)) U :=
    fun p hp => ((hωx _ hp).continuousAt.comp (f := fun q : ℝ × ℝ => Φ q.1 q.2) hΦ_c.continuousAt).continuousWithinAt
  have hωy_c : ContinuousOn (fun p : ℝ × ℝ => ωy (Φ p.1 p.2)) U :=
    fun p hp => ((hωy _ hp).continuousAt.comp (f := fun q : ℝ × ℝ => Φ q.1 q.2) hΦ_c.continuousAt).continuousWithinAt
  have hωr_c : ContinuousOn (fun p : ℝ × ℝ => ωr p.1 p.2) U :=
    ((Real.continuous_cos.comp continuous_snd).continuousOn.mul hωx_c).add
      ((Real.continuous_sin.comp continuous_snd).continuousOn.mul hωy_c)
  have hωt_c : ContinuousOn (fun p : ℝ × ℝ => ωt p.1 p.2) U :=
    (((continuous_fst.neg.mul (Real.continuous_sin.comp continuous_snd)).continuousOn).mul hωx_c).add
      (((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).continuousOn).mul hωy_c)
  have hdωtr_c : ContinuousOn (fun p : ℝ × ℝ => dωt_r p.1 p.2) U := by
    have ⟨h1, h2⟩ := hcont_d ωx hωx; have ⟨h3, h4⟩ := hcont_d ωy hωy
    have hcs : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.2) U := (Real.continuous_cos.comp continuous_snd).continuousOn
    have hsn : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.2) U := (Real.continuous_sin.comp continuous_snd).continuousOn
    have hr : ContinuousOn (fun p : ℝ × ℝ => p.1) U := continuous_fst.continuousOn
    exact (((hsn.neg.mul hωx_c).add (hcs.mul hωy_c)).sub
      ((hr.mul hsn).mul ((hcs.mul h1).add (hsn.mul h2)))).add
      ((hr.mul hcs).mul ((hcs.mul h3).add (hsn.mul h4)))
  have hdωrt_c : ContinuousOn (fun p : ℝ × ℝ => dωr_t p.1 p.2) U := by
    have ⟨h1, h2⟩ := hcont_d ωx hωx; have ⟨h3, h4⟩ := hcont_d ωy hωy
    have hcs : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.2) U := (Real.continuous_cos.comp continuous_snd).continuousOn
    have hsn : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.2) U := (Real.continuous_sin.comp continuous_snd).continuousOn
    have hr : ContinuousOn (fun p : ℝ × ℝ => p.1) U := continuous_fst.continuousOn
    exact (((hsn.neg.mul hωx_c).add (hcs.mul hωy_c)).add
      (hcs.mul ((hr.neg.mul hsn).mul h1 |>.add ((hr.mul hcs).mul h2)))).add
      (hsn.mul ((hr.neg.mul hsn).mul h3 |>.add ((hr.mul hcs).mul h4)))
  -- Apply FTC to `H θ = ∫ r in r₀..g θ, ωr r θ` on `[α, β]`
  set H : ℝ → ℝ := fun θ => ∫ r in r₀..g θ, ωr r θ
  have hH_cont : ContinuousOn H (Set.Icc α β) :=
    continuousOn_int_var_upper hg.continuous hrg hUo hsub hωr_c
  have hcont_dωrt_int : ContinuousOn (fun θ => ∫ r in r₀..g θ, dωr_t r θ) (Set.Icc α β) :=
    continuousOn_int_var_upper hg.continuous hrg hUo hsub hdωrt_c
  have hH_ftc : H β - H α =
      ∫ θ in α..β, (ωr (g θ) θ * deriv g θ + ∫ r in r₀..g θ, dωr_t r θ) := by
    have hcont_rhs : ContinuousOn (fun θ => ωr (g θ) θ * deriv g θ + ∫ r in r₀..g θ, dωr_t r θ)
        (Set.Icc α β) :=
      ((hωr_c.comp (hg.continuous.prodMk continuous_id).continuousOn
        fun θ hθ => hsub θ hθ (g θ) ⟨hrg θ hθ, le_rfl⟩).mul (hg.continuous_deriv le_rfl).continuousOn).add
      hcont_dωrt_int
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hαβ hH_cont
      (fun θ hθ => hasDerivAt_integral_var_upper ⟨hθ.1.le, hθ.2.le⟩ hg hrg hUo hsub hωr_c hdωrt_c hd_r_t hθ)
      (hcont_rhs.intervalIntegrable_of_Icc hαβ)).symm
  have hFTC_r : ∀ θ ∈ Set.Icc α β,
      ωt (g θ) θ - ωt r₀ θ = ∫ r in r₀..g θ, dωt_r r θ := fun θ hθ =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => ωt r θ)
      (fun r hr => by
        rw [Set.uIcc_of_le (hrg θ hθ)] at hr
        exact hd_t_r (r, θ) (hsub θ hθ r hr))
      ((hdωtr_c.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr => hsub θ hθ r hr).intervalIntegrable_of_Icc (hrg θ hθ))).symm
  have hi_wt_g : IntervalIntegrable (fun θ => ωt (g θ) θ) volume α β :=
    (hωt_c.comp (hg.continuous.prodMk continuous_id).continuousOn
      fun θ hθ => hsub θ hθ (g θ) ⟨hrg θ hθ, le_rfl⟩).intervalIntegrable_of_Icc hαβ
  have hi_wt_0 : IntervalIntegrable (fun θ => ωt r₀ θ) volume α β :=
    (hωt_c.comp (continuous_const.prodMk continuous_id).continuousOn
      fun θ hθ => hsub θ hθ r₀ ⟨le_rfl, hrg θ hθ⟩).intervalIntegrable_of_Icc hαβ
  have hi_g_wr : IntervalIntegrable (fun θ => deriv g θ * ωr (g θ) θ) volume α β :=
    ((hg.continuous_deriv le_rfl).continuousOn.mul
      (hωr_c.comp (hg.continuous.prodMk continuous_id).continuousOn
        fun θ hθ => hsub θ hθ (g θ) ⟨hrg θ hθ, le_rfl⟩)).intervalIntegrable_of_Icc hαβ
  have hi_int_tr : IntervalIntegrable (fun θ => ∫ r in r₀..g θ, dωt_r r θ) volume α β := by
    have : ∀ θ ∈ Set.uIcc α β, (∫ r in r₀..g θ, dωt_r r θ) = ωt (g θ) θ - ωt r₀ θ :=
      fun θ hθ => (hFTC_r θ (by rwa [Set.uIcc_of_le hαβ] at hθ)).symm
    exact (hi_wt_g.sub hi_wt_0).congr (fun θ hθ => (this θ (Set.uIoc_subset_uIcc hθ)).symm)
  have hi_int_rt : IntervalIntegrable (fun θ => ∫ r in r₀..g θ, dωr_t r θ) volume α β :=
    hcont_dωrt_int.intervalIntegrable_of_Icc hαβ
  have hlhs_eq :
      (∫ θ in α..β, (ωt (g θ) θ + deriv g θ * ωr (g θ) θ)) -
      (∫ θ in α..β, ωt r₀ θ) - H β + H α =
      (∫ θ in α..β, ∫ r in r₀..g θ, dωt_r r θ) -
      (∫ θ in α..β, ∫ r in r₀..g θ, dωr_t r θ) := by
    have h1 := intervalIntegral.integral_add hi_wt_g hi_g_wr
    have h2 := intervalIntegral.integral_sub hi_wt_g hi_wt_0
    have h3 : ∫ θ in α..β, (ωt (g θ) θ - ωt r₀ θ) = ∫ θ in α..β, ∫ r in r₀..g θ, dωt_r r θ :=
      intervalIntegral.integral_congr fun θ hθ => hFTC_r θ (by rwa [Set.uIcc_of_le hαβ] at hθ)
    have h4 : ∫ θ in α..β, (ωr (g θ) θ * deriv g θ + ∫ r in r₀..g θ, dωr_t r θ) =
        (∫ θ in α..β, deriv g θ * ωr (g θ) θ) + ∫ θ in α..β, ∫ r in r₀..g θ, dωr_t r θ := by
      rw [show (fun θ => ωr (g θ) θ * deriv g θ + ∫ r in r₀..g θ, dωr_t r θ) =
        fun θ => deriv g θ * ωr (g θ) θ + ∫ r in r₀..g θ, dωr_t r θ from funext fun θ => by ring]
      exact intervalIntegral.integral_add hi_g_wr hi_int_rt
    linarith [hH_ftc]
  rw [show (∫ r in r₀..g β, ωr r β) = H β from rfl, show (∫ r in r₀..g α, ωr r α) = H α from rfl,
      hlhs_eq, ← intervalIntegral.integral_sub hi_int_tr hi_int_rt]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le hαβ] at hθ
  have h1 : IntervalIntegrable (fun r => dωt_r r θ) volume r₀ (g θ) :=
    (hdωtr_c.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr => hsub θ hθ r hr).intervalIntegrable_of_Icc (hrg θ hθ)
  have h2 : IntervalIntegrable (fun r => dωr_t r θ) volume r₀ (g θ) :=
    (hdωrt_c.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr => hsub θ hθ r hr).intervalIntegrable_of_Icc (hrg θ hθ)
  rw [← intervalIntegral.integral_sub h1 h2]
  exact intervalIntegral.integral_congr fun r _ => hdiff_eq r θ

end GeoMV1
