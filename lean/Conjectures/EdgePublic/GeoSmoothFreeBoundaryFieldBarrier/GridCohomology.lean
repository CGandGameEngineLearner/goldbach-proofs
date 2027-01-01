import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs

open MeasureTheory Filter Topology BigOperators

namespace GeoFreeBdy
namespace GridCohom

/-- Harmonic angle 1-form `η = d arg(z - p) = (-(y-y₀) dx + (x-x₀) dy) / ‖z - p‖²`. -/
noncomputable def etaX (p z : ℂ) : ℝ := -(z.im - p.im) / ‖z - p‖ ^ 2
noncomputable def etaY (p z : ℂ) : ℝ := (z.re - p.re) / ‖z - p‖ ^ 2

lemma eta_contDiffAt {p z : ℂ} (hne : z ≠ p) :
    ContDiffAt ℝ smTop (etaX p) z ∧ ContDiffAt ℝ smTop (etaY p) z := by
  have hns : ‖z - p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hsq : ContDiff ℝ smTop (fun w : ℂ => (w.re - p.re) ^ 2 + (w.im - p.im) ^ 2) :=
    ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
      ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)
  have hsq_eq : (fun w : ℂ => ‖w - p‖ ^ 2) = fun w => (w.re - p.re) ^ 2 + (w.im - p.im) ^ 2 := by
    ext w; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hden : ContDiffAt ℝ smTop (fun w : ℂ => ‖w - p‖ ^ 2) z := by
    rw [hsq_eq]; exact hsq.contDiffAt
  exact ⟨(Complex.imCLM.contDiff.sub contDiff_const).neg.contDiffAt.div hden hns,
    (Complex.reCLM.contDiff.sub contDiff_const).contDiffAt.div hden hns⟩

lemma eta_closed {p z : ℂ} (hne : z ≠ p) :
    dy (etaX p) z = dx (etaY p) z := by
  set x := z.re - p.re; set y := z.im - p.im
  have hr2 : x ^ 2 + y ^ 2 ≠ 0 := by
    intro h0
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact hne (Complex.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy))
  have hdy : HasDerivAt (fun t : ℝ => -(y + t) / (x ^ 2 + (y + t) ^ 2))
      ((-1 * (x ^ 2 + y ^ 2) - (-y) * (2 * y)) / (x ^ 2 + y ^ 2) ^ 2) 0 := by
    have hnum : HasDerivAt (fun t : ℝ => -(y + t)) (-1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add y).neg).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ => x ^ 2 + (y + t) ^ 2) (2 * y) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add y).pow 2).const_add (x ^ 2)).congr_deriv (by simp only [id]; ring)
    have hd := hnum.div hden (by simpa [add_zero] using hr2)
    exact hd.congr_deriv (by simp only [add_zero])
  have hdx : HasDerivAt (fun t : ℝ => (x + t) / ((x + t) ^ 2 + y ^ 2))
      ((1 * (x ^ 2 + y ^ 2) - x * (2 * x)) / (x ^ 2 + y ^ 2) ^ 2) 0 := by
    have hnum : HasDerivAt (fun t : ℝ => x + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add x
    have hden : HasDerivAt (fun t : ℝ => (x + t) ^ 2 + y ^ 2) (2 * x) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add x).pow 2).add_const (y ^ 2)).congr_deriv (by simp only [id]; ring)
    have hd := hnum.div hden (by simpa [add_zero] using hr2)
    exact hd.congr_deriv (by simp only [add_zero])
  have heq1 : (fun t : ℝ => etaX p (z + Complex.I * (t : ℂ))) =
      fun t : ℝ => -(y + t) / (x ^ 2 + (y + t) ^ 2) := by
    ext t; unfold etaX; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, x, y]
    ring_nf
  have heq2 : (fun t : ℝ => etaY p (z + (t : ℂ))) =
      fun t : ℝ => (x + t) / ((x + t) ^ 2 + y ^ 2) := by
    ext t; unfold etaY; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, x, y]
    ring_nf
  show deriv (fun t : ℝ => etaX p (z + Complex.I * (t : ℂ))) 0 =
    deriv (fun t : ℝ => etaY p (z + (t : ℂ))) 0
  rw [heq1, heq2, hdy.deriv, hdx.deriv]; ring

/-- Oriented line integral of `(ω₁, ω₂)` along a grid horizontal edge `(a, b) → (a+1, b)` of step `h`. -/
noncomputable def intH (ω₁ : ℂ → ℝ) (h : ℝ) (e : ℤ × ℤ) : ℝ :=
  ∫ t in ((e.1 : ℝ) * h)..(((e.1 + 1 : ℤ) : ℝ) * h), ω₁ ⟨t, (e.2 : ℝ) * h⟩

/-- Oriented line integral of `(ω₁, ω₂)` along a grid vertical edge `(a, b) → (a, b+1)` of step `h`. -/
noncomputable def intV (ω₂ : ℂ → ℝ) (h : ℝ) (e : ℤ × ℤ) : ℝ :=
  ∫ t in ((e.2 : ℝ) * h)..(((e.2 + 1 : ℤ) : ℝ) * h), ω₂ ⟨(e.1 : ℝ) * h, t⟩

/-- Counterclockwise circulation of `(ω₁, ω₂)` around grid square `Q_{a,b} = [ah,(a+1)h] × [bh,(b+1)h]`. -/
noncomputable def circSq (ω₁ ω₂ : ℂ → ℝ) (h : ℝ) (q : ℤ × ℤ) : ℝ :=
  intH ω₁ h q + intV ω₂ h (q.1 + 1, q.2) - intH ω₁ h (q.1, q.2 + 1) - intV ω₂ h q

/-- Closed square `Q_{a,b}` of side `h`. -/
def gridSq (h : ℝ) (q : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | (q.1 : ℝ) * h ≤ z.re ∧ z.re ≤ ((q.1 + 1 : ℤ) : ℝ) * h ∧
           (q.2 : ℝ) * h ≤ z.im ∧ z.im ≤ ((q.2 + 1 : ℤ) : ℝ) * h}

/-- Elementary rectangle Green's theorem: `∮_{∂R} ω = 0` when `ω` is `C¹` and `dy ω₁ = dx ω₂` on `R`. -/
lemma rect_circ_zero {ω₁ ω₂ : ℂ → ℝ} {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (h1 : ContDiffOn ℝ 1 ω₁ {z | x₁ ≤ z.re ∧ z.re ≤ x₂ ∧ y₁ ≤ z.im ∧ z.im ≤ y₂})
    (h2 : ContDiffOn ℝ 1 ω₂ {z | x₁ ≤ z.re ∧ z.re ≤ x₂ ∧ y₁ ≤ z.im ∧ z.im ≤ y₂})
    (hopen : ∃ U : Set ℂ, IsOpen U ∧ {z | x₁ ≤ z.re ∧ z.re ≤ x₂ ∧ y₁ ≤ z.im ∧ z.im ≤ y₂} ⊆ U ∧
      ContDiffOn ℝ 1 ω₁ U ∧ ContDiffOn ℝ 1 ω₂ U ∧ ∀ z ∈ U, dy ω₁ z = dx ω₂ z) :
    (∫ x in x₁..x₂, ω₁ ⟨x, y₁⟩) + (∫ y in y₁..y₂, ω₂ ⟨x₂, y⟩) -
    (∫ x in x₁..x₂, ω₁ ⟨x, y₂⟩) - (∫ y in y₁..y₂, ω₂ ⟨x₁, y⟩) = 0 := by
  obtain ⟨U, hUo, hsub, hU1, hU2, hcl⟩ := hopen
  have h1c : ContinuousOn (fun p : ℝ × ℝ => ω₁ ⟨p.1, p.2⟩) (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) :=
    h1.continuousOn.comp (Complex.equivRealProdCLM.symm.continuous.continuousOn)
      fun p hp => ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  have h2c : ContinuousOn (fun p : ℝ × ℝ => ω₂ ⟨p.1, p.2⟩) (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) :=
    h2.continuousOn.comp (Complex.equivRealProdCLM.symm.continuous.continuousOn)
      fun p hp => ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  have hd1c : ContinuousOn (fun p : ℝ × ℝ => dy ω₁ ⟨p.1, p.2⟩) (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) := by
    have heq : ∀ p ∈ Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂,
        dy ω₁ ⟨p.1, p.2⟩ = fderiv ℝ ω₁ ⟨p.1, p.2⟩ Complex.I := fun p hp =>
      dy_eq_fderiv ((hU1.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds (hsub ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩)))
    have hfc : ContinuousOn (fun z => fderiv ℝ ω₁ z Complex.I) U :=
      ((hU1.continuousOn_fderiv_of_isOpen hUo le_rfl).clm_apply continuousOn_const)
    exact (hfc.comp Complex.equivRealProdCLM.symm.continuous.continuousOn
      (fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) =>
        hsub ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩)).congr heq
  have hd2c : ContinuousOn (fun p : ℝ × ℝ => dx ω₂ ⟨p.1, p.2⟩) (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) := by
    have heq : ∀ p ∈ Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂,
        dx ω₂ ⟨p.1, p.2⟩ = fderiv ℝ ω₂ ⟨p.1, p.2⟩ 1 := fun p hp =>
      dx_eq_fderiv ((hU2.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds (hsub ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩)))
    have hfc : ContinuousOn (fun z => fderiv ℝ ω₂ z 1) U :=
      ((hU2.continuousOn_fderiv_of_isOpen hUo le_rfl).clm_apply continuousOn_const)
    exact (hfc.comp Complex.equivRealProdCLM.symm.continuous.continuousOn
      (fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) =>
        hsub ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩)).congr heq
  have hF1 : (∫ x in x₁..x₂, ω₁ ⟨x, y₂⟩) - (∫ x in x₁..x₂, ω₁ ⟨x, y₁⟩) =
      ∫ x in x₁..x₂, ∫ y in y₁..y₂, dy ω₁ ⟨x, y⟩ := by
    have hi2 : IntervalIntegrable (fun x : ℝ => ω₁ ⟨x, y₂⟩) volume x₁ x₂ :=
      (h1c.comp (continuousOn_id.prodMk continuousOn_const) fun x hx' => ⟨hx', ⟨hy, le_rfl⟩⟩).intervalIntegrable_of_Icc hx
    have hi1 : IntervalIntegrable (fun x : ℝ => ω₁ ⟨x, y₁⟩) volume x₁ x₂ :=
      (h1c.comp (continuousOn_id.prodMk continuousOn_const) fun x hx' => ⟨hx', ⟨le_rfl, hy⟩⟩).intervalIntegrable_of_Icc hx
    rw [← intervalIntegral.integral_sub hi2 hi1]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx' => ?_)
    have hxm : x ∈ Set.Icc x₁ x₂ := Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hx] at hx')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => ω₁ ⟨x, y⟩) (f' := fun y => dy ω₁ ⟨x, y⟩)
      (fun y hym => by
        rw [Set.uIcc_of_le hy] at hym
        have hd := ((hU1.differentiableOn one_ne_zero).differentiableAt
          (hUo.mem_nhds (show (⟨x, y⟩ : ℂ) ∈ U from hsub ⟨hxm.1, hxm.2, hym.1, hym.2⟩))).hasFDerivAt
        have hline : HasDerivAt (fun t : ℝ => (⟨x, t⟩ : ℂ)) Complex.I y := by
          have := (hasDerivAt_const y (x : ℂ)).add ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I)
          refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by apply Complex.ext <;> simp)).congr_deriv (by simp [Complex.ofRealCLM_apply])
        have hc := hd.comp_hasDerivAt y hline
        rw [← dy_eq_fderiv ((hU1.differentiableOn one_ne_zero).differentiableAt
          (hUo.mem_nhds (show (⟨x, y⟩ : ℂ) ∈ U from hsub ⟨hxm.1, hxm.2, hym.1, hym.2⟩)))] at hc
        exact hc)
      ((hd1c.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hym => ⟨hxm, hym⟩ : Set.MapsTo (fun y => (x, y)) (Set.Icc y₁ y₂) (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂))).intervalIntegrable_of_Icc hy)
    exact hftc.symm
  have hF2 : (∫ y in y₁..y₂, ω₂ ⟨x₂, y⟩) - (∫ y in y₁..y₂, ω₂ ⟨x₁, y⟩) =
      ∫ y in y₁..y₂, ∫ x in x₁..x₂, dx ω₂ ⟨x, y⟩ := by
    have hi2 : IntervalIntegrable (fun y : ℝ => ω₂ ⟨x₂, y⟩) volume y₁ y₂ :=
      (h2c.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hym => ⟨⟨hx, le_rfl⟩, hym⟩ : Set.MapsTo (fun y => (x₂, y)) (Set.Icc y₁ y₂) (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂))).intervalIntegrable_of_Icc hy
    have hi1 : IntervalIntegrable (fun y : ℝ => ω₂ ⟨x₁, y⟩) volume y₁ y₂ :=
      (h2c.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hym => ⟨⟨le_rfl, hx⟩, hym⟩ : Set.MapsTo (fun y => (x₁, y)) (Set.Icc y₁ y₂) (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂))).intervalIntegrable_of_Icc hy
    rw [← intervalIntegral.integral_sub hi2 hi1]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hym => ?_)
    have hym' : y ∈ Set.Icc y₁ y₂ := Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hy] at hym)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => ω₂ ⟨x, y⟩) (f' := fun x => dx ω₂ ⟨x, y⟩)
      (fun x hxm => by
        rw [Set.uIcc_of_le hx] at hxm
        have hd := ((hU2.differentiableOn one_ne_zero).differentiableAt
          (hUo.mem_nhds (show (⟨x, y⟩ : ℂ) ∈ U from hsub ⟨hxm.1, hxm.2, hym'.1, hym'.2⟩))).hasFDerivAt
        have hline : HasDerivAt (fun t : ℝ => (⟨t, y⟩ : ℂ)) 1 x := by
          have := (Complex.ofRealCLM.hasDerivAt (x := x)).add (hasDerivAt_const x ((y : ℂ) * Complex.I))
          refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by apply Complex.ext <;> simp)).congr_deriv (by simp [Complex.ofRealCLM_apply])
        have hc := hd.comp_hasDerivAt x hline
        rw [← dx_eq_fderiv ((hU2.differentiableOn one_ne_zero).differentiableAt
          (hUo.mem_nhds (show (⟨x, y⟩ : ℂ) ∈ U from hsub ⟨hxm.1, hxm.2, hym'.1, hym'.2⟩)))] at hc
        exact hc)
      ((hd2c.comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hxm => ⟨hxm, hym'⟩ : Set.MapsTo (fun x => (x, y)) (Set.Icc x₁ x₂) (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂))).intervalIntegrable_of_Icc hx)
    exact hftc.symm
  have hswap : ∫ x in x₁..x₂, ∫ y in y₁..y₂, dy ω₁ ⟨x, y⟩ =
      ∫ y in y₁..y₂, ∫ x in x₁..x₂, dx ω₂ ⟨x, y⟩ := by
    have hEq : ∫ x in x₁..x₂, ∫ y in y₁..y₂, dy ω₁ ⟨x, y⟩ =
        ∫ x in x₁..x₂, ∫ y in y₁..y₂, dx ω₂ ⟨x, y⟩ :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx' => by
        have hxm : x ∈ Set.Icc x₁ x₂ := Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hx] at hx')
        exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy' => by
          have hym : y ∈ Set.Icc y₁ y₂ := Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hy] at hy')
          exact hcl ⟨x, y⟩ (hsub ⟨hxm.1, hxm.2, hym.1, hym.2⟩)))
    rw [hEq]
    simp only [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hy]
    have hint : Integrable (fun p : ℝ × ℝ => dx ω₂ ⟨p.1, p.2⟩)
        ((volume.restrict (Set.Ioc x₁ x₂)).prod (volume.restrict (Set.Ioc y₁ y₂))) := by
      rw [Measure.prod_restrict]
      exact (hd2c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    exact integral_integral_swap hint
  linarith [hF1, hF2, hswap]

/-- Circulation of `eta p` around any rectangle centered at `p` is `2π`. -/
lemma eta_rect_circ_eq_two_pi {p : ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx1 : x₁ < p.re) (hx2 : p.re < x₂) (hy1 : y₁ < p.im) (hy2 : p.im < y₂) :
    (∫ x in x₁..x₂, etaX p ⟨x, y₁⟩) + (∫ y in y₁..y₂, etaY p ⟨x₂, y⟩) -
    (∫ x in x₁..x₂, etaX p ⟨x, y₂⟩) - (∫ y in y₁..y₂, etaY p ⟨x₁, y⟩) = 2 * Real.pi := by
  have hcont_bot : Continuous (fun x : ℝ => etaX p ⟨x, y₁⟩) := by
    have hd_pos : 0 < p.im - y₁ := by linarith
    have hc : Continuous (fun x : ℝ => (x - p.re) ^ 2 + (y₁ - p.im) ^ 2) :=
      ((continuous_id.sub continuous_const).pow 2).add continuous_const
    exact ((continuous_const (y := p.im - y₁)).div hc (fun x => by nlinarith [sq_pos_of_pos hd_pos, sq_nonneg (x - p.re)])).congr
      fun x => by unfold etaX; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hi_bot : ∫ x in x₁..x₂, etaX p ⟨x, y₁⟩ =
      Real.arctan ((x₂ - p.re) / (p.im - y₁)) - Real.arctan ((x₁ - p.re) / (p.im - y₁)) := by
    have hd_pos : 0 < p.im - y₁ := by linarith
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => Real.arctan ((x - p.re) / (p.im - y₁)))
      (f' := fun x => etaX p ⟨x, y₁⟩)
      (fun x _ => by
        have h1 : HasDerivAt (fun x : ℝ => (x - p.re) / (p.im - y₁)) (1 / (p.im - y₁)) x :=
          ((hasDerivAt_id x).sub_const p.re).div_const _
        have h2 := (Real.hasDerivAt_arctan _).comp x h1
        refine h2.congr_deriv ?_; unfold etaX
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hden : 1 + ((x - p.re) / (p.im - y₁)) ^ 2 = ((x - p.re) ^ 2 + (y₁ - p.im) ^ 2) / (p.im - y₁) ^ 2 := by
          field_simp [hd_pos.ne']; ring
        have hr : (x - p.re) ^ 2 + (y₁ - p.im) ^ 2 ≠ 0 := by nlinarith [sq_pos_of_pos hd_pos, sq_nonneg (x - p.re)]
        have hp' : (p.im - y₁) ^ 2 = (y₁ - p.im) ^ 2 := by ring
        simp only [Complex.sub_re, Complex.sub_im, ← sq]
        rw [hden, hp']; field_simp [hd_pos.ne', hr]; ring)
      (hcont_bot.intervalIntegrable x₁ x₂)
  have hcont_top : Continuous (fun x : ℝ => etaX p ⟨x, y₂⟩) := by
    have hd_pos : 0 < y₂ - p.im := by linarith
    have hc : Continuous (fun x : ℝ => (x - p.re) ^ 2 + (y₂ - p.im) ^ 2) :=
      ((continuous_id.sub continuous_const).pow 2).add continuous_const
    exact ((continuous_const (y := p.im - y₂)).div hc (fun x => by nlinarith [sq_pos_of_pos hd_pos, sq_nonneg (x - p.re)])).congr
      fun x => by unfold etaX; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hi_top : ∫ x in x₁..x₂, etaX p ⟨x, y₂⟩ =
      -(Real.arctan ((x₂ - p.re) / (y₂ - p.im)) - Real.arctan ((x₁ - p.re) / (y₂ - p.im))) := by
    have hd_pos : 0 < y₂ - p.im := by linarith
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -Real.arctan ((x - p.re) / (y₂ - p.im)))
      (f' := fun x => etaX p ⟨x, y₂⟩)
      (fun x _ => by
        have h1 : HasDerivAt (fun x : ℝ => (x - p.re) / (y₂ - p.im)) (1 / (y₂ - p.im)) x :=
          ((hasDerivAt_id x).sub_const p.re).div_const _
        have h2 := ((Real.hasDerivAt_arctan _).comp x h1).neg
        refine h2.congr_deriv ?_; unfold etaX
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hden : 1 + ((x - p.re) / (y₂ - p.im)) ^ 2 = ((x - p.re) ^ 2 + (y₂ - p.im) ^ 2) / (y₂ - p.im) ^ 2 := by
          field_simp [hd_pos.ne']; ring
        have hr : (x - p.re) ^ 2 + (y₂ - p.im) ^ 2 ≠ 0 := by nlinarith [sq_pos_of_pos hd_pos, sq_nonneg (x - p.re)]
        simp only [Complex.sub_re, Complex.sub_im, ← sq]
        rw [hden]; field_simp [hd_pos.ne', hr])
      (hcont_top.intervalIntegrable x₁ x₂)
    rw [hftc]; ring
  have hcont_right : Continuous (fun y : ℝ => etaY p ⟨x₂, y⟩) := by
    have hd_pos : 0 < x₂ - p.re := by linarith
    have hc : Continuous (fun y : ℝ => (x₂ - p.re) ^ 2 + (y - p.im) ^ 2) :=
      continuous_const.add ((continuous_id.sub continuous_const).pow 2)
    exact ((continuous_const (y := x₂ - p.re)).div hc (fun y => by nlinarith [sq_pos_of_pos hd_pos, sq_nonneg (y - p.im)])).congr
      fun y => by unfold etaY; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hi_right : ∫ y in y₁..y₂, etaY p ⟨x₂, y⟩ =
      Real.arctan ((y₂ - p.im) / (x₂ - p.re)) - Real.arctan ((y₁ - p.im) / (x₂ - p.re)) := by
    have hd_pos : 0 < x₂ - p.re := by linarith
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => Real.arctan ((y - p.im) / (x₂ - p.re)))
      (f' := fun y => etaY p ⟨x₂, y⟩)
      (fun y _ => by
        have h1 : HasDerivAt (fun y : ℝ => (y - p.im) / (x₂ - p.re)) (1 / (x₂ - p.re)) y :=
          ((hasDerivAt_id y).sub_const p.im).div_const _
        have h2 := (Real.hasDerivAt_arctan _).comp y h1
        refine h2.congr_deriv ?_; unfold etaY
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hden : 1 + ((y - p.im) / (x₂ - p.re)) ^ 2 = ((x₂ - p.re) ^ 2 + (y - p.im) ^ 2) / (x₂ - p.re) ^ 2 := by
          field_simp [hd_pos.ne']
        have hr : (x₂ - p.re) ^ 2 + (y - p.im) ^ 2 ≠ 0 := by nlinarith [sq_pos_of_pos hd_pos, sq_nonneg (y - p.im)]
        simp only [Complex.sub_re, Complex.sub_im, ← sq]
        rw [hden]; field_simp [hd_pos.ne', hr])
      (hcont_right.intervalIntegrable y₁ y₂)
  have hcont_left : Continuous (fun y : ℝ => etaY p ⟨x₁, y⟩) := by
    have hd_pos : 0 < p.re - x₁ := by linarith
    have hc : Continuous (fun y : ℝ => (x₁ - p.re) ^ 2 + (y - p.im) ^ 2) :=
      continuous_const.add ((continuous_id.sub continuous_const).pow 2)
    exact ((continuous_const (y := x₁ - p.re)).div hc (fun y => by nlinarith [sq_pos_of_pos hd_pos, sq_nonneg (y - p.im)])).congr
      fun y => by unfold etaY; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hi_left : ∫ y in y₁..y₂, etaY p ⟨x₁, y⟩ =
      -(Real.arctan ((y₂ - p.im) / (p.re - x₁)) - Real.arctan ((y₁ - p.im) / (p.re - x₁))) := by
    have hd_pos : 0 < p.re - x₁ := by linarith
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => -Real.arctan ((y - p.im) / (p.re - x₁)))
      (f' := fun y => etaY p ⟨x₁, y⟩)
      (fun y _ => by
        have h1 : HasDerivAt (fun y : ℝ => (y - p.im) / (p.re - x₁)) (1 / (p.re - x₁)) y :=
          ((hasDerivAt_id y).sub_const p.im).div_const _
        have h2 := ((Real.hasDerivAt_arctan _).comp y h1).neg
        refine h2.congr_deriv ?_; unfold etaY
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hden : 1 + ((y - p.im) / (p.re - x₁)) ^ 2 = ((x₁ - p.re) ^ 2 + (y - p.im) ^ 2) / (p.re - x₁) ^ 2 := by
          field_simp [hd_pos.ne']; ring
        have hr : (x₁ - p.re) ^ 2 + (y - p.im) ^ 2 ≠ 0 := by nlinarith [sq_pos_of_pos hd_pos, sq_nonneg (y - p.im)]
        have hp' : (p.re - x₁) ^ 2 = (x₁ - p.re) ^ 2 := by ring
        simp only [Complex.sub_re, Complex.sub_im, ← sq]
        rw [hden, hp']; field_simp [hd_pos.ne', hr]; ring)
      (hcont_left.intervalIntegrable y₁ y₂)
    rw [hftc]; ring
  rw [hi_bot, hi_right, hi_top, hi_left]
  -- Pair the four corners using `arctan(u) + arctan(1/u) = π/2` for `u > 0`!
  have hat_inv : ∀ u : ℝ, 0 < u → Real.arctan u + Real.arctan u⁻¹ = Real.pi / 2 := fun u hu => by
    have := Real.arctan_inv_of_pos hu; linarith
  have hc1 := hat_inv ((x₂ - p.re) / (p.im - y₁)) (by exact div_pos (by linarith) (by linarith))
  have hc2 := hat_inv ((x₂ - p.re) / (y₂ - p.im)) (by exact div_pos (by linarith) (by linarith))
  have hc3 := hat_inv ((p.re - x₁) / (p.im - y₁)) (by exact div_pos (by linarith) (by linarith))
  have hc4 := hat_inv ((p.re - x₁) / (y₂ - p.im)) (by exact div_pos (by linarith) (by linarith))
  rw [inv_div] at hc1 hc2 hc3 hc4
  have hn1 : Real.arctan ((x₁ - p.re) / (p.im - y₁)) = -Real.arctan ((p.re - x₁) / (p.im - y₁)) := by
    rw [show (x₁ - p.re) / (p.im - y₁) = -((p.re - x₁) / (p.im - y₁)) by ring, Real.arctan_neg]
  have hn2 : Real.arctan ((x₁ - p.re) / (y₂ - p.im)) = -Real.arctan ((p.re - x₁) / (y₂ - p.im)) := by
    rw [show (x₁ - p.re) / (y₂ - p.im) = -((p.re - x₁) / (y₂ - p.im)) by ring, Real.arctan_neg]
  have hn3 : Real.arctan ((y₁ - p.im) / (x₂ - p.re)) = -Real.arctan ((p.im - y₁) / (x₂ - p.re)) := by
    rw [show (y₁ - p.im) / (x₂ - p.re) = -((p.im - y₁) / (x₂ - p.re)) by ring, Real.arctan_neg]
  have hn4 : Real.arctan ((y₁ - p.im) / (p.re - x₁)) = -Real.arctan ((p.im - y₁) / (p.re - x₁)) := by
    rw [show (y₁ - p.im) / (p.re - x₁) = -((p.im - y₁) / (p.re - x₁)) by ring, Real.arctan_neg]
  linarith

/-- Discrete 2-chain Stokes theorem on a finite lattice 1-cycle `(cH, cV)`. -/
lemma discrete_cycle_eq_sum_circ {cH cV : ℤ × ℤ → ℤ} {R : ℕ}
    (hsuppH : ∀ e, e.1.natAbs > R ∨ e.2.natAbs > R → cH e = 0)
    (hsuppV : ∀ e, e.1.natAbs > R ∨ e.2.natAbs > R → cV e = 0)
    (hclosed : ∀ v : ℤ × ℤ, cH (v.1 - 1, v.2) - cH v + cV (v.1, v.2 - 1) - cV v = 0) :
    ∃ n : ℤ × ℤ → ℤ,
      (∀ q, q.1.natAbs > R + 1 ∨ q.2.natAbs > R + 1 → n q = 0) ∧
      (∀ e, cH e = n e - n (e.1, e.2 - 1)) ∧
      (∀ e, cV e = n (e.1 - 1, e.2) - n e) := by
  let S : Finset ℤ := Finset.Icc (-(R : ℤ) - 1) (R + 1)
  let n : ℤ × ℤ → ℤ := fun q => ∑ j ∈ S.filter (· ≤ q.2), cH (q.1, j)
  have hcol0 : ∀ a : ℤ, ∑ j ∈ S, cH (a, j) = 0 := by
    -- Sum `hclosed` over `v.1 > a`, `v.2 ∈ S` (telescoping in both `x` and `y`!).
    have hsum_row : ∀ a : ℤ, ∑ j ∈ S, (cH (a - 1, j) - cH (a, j)) = 0 := fun a => by
      have h1 : ∑ j ∈ S, (cH (a - 1, j) - cH (a, j)) = ∑ j ∈ S, (cV (a, j) - cV (a, j - 1)) :=
        Finset.sum_congr rfl fun j _ => by linarith [hclosed (a, j)]
      rw [h1]
      have htel : ∀ k : ℕ, ∑ j ∈ Finset.Ico (-(R : ℤ) - 1) (-(R : ℤ) - 1 + k), (cV (a, j) - cV (a, j - 1)) =
          cV (a, -(R : ℤ) - 1 + k - 1) - cV (a, -(R : ℤ) - 1 - 1) := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          have hIco : Finset.Ico (-(R : ℤ) - 1) (-(R : ℤ) - 1 + ((k + 1 : ℕ) : ℤ)) =
              insert (-(R : ℤ) - 1 + (k : ℤ)) (Finset.Ico (-(R : ℤ) - 1) (-(R : ℤ) - 1 + (k : ℤ))) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
          rw [hIco, Finset.sum_insert (by simp), ih]; push_cast; ring
      have hSeq : S = Finset.Ico (-(R : ℤ) - 1) (-(R : ℤ) - 1 + ((2 * R + 3 : ℕ) : ℤ)) := by
        ext j; simp only [S, Finset.mem_Icc, Finset.mem_Ico]; push_cast; omega
      rw [hSeq, htel (2 * R + 3)]
      have htop : cV (a, -(R : ℤ) - 1 + ((2 * R + 3 : ℕ) : ℤ) - 1) = 0 :=
        hsuppV _ (Or.inr (by omega))
      have hbot : cV (a, -(R : ℤ) - 1 - 1) = 0 :=
        hsuppV _ (Or.inr (by omega))
      rw [htop, hbot, sub_self]
    have hstep : ∀ a : ℤ, ∑ j ∈ S, cH (a - 1, j) = ∑ j ∈ S, cH (a, j) := fun a => by
      have := hsum_row a; rw [Finset.sum_sub_distrib] at this; linarith
    intro a
    by_cases hgt : (R : ℤ) < a
    · exact Finset.sum_eq_zero fun j _ => hsuppH _ (Or.inl (by omega))
    · push Not at hgt
      have hind : ∀ k : ℕ, ∑ j ∈ S, cH ((R + 1 : ℤ) - k, j) = 0 := by
        intro k; induction k with
        | zero => simp; exact Finset.sum_eq_zero fun j _ => hsuppH _ (Or.inl (by omega))
        | succ k ih =>
          have hs := hstep ((R + 1 : ℤ) - k)
          rw [show (R + 1 : ℤ) - k - 1 = (R + 1 : ℤ) - (k + 1 : ℕ) by push_cast; ring] at hs
          linarith
      have hfin := hind ((R + 1 - a).toNat)
      rw [show (R + 1 : ℤ) - ((R + 1 - a).toNat : ℤ) = a by omega] at hfin
      exact hfin
  refine ⟨n, ?_, ?_, ?_⟩
  · intro q hq; dsimp [n]
    rcases hq with hx | hy
    · exact Finset.sum_eq_zero fun j _ => hsuppH _ (Or.inl (by omega))
    · by_cases hneg : q.2 < -(R : ℤ) - 1
      · have hempty : S.filter (· ≤ q.2) = ∅ := Finset.filter_eq_empty_iff.mpr fun j hj => by
          have := (Finset.mem_Icc.mp hj).1; omega
        rw [hempty, Finset.sum_empty]
      · have hfull : S.filter (· ≤ q.2) = S := Finset.filter_eq_self.mpr fun j hj => by
          have := (Finset.mem_Icc.mp hj).2; omega
        rw [hfull]; exact hcol0 q.1
  · intro e; dsimp [n]
    by_cases hm : e.2 ∈ S
    · have hsub : S.filter (· ≤ e.2) = insert e.2 (S.filter (· ≤ e.2 - 1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hj, hle⟩ => by by_cases he : j = e.2; exact Or.inl he; exact Or.inr ⟨hj, by omega⟩,
          fun h => h.elim (fun he => he.symm ▸ ⟨hm, le_rfl⟩) (fun ⟨hj, hle⟩ => ⟨hj, by omega⟩)⟩
      have hnm : e.2 ∉ S.filter (· ≤ e.2 - 1) := by simp
      rw [hsub, Finset.sum_insert hnm]; ring
    · have heq : S.filter (· ≤ e.2) = S.filter (· ≤ e.2 - 1) := by
        ext j; simp only [Finset.mem_filter]
        refine ⟨fun ⟨hj, hle⟩ => ⟨hj, ?_⟩, fun ⟨hj, hle⟩ => ⟨hj, by omega⟩⟩
        have hne : j ≠ e.2 := fun h => hm (h ▸ hj); omega
      rw [heq, sub_self]
      have hout : e.2 < -(R : ℤ) - 1 ∨ (R : ℤ) + 1 < e.2 := by
        simp only [S, Finset.mem_Icc] at hm; omega
      exact hsuppH e (Or.inr (by rcases hout with h | h <;> omega))
  · intro e; dsimp [n]
    have hdiff : ∑ j ∈ S.filter (· ≤ e.2), cH (e.1 - 1, j) - ∑ j ∈ S.filter (· ≤ e.2), cH (e.1, j) =
        ∑ j ∈ S.filter (· ≤ e.2), (cV (e.1, j) - cV (e.1, j - 1)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by linarith [hclosed (e.1, j)]
    rw [hdiff]
    by_cases hneg : e.2 < -(R : ℤ) - 1
    · have hempty : S.filter (· ≤ e.2) = ∅ := Finset.filter_eq_empty_iff.mpr fun j hj => by
        have := (Finset.mem_Icc.mp hj).1; omega
      rw [hempty, Finset.sum_empty]; exact hsuppV e (Or.inr (by omega))
    · let b : ℤ := min e.2 (R + 1)
      have hEq : S.filter (· ≤ e.2) = Finset.Ico (-(R : ℤ) - 1) (-(R : ℤ) - 1 + (b - (-(R : ℤ) - 1) + 1).toNat) := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; dsimp [b]; omega
      have htel : ∀ k : ℕ, ∑ j ∈ Finset.Ico (-(R : ℤ) - 1) (-(R : ℤ) - 1 + k), (cV (e.1, j) - cV (e.1, j - 1)) =
          cV (e.1, -(R : ℤ) - 1 + k - 1) - cV (e.1, -(R : ℤ) - 1 - 1) := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          have hIco : Finset.Ico (-(R : ℤ) - 1) (-(R : ℤ) - 1 + ((k + 1 : ℕ) : ℤ)) =
              insert (-(R : ℤ) - 1 + (k : ℤ)) (Finset.Ico (-(R : ℤ) - 1) (-(R : ℤ) - 1 + (k : ℤ))) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
          rw [hIco, Finset.sum_insert (by simp), ih]; push_cast; ring
      rw [hEq, htel]
      have htop_eq : -(R : ℤ) - 1 + ((b - (-(R : ℤ) - 1) + 1).toNat : ℤ) - 1 = b := by dsimp [b]; omega
      have hbot : cV (e.1, -(R : ℤ) - 1 - 1) = 0 := hsuppV _ (Or.inr (by omega))
      rw [htop_eq, hbot, sub_zero]
      by_cases hle : e.2 ≤ R + 1
      · dsimp [b]; rw [min_eq_left hle]
      · dsimp [b]; rw [min_eq_right (le_of_not_ge hle)]
        have h1 : cV (e.1, (R : ℤ) + 1) = 0 := hsuppV (e.1, (R : ℤ) + 1) (Or.inr (by omega))
        have h2 : cV e = 0 := hsuppV e (Or.inr (by omega))
        rw [h1, h2]

/-- Discrete Stokes identity: evaluating a 1-form on a finite lattice cycle equals the weighted sum of square circulations! -/
lemma cycle_integral_eq_sum_circ (ω₁ ω₂ : ℂ → ℝ) (h : ℝ) {cH cV n : ℤ × ℤ → ℤ} {R : ℕ}
    (hn0 : ∀ q, q.1.natAbs > R + 1 ∨ q.2.natAbs > R + 1 → n q = 0)
    (hH : ∀ e, cH e = n e - n (e.1, e.2 - 1))
    (hV : ∀ e, cV e = n (e.1 - 1, e.2) - n e) :
    let B := Finset.Icc (-(R : ℤ) - 2) (R + 2) ×ˢ Finset.Icc (-(R : ℤ) - 2) (R + 2)
    (∑ e ∈ B, (cH e : ℝ) * intH ω₁ h e) + (∑ e ∈ B, (cV e : ℝ) * intV ω₂ h e) =
    ∑ q ∈ B, (n q : ℝ) * circSq ω₁ ω₂ h q := by
  intro B
  have hshift_eq : ∀ (f : ℤ × ℤ → ℝ) (g : ℤ × ℤ → ℤ × ℤ) (g_inv : ℤ × ℤ → ℤ × ℤ),
      (∀ q, g_inv (g q) = q) → (∀ e, g (g_inv e) = e) →
      (∀ q, n q ≠ 0 → g_inv q ∈ B) →
      (∀ e, n (g e) ≠ 0 → g e ∈ B) →
      ∑ e ∈ B, (n (g e) : ℝ) * f e = ∑ q ∈ B, (n q : ℝ) * f (g_inv q) := by
    classical
    intro f g g_inv hleft hright hmap1 hmap2
    have hL2 : ∑ e ∈ B, (n (g e) : ℝ) * f e = ∑ e ∈ B.image g_inv ∪ B, (n (g e) : ℝ) * f e :=
      Finset.sum_subset Finset.subset_union_right fun e _ heB => by
        have h0 : n (g e) = 0 := by
          by_contra hne
          exact heB (by rw [← hleft e]; exact hmap1 (g e) hne)
        simp [h0]
    have hR2 : ∑ q ∈ B, (n q : ℝ) * f (g_inv q) = ∑ q ∈ B.image g ∪ B, (n q : ℝ) * f (g_inv q) :=
      Finset.sum_subset Finset.subset_union_right fun q _ hqB => by
        have h0 : n q = 0 := by
          by_contra hne
          exact hqB (by rw [← hright q]; exact hmap2 (g_inv q) (by rwa [hright q]))
        simp [h0]
    rw [hL2, hR2]
    refine Finset.sum_nbij g ?_ ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_union.mp he with h | h
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
        rw [hright q]; exact Finset.mem_union_right _ hq
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem g h)
    · intro e₁ _ e₂ _ heq; simpa only [hleft] using congrArg g_inv heq
    · intro q hq
      rcases Finset.mem_union.mp hq with h | h
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
        exact ⟨e, Finset.mem_union_right _ he, rfl⟩
      · exact ⟨g_inv q, Finset.mem_union_left _ (Finset.mem_image_of_mem g_inv h), hright q⟩
    · intro e _; simp [hleft]
  have hB_mem : ∀ q : ℤ × ℤ, n q ≠ 0 → q.1.natAbs ≤ R + 1 ∧ q.2.natAbs ≤ R + 1 := fun q hq => by
    by_contra h; rw [not_and_or, not_le, not_le] at h; exact hq (hn0 q h)
  have h1 : ∑ e ∈ B, (cH e : ℝ) * intH ω₁ h e =
      ∑ q ∈ B, (n q : ℝ) * (intH ω₁ h q - intH ω₁ h (q.1, q.2 + 1)) := by
    have hsplit : ∑ e ∈ B, (cH e : ℝ) * intH ω₁ h e =
        (∑ e ∈ B, (n e : ℝ) * intH ω₁ h e) - ∑ e ∈ B, (n (e.1, e.2 - 1) : ℝ) * intH ω₁ h e := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by rw [hH e]; push_cast; ring
    have hshift : ∑ e ∈ B, (n (e.1, e.2 - 1) : ℝ) * intH ω₁ h e =
        ∑ q ∈ B, (n q : ℝ) * intH ω₁ h (q.1, q.2 + 1) :=
      hshift_eq (intH ω₁ h) (fun e => (e.1, e.2 - 1)) (fun q => (q.1, q.2 + 1))
        (fun q => by ext <;> simp) (fun e => by ext <;> simp)
        (fun q hnq => by
          have ⟨h1, h2⟩ := hB_mem q hnq
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
        (fun e hne => by
          have ⟨h1, h2⟩ := hB_mem (e.1, e.2 - 1) hne
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
    rw [hsplit, hshift, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have h2 : ∑ e ∈ B, (cV e : ℝ) * intV ω₂ h e =
      ∑ q ∈ B, (n q : ℝ) * (intV ω₂ h (q.1 + 1, q.2) - intV ω₂ h q) := by
    have hsplit : ∑ e ∈ B, (cV e : ℝ) * intV ω₂ h e =
        (∑ e ∈ B, (n (e.1 - 1, e.2) : ℝ) * intV ω₂ h e) - ∑ e ∈ B, (n e : ℝ) * intV ω₂ h e := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by rw [hV e]; push_cast; ring
    have hshift : ∑ e ∈ B, (n (e.1 - 1, e.2) : ℝ) * intV ω₂ h e =
        ∑ q ∈ B, (n q : ℝ) * intV ω₂ h (q.1 + 1, q.2) :=
      hshift_eq (intV ω₂ h) (fun e => (e.1 - 1, e.2)) (fun q => (q.1 + 1, q.2))
        (fun q => by ext <;> simp) (fun e => by ext <;> simp)
        (fun q hnq => by
          have ⟨h1, h2⟩ := hB_mem q hnq
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
        (fun e hne => by
          have ⟨h1, h2⟩ := hB_mem (e.1 - 1, e.2) hne
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
    rw [hsplit, hshift, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by unfold circSq; ring

/-- `SmoothDom` forces `ℂ \ Ω` to have only finitely many connected components (wait: we only need
    finitely many **bounded** connected components inside `closure Ω` — actually every point of `ℂ \ Ω`
    in a bounded component lies at some distance from `frontier Ω`, wait: `frontier Ω` is compact and
    locally a flat boundary half-ball, so every point of `Ωᶜ` close to `frontier Ω` connects to `frontier Ω`,
    and by compactness only finitely many components of `Ωᶜ` meet `frontier Ω`!). -/
private lemma local_box_conn {g : ℂ → ℝ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : ContDiff ℝ smTop g) (hgz : g z = 0) (hdx_pos : 0 < dx g z) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ Metric.ball z r ∧
      IsConnected (V ∩ {w | 0 ≤ g w}) ∧ (interior (V ∩ {w | 0 ≤ g w})).Nonempty := by
  have hdx_c : Continuous (dx g) := (contDiff_dx hg).continuous
  have hdy_c : Continuous (dy g) := (contDiff_dy hg).continuous
  have hc_pos : 0 < dx g z / 2 := by linarith [hdx_pos]
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (continuous_const (y := dx g z / 2)) hdx_c) z (by show dx g z / 2 < dx g z; linarith [hdx_pos])
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp
    (isOpen_lt hdy_c.abs (continuous_const (y := |dy g z| + 1))) z (by show |dy g z| < |dy g z| + 1; linarith)
  let M : ℝ := |dy g z| + 1
  have hM_pos : 0 < M := by positivity
  let δx : ℝ := min r (min r₁ r₂) / 2
  have hδx : 0 < δx := by dsimp [δx]; positivity
  let δy : ℝ := min (δx / 2) ((dx g z / 2) * (δx / 4) / M)
  have hδy : 0 < δy := by dsimp [δy]; positivity
  have hsub_ball : ∀ x y, |x - z.re| ≤ δx → |y - z.im| ≤ δy → (⟨x, y⟩ : ℂ) ∈ Metric.ball z (min r (min r₁ r₂)) := by
    intro x y hx hy
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖(⟨x, y⟩ : ℂ) - z‖ ≤ |x - z.re| + |y - z.im| := by
      calc ‖(⟨x, y⟩ : ℂ) - z‖ = ‖((x - z.re : ℝ) : ℂ) + ((y - z.im : ℝ) : ℂ) * Complex.I‖ := by
            congr 1; apply Complex.ext <;> simp
        _ ≤ ‖((x - z.re : ℝ) : ℂ)‖ + ‖((y - z.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |x - z.re| + |y - z.im| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hδy_le : δy ≤ δx / 2 := min_le_left _ _
    dsimp [δx] at hδy_le hx; linarith [hy, hδx]
  let V : Set ℂ := {w : ℂ | |w.re - z.re| < δx ∧ |w.im - z.im| < δy}
  have hV_open : IsOpen V :=
    (isOpen_lt (Complex.reCLM.continuous.sub continuous_const).abs continuous_const).inter
      (isOpen_lt (Complex.imCLM.continuous.sub continuous_const).abs continuous_const)
  have hV_sub : V ⊆ Metric.ball z r := fun w hw =>
    Metric.ball_subset_ball (min_le_left _ _) (by
      have := hsub_ball w.re w.im hw.1.le hw.2.le
      rwa [show (⟨w.re, w.im⟩ : ℂ) = w from Complex.eta w] at this)
  have hmono_x : ∀ y, |y - z.im| ≤ δy → ∀ x₁ x₂, z.re - δx ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ z.re + δx →
      (dx g z / 2) * (x₂ - x₁) ≤ g ⟨x₂, y⟩ - g ⟨x₁, y⟩ := by
    intro y hy x₁ x₂ h1 h12 h2
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun t : ℝ => g ⟨t, y⟩) (Set.Icc x₁ x₂) :=
        hg.continuous.comp (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)) |>.continuousOn
      have hder : ∀ t ∈ Set.Ioo x₁ x₂, HasDerivAt (fun s : ℝ => g ⟨s, y⟩) (dx g ⟨t, y⟩) t := fun t _ => by
        have hd := (hg.differentiable smTop_ne_zero ⟨t, y⟩).hasFDerivAt
        have hl : HasDerivAt (fun s : ℝ => (⟨s, y⟩ : ℂ)) 1 t := by
          have := (Complex.ofRealCLM.hasDerivAt (x := t)).add (hasDerivAt_const t ((y : ℂ) * Complex.I))
          refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by apply Complex.ext <;> simp)).congr_deriv (by simp [Complex.ofRealCLM_apply])
        exact (hd.comp_hasDerivAt t hl).congr_deriv (dx_eq_fderiv (hg.differentiable smTop_ne_zero ⟨t, y⟩)).symm
      obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => g ⟨t, y⟩) (fun t => dx g ⟨t, y⟩) hlt hcont hder
      have hc_b : (⟨c, y⟩ : ℂ) ∈ Metric.ball z r₁ :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
          (hsub_ball c y (abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩) hy)
      have hlb : dx g z / 2 ≤ dx g ⟨c, y⟩ := (show dx g z / 2 < dx g ⟨c, y⟩ from hball₁ hc_b).le
      have := (eq_div_iff (by linarith : x₂ - x₁ ≠ 0)).mp heq
      nlinarith
  have hlip_y : ∀ x, |x - z.re| ≤ δx → ∀ y, |y - z.im| ≤ δy →
      |g ⟨x, y⟩ - g ⟨x, z.im⟩| ≤ M * |y - z.im| := by
    intro x hx y hy
    have haux : ∀ y₁ y₂, z.im - δy ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ z.im + δy →
        |g ⟨x, y₂⟩ - g ⟨x, y₁⟩| ≤ M * (y₂ - y₁) := fun y₁ y₂ h1 h12 h2 => by
      rcases eq_or_lt_of_le h12 with rfl | hlt
      · simp
      · have hcont : ContinuousOn (fun t : ℝ => g ⟨x, t⟩) (Set.Icc y₁ y₂) :=
          (hg.continuous.comp (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn
        have hder : ∀ t ∈ Set.Ioo y₁ y₂, HasDerivAt (fun s : ℝ => g ⟨x, s⟩) (dy g ⟨x, t⟩) t := fun t _ => by
          have hd := (hg.differentiable smTop_ne_zero ⟨x, t⟩).hasFDerivAt
          have hl : HasDerivAt (fun s : ℝ => (⟨x, s⟩ : ℂ)) Complex.I t := by
            have := (hasDerivAt_const t (x : ℂ)).add ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I)
            refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by apply Complex.ext <;> simp)).congr_deriv (by simp [Complex.ofRealCLM_apply])
          exact (hd.comp_hasDerivAt t hl).congr_deriv (dy_eq_fderiv (hg.differentiable smTop_ne_zero ⟨x, t⟩)).symm
        obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => g ⟨x, t⟩) (fun t => dy g ⟨x, t⟩) hlt hcont hder
        have hc_b : (⟨x, c⟩ : ℂ) ∈ Metric.ball z r₂ :=
          Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
            (hsub_ball x c hx (abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩))
        have hbd : |dy g ⟨x, c⟩| ≤ M := (show |dy g ⟨x, c⟩| < M from hball₂ hc_b).le
        have hmul := (eq_div_iff (by linarith : y₂ - y₁ ≠ 0)).mp heq
        rw [← hmul, abs_mul, abs_of_pos (by linarith : 0 < y₂ - y₁)]
        exact mul_le_mul_of_nonneg_right hbd (by linarith)
    rcases le_total z.im y with hle | hge
    · rw [abs_of_nonneg (by linarith : 0 ≤ y - z.im)]
      exact haux z.im y (by linarith) hle (by linarith [(abs_le.mp hy).2])
    · rw [abs_sub_comm (g ⟨x, y⟩), abs_of_nonpos (by linarith : y - z.im ≤ 0), neg_sub]
      exact haux y z.im (by linarith [(abs_le.mp hy).1]) hge (by linarith)
  -- Vertical spine `L = {z.re + δx/2} × (z.im - δy, z.im + δy)` lies strictly inside `{g > 0}`!
  have hspine_pos : ∀ y, |y - z.im| ≤ δy → 0 < g ⟨z.re + δx / 2, y⟩ := by
    intro y hy
    have h1 := hmono_x z.im (by simp [hδy.le]) z.re (z.re + δx / 2) (by linarith) (by linarith) (by linarith)
    rw [show (⟨z.re, z.im⟩ : ℂ) = z from Complex.eta z, hgz, sub_zero] at h1
    have h2 := hlip_y (z.re + δx / 2) (by rw [add_sub_cancel_left, abs_of_pos (by linarith : 0 < δx / 2)]; linarith) y hy
    have hδy_m : M * δy ≤ (dx g z / 2) * (δx / 4) := by
      calc M * δy ≤ M * ((dx g z / 2) * (δx / 4) / M) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
        _ = (dx g z / 2) * (δx / 4) := mul_div_cancel₀ _ hM_pos.ne'
    have h3 : |g ⟨z.re + δx / 2, y⟩ - g ⟨z.re + δx / 2, z.im⟩| ≤ (dx g z / 2) * (δx / 4) :=
      h2.trans ((mul_le_mul_of_nonneg_left hy hM_pos.le).trans hδy_m)
    linarith [(abs_le.mp h3).1, mul_pos hc_pos (show 0 < δx / 4 by positivity)]
  let S : Set ℂ := V ∩ {w | 0 ≤ g w}
  let L : Set ℂ := (fun y : ℝ => (⟨z.re + δx / 2, y⟩ : ℂ)) '' Set.Ioo (z.im - δy) (z.im + δy)
  have hL_sub : L ⊆ S := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨⟨by rw [add_sub_cancel_left, abs_of_pos (by linarith : 0 < δx / 2)]; linarith,
      by simp only [abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩,
      (hspine_pos y (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)).le⟩
  have hL_conn : IsConnected L :=
    (isConnected_Ioo (by linarith : z.im - δy < z.im + δy)).image _
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hS_conn : IsConnected S := by
    refine ⟨⟨⟨z.re + δx / 2, z.im⟩, hL_sub ⟨z.im, ⟨by linarith, by linarith⟩, rfl⟩⟩, ?_⟩
    have hseg : ∀ w ∈ S, ∃ H : Set ℂ, IsPreconnected H ∧ w ∈ H ∧ (⟨z.re + δx / 2, w.im⟩ : ℂ) ∈ H ∧ H ⊆ S := by
      intro w hw
      have hy : |w.im - z.im| < δy := hw.1.2
      have hwx : |w.re - z.re| < δx := hw.1.1
      let a := min w.re (z.re + δx / 2)
      let b := max w.re (z.re + δx / 2)
      refine ⟨(fun x : ℝ => (⟨x, w.im⟩ : ℂ)) '' Set.Icc a b,
        isPreconnected_Icc.image _ (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn,
        ⟨w.re, ⟨min_le_left _ _, le_max_left _ _⟩, Complex.eta w⟩,
        ⟨z.re + δx / 2, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨⟨?_, hy⟩, ?_⟩
      · simp only [abs_lt] at hwx ⊢
        have hlo : z.re - δx < a := lt_min (by linarith [hwx.1]) (by linarith)
        have hhi : b < z.re + δx := max_lt (by linarith [hwx.2]) (by linarith)
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · rcases le_total w.re (z.re + δx / 2) with hle | hge
        · have hx1 : w.re ≤ x := by simpa [a, min_eq_left hle] using hx.1
          have hx2 : x ≤ z.re + δx / 2 := by simpa [b, max_eq_right hle] using hx.2
          have h1 := hmono_x w.im hy.le w.re x (by linarith [(abs_lt.mp hwx).1]) hx1 (by linarith)
          have hnn : 0 ≤ (dx g z / 2) * (x - w.re) := mul_nonneg hc_pos.le (by linarith)
          rw [show (⟨w.re, w.im⟩ : ℂ) = w from Complex.eta w] at h1
          exact show 0 ≤ g ⟨x, w.im⟩ by linarith [show 0 ≤ g w from hw.2]
        · have hx1 : z.re + δx / 2 ≤ x := by simpa [a, min_eq_right hge] using hx.1
          have hx2 : x ≤ w.re := by simpa [b, max_eq_left hge] using hx.2
          have h1 := hmono_x w.im hy.le (z.re + δx / 2) x (by linarith) hx1 (by linarith [(abs_lt.mp hwx).2])
          have hnn : 0 ≤ (dx g z / 2) * (x - (z.re + δx / 2)) := mul_nonneg hc_pos.le (by linarith)
          exact show 0 ≤ g ⟨x, w.im⟩ by linarith [hspine_pos w.im hy.le]
    have hUnion : S = ⋃ w : S, L ∪ Classical.choose (hseg w.1 w.2) := by
      ext u; constructor
      · intro hu; exact Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Or.inr (Classical.choose_spec (hseg u hu)).2.1⟩
      · intro hu; obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hu
        exact hw.elim (fun h => hL_sub h) (fun h => (Classical.choose_spec (hseg w.1 w.2)).2.2.2 h)
    rw [hUnion]
    have hEach : ∀ w : S, IsPreconnected (L ∪ Classical.choose (hseg w.1 w.2)) := fun w =>
      hL_conn.isPreconnected.union ⟨z.re + δx / 2, w.1.im⟩
        ⟨w.1.im, ⟨by linarith [(abs_lt.mp w.2.1.2).1], by linarith [(abs_lt.mp w.2.1.2).2]⟩, rfl⟩
        (Classical.choose_spec (hseg w.1 w.2)).2.2.1 (Classical.choose_spec (hseg w.1 w.2)).1
    exact isPreconnected_iUnion ⟨⟨z.re + δx / 2, z.im⟩, Set.mem_iInter.mpr fun _ => Or.inl ⟨z.im, ⟨by linarith, by linarith⟩, rfl⟩⟩ hEach
  have hint_ne : (interior S).Nonempty := by
    let O := V ∩ {w | 0 < g w}
    have hO_open : IsOpen O := hV_open.inter (isOpen_lt continuous_const hg.continuous)
    have hO_sub : O ⊆ S := fun w hw => ⟨hw.1, show 0 ≤ g w from (show 0 < g w from hw.2).le⟩
    exact ⟨⟨z.re + δx / 2, z.im⟩, interior_maximal hO_sub hO_open
      ⟨⟨by show |z.re + δx / 2 - z.re| < δx; rw [add_sub_cancel_left, abs_of_pos (by linarith : 0 < δx / 2)]; linarith,
        by show |z.im - z.im| < δy; simp [hδy]⟩, hspine_pos z.im (by simp [hδy.le])⟩⟩
  exact ⟨V, hV_open, ⟨by simp [hδx], by simp [hδy]⟩, hV_sub, hS_conn, hint_ne⟩

/-- `SmoothDom` forces `ℂ \ Ω` to have finitely many connected components, each closed and with nonempty interior,
    and all but one compact! -/
lemma finite_complement_components {Ω : Set ℂ} (hΩ : SmoothDom Ω) :
    ∃ (K : ℕ) (U : Fin K → Set ℂ) (unbdd : Fin K),
      (∀ i, IsConnected (U i) ∧ IsClosed (U i) ∧ U i ⊆ Ωᶜ ∧ (interior (U i)).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      (∀ z ∈ Ωᶜ, ∃ i, z ∈ U i) ∧
      (∀ i, i ≠ unbdd → IsCompact (U i)) := by
  have hloc : ∀ z ∈ frontier Ω, ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧
      IsConnected (V ∩ Ωᶜ) ∧ (interior (V ∩ Ωᶜ)).Nonempty := by
    intro z hz
    obtain ⟨f, r, hr, hf, hfz, hgrad, hiff⟩ := hΩ.2.2.2 z hz
    obtain ⟨u, hu_norm, hu_pos⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ 0 < u.re * dx f z + u.im * dy f z := by
      rcases hgrad with hx | hy
      · rcases lt_or_gt_of_ne hx with h | h
        · exact ⟨-1, by simp, by simp; linarith⟩
        · exact ⟨1, by simp, by simp; linarith⟩
      · rcases lt_or_gt_of_ne hy with h | h
        · exact ⟨-Complex.I, by simp, by simp; linarith⟩
        · exact ⟨Complex.I, by simp, by simp; linarith⟩
    let T : ℂ → ℂ := fun w => z + u * (w - z)
    let g : ℂ → ℝ := fun w => f (T w)
    have hT_cd : ContDiff ℝ smTop T := contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
    have hg_cd : ContDiff ℝ smTop g := hf.comp hT_cd
    have hgz : g z = 0 := by dsimp [g, T]; simp [hfz]
    have hdx_g : 0 < dx g z := by
      have hd := (hf.differentiable smTop_ne_zero z).hasFDerivAt
      have hl : HasDerivAt (fun t : ℝ => T (z + (t : ℂ))) u 0 := by
        have h1 := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const u).const_add z
        refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by dsimp [T]; ring)).congr_deriv (by simp [Complex.ofRealCLM_apply])
      have hT0 : T (z + ((0 : ℝ) : ℂ)) = z := by dsimp [T]; simp
      have hd' : HasFDerivAt f (fderiv ℝ f z) (T (z + ((0 : ℝ) : ℂ))) := by rw [hT0]; exact hd
      have hc : deriv (fun t : ℝ => f (T (z + (t : ℂ)))) 0 = fderiv ℝ f z u :=
        (hd'.comp_hasDerivAt (0 : ℝ) hl).deriv
      change 0 < deriv (fun t : ℝ => f (T (z + (t : ℂ)))) 0
      rw [hc]
      have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by apply Complex.ext <;> simp
      conv_rhs => rw [hu]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← dx_eq_fderiv (hf.differentiable smTop_ne_zero z),
        ← dy_eq_fderiv (hf.differentiable smTop_ne_zero z)]
      exact hu_pos
    obtain ⟨V', hV'_o, hzV', hV'_sub, hV'_c, hV'_i⟩ := local_box_conn hr hg_cd hgz hdx_g
    let hT_homeo : Homeomorph ℂ ℂ :=
      { toFun := T
        invFun := fun w => z + u⁻¹ * (w - z)
        left_inv := fun w => by dsimp [T]; have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num); field_simp [hu0]; ring
        right_inv := fun w => by dsimp [T]; have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num); field_simp [hu0]; ring
        continuous_toFun := hT_cd.continuous
        continuous_invFun := continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)) }
    have hEq : T '' (V' ∩ {w | 0 ≤ g w}) = (T '' V') ∩ Ωᶜ := by
      ext y; constructor
      · rintro ⟨w, ⟨hwV, hwg⟩, rfl⟩
        refine ⟨⟨w, hwV, rfl⟩, fun hyΩ => ?_⟩
        have hb : T w ∈ Metric.ball z r := by
          rw [Metric.mem_ball, dist_eq_norm]; dsimp [T]
          rw [add_sub_cancel_left, norm_mul, hu_norm, one_mul, ← dist_eq_norm]
          exact Metric.mem_ball.mp (hV'_sub hwV)
        linarith [(hiff _ hb).mp hyΩ, show 0 ≤ g w from hwg]
      · rintro ⟨⟨w, hwV, rfl⟩, hyn⟩
        refine ⟨w, ⟨hwV, ?_⟩, rfl⟩
        have hb : T w ∈ Metric.ball z r := by
          rw [Metric.mem_ball, dist_eq_norm]; dsimp [T]
          rw [add_sub_cancel_left, norm_mul, hu_norm, one_mul, ← dist_eq_norm]
          exact Metric.mem_ball.mp (hV'_sub hwV)
        change 0 ≤ g w; by_contra hlt; push Not at hlt; exact hyn ((hiff _ hb).mpr hlt)
    refine ⟨T '' V', hT_homeo.isOpenMap V' hV'_o, ⟨z, hzV', by dsimp [T]; simp⟩,
      hEq ▸ hV'_c.image T hT_cd.continuous.continuousOn, ?_⟩
    obtain ⟨w₀, hw₀⟩ := hV'_i
    refine ⟨T w₀, ?_⟩
    rw [← hEq]
    exact interior_maximal (Set.image_mono interior_subset) (hT_homeo.isOpenMap _ isOpen_interior) ⟨w₀, hw₀, rfl⟩
  have hfr_cpct : IsCompact (frontier Ω) :=
    hΩ.2.2.1.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose V hVo hzV hVc hVi using fun (z : frontier Ω) => hloc z.1 z.2
  obtain ⟨s, hs⟩ := hfr_cpct.elim_finite_subcover V hVo (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzV ⟨z, hz⟩⟩)
  -- Every component of `Ωᶜ` intersects `frontier Ω`, hence equals `connectedComponentIn Ωᶜ z` for some `z ∈ s`!
  have hmeet : ∀ w ∈ Ωᶜ, ∃ z ∈ s, connectedComponentIn Ωᶜ w = connectedComponentIn Ωᶜ z.1 := by
    intro w hw
    set C := connectedComponentIn Ωᶜ w
    have hC_sub : C ⊆ Ωᶜ := connectedComponentIn_subset Ωᶜ w
    have hC_closed : IsClosed C := by
      have hcl_conn := (isConnected_connectedComponentIn_iff.mpr hw).closure
      have hcl_sub : closure C ⊆ Ωᶜ := closure_minimal hC_sub hΩ.1.isClosed_compl
      have hEq : closure C = C := Set.Subset.antisymm
        (hcl_conn.isPreconnected.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hw)) hcl_sub)
        subset_closure
      exact hEq ▸ isClosed_closure
    have hmeet_fr : (C ∩ frontier Ω).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hC_open : IsOpen C := by
        rw [isOpen_iff_forall_mem_open]; intro y hy
        have hnc : y ∉ closure Ω := fun hcl =>
          Set.eq_empty_iff_forall_notMem.mp hempty y ⟨hy, ⟨hcl, by rw [hΩ.1.interior_eq]; exact hC_sub hy⟩⟩
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y hnc
        refine ⟨Metric.ball y ε, ?_, Metric.isOpen_ball, Metric.mem_ball_self hε⟩
        have hb_sub : Metric.ball y ε ⊆ Ωᶜ := fun u hu huΩ => hball hu (subset_closure huΩ)
        exact ((convex_ball y ε).isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hε) hb_sub).trans
          (connectedComponentIn_eq hy).symm.le
      have hclop : IsClopen C := ⟨hC_closed, hC_open⟩
      have hne : C.Nonempty := ⟨w, mem_connectedComponentIn hw⟩
      have huniv : C = Set.univ := (isClopen_iff.mp hclop).resolve_left hne.ne_empty
      obtain ⟨y, hy⟩ := hΩ.2.1.nonempty
      exact hC_sub (huniv.symm ▸ Set.mem_univ y) hy
    obtain ⟨y, hyC, hyfr⟩ := hmeet_fr
    obtain ⟨z, hzs, hyV⟩ := Set.mem_iUnion₂.mp (hs hyfr)
    have hz_in_compl : z.1 ∈ Ωᶜ := fun h => z.2.2 (hΩ.1.interior_eq.symm ▸ h)
    have hy_in_compl : y ∈ Ωᶜ := hC_sub hyC
    have hVsub : V z ∩ Ωᶜ ⊆ connectedComponentIn Ωᶜ z.1 :=
      (hVc z).isPreconnected.subset_connectedComponentIn ⟨hzV z, hz_in_compl⟩ Set.inter_subset_right
    have hy_cc : y ∈ connectedComponentIn Ωᶜ z.1 := hVsub ⟨hyV, hy_in_compl⟩
    exact ⟨z, hzs, (connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hy_cc).symm⟩
  let S_comp : Finset (Set ℂ) := s.image fun z => connectedComponentIn Ωᶜ z.1
  have hS_ne : S_comp.Nonempty := by
    obtain ⟨R, hR⟩ := hΩ.2.2.1.isBounded.subset_closedBall (0 : ℂ)
    let w : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
    have hw : w ∈ Ωᶜ := fun h => by
      have := Metric.mem_closedBall.mp (hR (subset_closure h))
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ max R 0 + 1 by linarith [le_max_right R 0])] at this
      linarith [le_max_left R 0]
    obtain ⟨z, hzs, _⟩ := hmeet w hw
    exact ⟨connectedComponentIn Ωᶜ z.1, Finset.mem_image_of_mem _ hzs⟩
  let e := S_comp.equivFin
  let K := S_comp.card
  let U : Fin K → Set ℂ := fun i => (e.symm i).1
  have hU_prop : ∀ i, IsConnected (U i) ∧ IsClosed (U i) ∧ U i ⊆ Ωᶜ ∧ (interior (U i)).Nonempty := by
    intro i
    obtain ⟨z, _, hz_eq⟩ := Finset.mem_image.mp (e.symm i).2
    have hz_c : z.1 ∈ Ωᶜ := fun h => z.2.2 (hΩ.1.interior_eq.symm ▸ h)
    have hVsub : V z ∩ Ωᶜ ⊆ connectedComponentIn Ωᶜ z.1 :=
      (hVc z).isPreconnected.subset_connectedComponentIn ⟨hzV z, hz_c⟩ Set.inter_subset_right
    have hcl_z : IsClosed (connectedComponentIn Ωᶜ z.1) := by
      have hcl_c := (isConnected_connectedComponentIn_iff.mpr hz_c).closure
      have hcl_s := closure_minimal (connectedComponentIn_subset Ωᶜ z.1) hΩ.1.isClosed_compl
      have hEq : closure (connectedComponentIn Ωᶜ z.1) = connectedComponentIn Ωᶜ z.1 :=
        Set.Subset.antisymm (hcl_c.isPreconnected.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hz_c)) hcl_s) subset_closure
      exact hEq ▸ isClosed_closure
    have hUi_eq : U i = connectedComponentIn Ωᶜ z.1 := hz_eq.symm
    rw [hUi_eq]
    exact ⟨isConnected_connectedComponentIn_iff.mpr hz_c, hcl_z,
      connectedComponentIn_subset Ωᶜ z.1,
      let ⟨w, hw⟩ := hVi z; ⟨w, interior_mono hVsub hw⟩⟩
  have hU_disj : ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
    intro i j hij
    have hne : (e.symm i).1 ≠ (e.symm j).1 := fun h => hij (e.symm.injective (Subtype.ext h))
    obtain ⟨z₁, _, hz₁⟩ := Finset.mem_image.mp (e.symm i).2
    obtain ⟨z₂, _, hz₂⟩ := Finset.mem_image.mp (e.symm j).2
    exact Set.disjoint_left.mpr fun y hy₁ hy₂ => hne <| by
      dsimp only [U] at hy₁ hy₂ ⊢; rw [← hz₁] at hy₁ ⊢; rw [← hz₂] at hy₂ ⊢
      exact (connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm
  have hU_cov : ∀ w ∈ Ωᶜ, ∃ i, w ∈ U i := by
    intro w hw
    obtain ⟨z, hzs, heq⟩ := hmeet w hw
    refine ⟨e ⟨connectedComponentIn Ωᶜ z.1, Finset.mem_image_of_mem _ hzs⟩, ?_⟩
    dsimp [U]; rw [Equiv.symm_apply_apply]; dsimp; rw [← heq]; exact mem_connectedComponentIn hw
  -- All exterior points `‖w‖ > R` belong to a single connected set `Metric.ball 0 (R+1)ᶜ ⊆ Ωᶜ`,
  -- hence to a single component `U unbdd`, and every other `U i` is contained in `closedBall 0 (R+1)`!
  obtain ⟨R₀, hR₀⟩ := hΩ.2.2.1.isBounded.subset_closedBall (0 : ℂ)
  let R := max R₀ 0 + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hext_sub : {w : ℂ | R < ‖w‖} ⊆ Ωᶜ := fun w hw hwΩ => by
    have := Metric.mem_closedBall.mp (hR₀ (subset_closure hwΩ))
    rw [dist_zero_right] at this; dsimp [R] at hw; linarith [le_max_left R₀ 0]
  have hext_conn : IsPreconnected {w : ℂ | R < ‖w‖} := by
    -- Image of `(R, ∞) × ℝ` under `(r, θ) ↦ r * exp(i θ)`!
    have hEq : {w : ℂ | R < ‖w‖} = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (Complex.I * p.2)) '' (Set.Ioi R ×ˢ Set.univ) := by
      ext w; constructor
      · intro hw
        refine ⟨(‖w‖, w.arg), ⟨hw, Set.mem_univ _⟩, ?_⟩
        simp [mul_comm Complex.I]
      · rintro ⟨⟨r, θ⟩, ⟨hr, _⟩, rfl⟩
        show R < ‖(r : ℂ) * Complex.exp (Complex.I * θ)‖
        have hr_pos : 0 < r := lt_trans hR_pos hr
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr
    rw [hEq]
    exact (isPreconnected_Ioi.prod isPreconnected_univ).image _
      ((Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).continuousOn
  have hw0 : ((R + 1 : ℝ) : ℂ) ∈ {w : ℂ | R < ‖w‖} := by
    show R < ‖((R + 1 : ℝ) : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  obtain ⟨unbdd, hunbdd⟩ := hU_cov _ (hext_sub hw0)
  have hcomp_other : ∀ i, i ≠ unbdd → IsCompact (U i) := by
    intro i hi
    refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (hU_prop i).2.1 fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have hext_in : {u : ℂ | R < ‖u‖} ⊆ U unbdd := by
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (e.symm unbdd).2
      have hsub := hext_conn.subset_connectedComponentIn hw0 hext_sub
      have hcc : connectedComponentIn Ωᶜ ((R + 1 : ℝ) : ℂ) = U unbdd := by
        dsimp [U] at hunbdd ⊢; rw [← hz] at hunbdd ⊢; exact (connectedComponentIn_eq hunbdd).symm
      rwa [hcc] at hsub
    exact Set.disjoint_left.mp (hU_disj i unbdd hi) hw (hext_in hgt)
  exact ⟨K, U, unbdd, hU_prop, hU_disj, hU_cov, hcomp_other⟩

end GridCohom
end GeoFreeBdy
