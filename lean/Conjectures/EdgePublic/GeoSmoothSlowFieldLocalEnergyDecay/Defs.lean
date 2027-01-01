import Mathlib

noncomputable section
namespace GeoSlowDecay

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical ENNReal

abbrev Field : Type := (ℂ → ℂ) × (ℂ → ℝ) × (ℂ → ℝ)

def dx (f : ℂ → ℝ) (z : ℂ) : ℝ := deriv (fun t : ℝ => f (z + (t : ℂ))) 0
def dy (f : ℂ → ℝ) (z : ℂ) : ℝ := deriv (fun t : ℝ => f (z + Complex.I * (t : ℂ))) 0
def magB (U : Field) (z : ℂ) : ℝ := dx U.2.2 z - dy U.2.1 z
def covX (U : Field) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0 - Complex.I * (U.2.1 z : ℂ) * U.1 z
def covY (U : Field) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0 - Complex.I * (U.2.2 z : ℂ) * U.1 z
def okS (U : Field) : Prop :=
  ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) U.1 ∧
  ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) U.2.1 ∧
  ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) U.2.2
def trunc (U : Field) (z : ℂ) : ℂ :=
  if ‖U.1 z‖ ≤ 1 then U.1 z else U.1 z / (‖U.1 z‖ : ℂ)
def dxT (U : Field) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => trunc U (z + (t : ℂ))) 0 - Complex.I * (U.2.1 z : ℂ) * trunc U z
def dyT (U : Field) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ => trunc U (z + Complex.I * (t : ℂ))) 0 - Complex.I * (U.2.2 z : ℂ) * trunc U z
def dens (ell : ℝ) (U : Field) (z : ℂ) : ℝ :=
  (‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 + magB U z ^ 2 + ell * (1 - ‖U.1 z‖ ^ 2) ^ 2 / 4) / 2
def en (ell : ℝ) (U : Field) : ℝ := ∫ z : ℂ, dens ell U z
def degreeDensity (U : Field) (z : ℂ) : ℝ :=
  (magB U z * (1 - ‖trunc U z‖ ^ 2) + 2 * Complex.im (starRingEnd ℂ (dxT U z) * dyT U z)) /
    (2 * Real.pi)
def deg (U : Field) : ℝ := ∫ z : ℂ, degreeDensity U z
def core (U : Field) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ →
    ‖U.1 z‖ = 1 ∧ covX U z = 0 ∧ covY U z = 0 ∧ magB U z = 0
def beta (s : ℝ) : ℝ :=
  sInf {q : ℝ | ∃ m : ℤ, 0 < m ∧ ∃ U : Field, okS U ∧ core U ∧ deg U = (m : ℝ) ∧
    q = en s U / (2 * Real.pi * (m : ℝ))}
def gibbs (s : ℝ) (h : ℂ → ℝ) (z : ℂ) (r : ℝ) (U : Field) : ℝ :=
  ∫ w in Metric.ball z r, dens s U w - h w * magB U w
def outside (z : ℂ) (r : ℝ) (U V : Field) : Prop :=
  ∃ (t : ℝ) (g : ℂ → ℂ), 0 < t ∧ t < r ∧
    ContDiffOn ℝ ⊤ g {w | t < dist w z} ∧ ∀ w : ℂ, t < dist w z →
      ‖g w‖ = 1 ∧ V.1 w = g w * U.1 w ∧
      V.2.1 w = U.2.1 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im ∧
      V.2.2 w = U.2.2 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im
def localMin (s : ℝ) (h : ℂ → ℝ) (U : Field) : Prop :=
  ∀ (z : ℂ) (r : ℝ) (V : Field), 0 < r → okS V → outside z r U V →
    gibbs s h z r U ≤ gibbs s h z r V

/-! ### `WithTop.some (⊤ : WithTop ℕ)` helpers -/

lemma smTop_ne_zero : (WithTop.some (⊤ : WithTop ℕ) : WithTop ℕ∞) ≠ 0 :=
  WithTop.coe_ne_zero.mpr ENat.top_ne_zero

lemma smTop_add_one_le :
    (WithTop.some (⊤ : WithTop ℕ) : WithTop ℕ∞) + 1 ≤ WithTop.some (⊤ : WithTop ℕ) := by
  change ((⊤ : ℕ∞) + (1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞)
  simp

lemma one_le_smTop : (1 : WithTop ℕ∞) ≤ WithTop.some (⊤ : WithTop ℕ) :=
  WithTop.coe_le_coe.mpr le_top

lemma two_le_smTop : (2 : WithTop ℕ∞) ≤ WithTop.some (⊤ : WithTop ℕ) :=
  WithTop.coe_le_coe.mpr le_top

lemma three_le_smTop : (2 : WithTop ℕ∞) + 1 ≤ WithTop.some (⊤ : WithTop ℕ) :=
  WithTop.coe_le_coe.mpr le_top

lemma hasDerivAt_shift_re (z : ℂ) : HasDerivAt (fun t : ℝ => z + (t : ℂ)) (1 : ℂ) 0 :=
  (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z

lemma hasDerivAt_shift_im (z : ℂ) : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h2 := h1.const_mul Complex.I
  rw [mul_one] at h2
  exact h2.const_add z

lemma hasDerivAt_shift_line (w d : ℂ) : HasDerivAt (fun t : ℝ => w + d * (t : ℂ)) d 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h2 := h1.const_mul d
  rw [mul_one] at h2
  exact h2.const_add w

lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : Differentiable ℝ f) (w d : ℂ) :
    HasDerivAt (fun t : ℝ => f (w + d * (t : ℂ))) (fderiv ℝ f w d) 0 := by
  have hfa : HasFDerivAt f (fderiv ℝ f w) (w + d * ((0 : ℝ) : ℂ)) := by simpa using (hf w).hasFDerivAt
  exact hfa.comp_hasDerivAt 0 (hasDerivAt_shift_line w d)

lemma deriv_x_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : Differentiable ℝ f) (w : ℂ) :
    deriv (fun t : ℝ => f (w + (t : ℂ))) 0 = fderiv ℝ f w 1 := by
  simpa only [one_mul] using (hasDerivAt_line hf w 1).deriv

lemma deriv_y_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : Differentiable ℝ f) (w : ℂ) :
    deriv (fun t : ℝ => f (w + Complex.I * (t : ℂ))) 0 = fderiv ℝ f w Complex.I :=
  (hasDerivAt_line hf w Complex.I).deriv

lemma dens_nonneg {s : ℝ} (hs : 0 ≤ s) (U : Field) (z : ℂ) : 0 ≤ dens s U z := by
  unfold dens; positivity

lemma dens_cont {s : ℝ} {U : Field} (hok : okS U) : Continuous (dens s U) := by
  have hUr : Continuous (fun z : ℂ => deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0) := by
    have heq : (fun z : ℂ => deriv (fun t : ℝ => U.1 (z + (t : ℂ))) 0) = fun z => fderiv ℝ U.1 z 1 :=
      funext (deriv_x_eq_fderiv (hok.1.differentiable smTop_ne_zero))
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp (hok.1.continuous_fderiv smTop_ne_zero)
  have hUi : Continuous (fun z : ℂ => deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0) := by
    have heq : (fun z : ℂ => deriv (fun t : ℝ => U.1 (z + Complex.I * (t : ℂ))) 0) = fun z => fderiv ℝ U.1 z Complex.I :=
      funext (deriv_y_eq_fderiv (hok.1.differentiable smTop_ne_zero))
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp (hok.1.continuous_fderiv smTop_ne_zero)
  have hdx2 : Continuous (dx U.2.2) := by
    have heq : dx U.2.2 = fun z => fderiv ℝ U.2.2 z 1 :=
      funext (deriv_x_eq_fderiv (hok.2.2.differentiable smTop_ne_zero))
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp (hok.2.2.continuous_fderiv smTop_ne_zero)
  have hdy1 : Continuous (dy U.2.1) := by
    have heq : dy U.2.1 = fun z => fderiv ℝ U.2.1 z Complex.I :=
      funext (deriv_y_eq_fderiv (hok.2.1.differentiable smTop_ne_zero))
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp (hok.2.1.continuous_fderiv smTop_ne_zero)
  have hcx : Continuous (covX U) :=
    hUr.sub ((continuous_const.mul (Complex.continuous_ofReal.comp hok.2.1.continuous)).mul hok.1.continuous)
  have hcy : Continuous (covY U) :=
    hUi.sub ((continuous_const.mul (Complex.continuous_ofReal.comp hok.2.2.continuous)).mul hok.1.continuous)
  have hB : Continuous (magB U) := hdx2.sub hdy1
  unfold dens
  exact (((((hcx.norm.pow 2).add (hcy.norm.pow 2)).add (hB.pow 2)).add
    ((continuous_const.mul ((continuous_const.sub (hok.1.continuous.norm.pow 2)).pow 2)).div_const 4)).div_const 2)

lemma magB_cont {U : Field} (hok : okS U) : Continuous (magB U) := by
  have hdx2 : Continuous (dx U.2.2) := by
    have heq : dx U.2.2 = fun z => fderiv ℝ U.2.2 z 1 :=
      funext (deriv_x_eq_fderiv (hok.2.2.differentiable smTop_ne_zero))
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp (hok.2.2.continuous_fderiv smTop_ne_zero)
  have hdy1 : Continuous (dy U.2.1) := by
    have heq : dy U.2.1 = fun z => fderiv ℝ U.2.1 z Complex.I :=
      funext (deriv_y_eq_fderiv (hok.2.1.differentiable smTop_ne_zero))
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp (hok.2.1.continuous_fderiv smTop_ne_zero)
  exact hdx2.sub hdy1

/-! ### Smooth unit-circle cutoff `smoothStep` -/

def smoothStep (a b x : ℝ) : ℝ :=
  expNegInvGlue (x - a) / (expNegInvGlue (x - a) + expNegInvGlue (b - x))

lemma smoothStep_den_pos {a b : ℝ} (hab : a < b) (x : ℝ) :
    0 < expNegInvGlue (x - a) + expNegInvGlue (b - x) := by
  by_cases h : a < x
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (by linarith)) (expNegInvGlue.nonneg _)
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _) (expNegInvGlue.pos_of_pos (by linarith))

lemma smoothStep_contDiff {a b : ℝ} (hab : a < b) :
    ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (smoothStep a b) := by
  have h1 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun x => expNegInvGlue (x - a)) :=
    expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (fun x => expNegInvGlue (b - x)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  exact h1.div (h1.add h2) fun x => (smoothStep_den_pos hab x).ne'

lemma smoothStep_of_le {a b x : ℝ} (hx : x ≤ a) : smoothStep a b x = 0 := by
  unfold smoothStep; rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_div]

lemma smoothStep_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : smoothStep a b x = 1 := by
  unfold smoothStep
  rw [expNegInvGlue.zero_of_nonpos (show b - x ≤ 0 by linarith), add_zero,
    div_self (expNegInvGlue.pos_of_pos (show 0 < x - a by linarith)).ne']

lemma smoothStep_mem_Icc {a b : ℝ} (hab : a < b) (x : ℝ) :
    smoothStep a b x ∈ Icc (0 : ℝ) 1 := by
  unfold smoothStep
  have hd := smoothStep_den_pos hab x
  exact ⟨div_nonneg (expNegInvGlue.nonneg _) hd.le,
    (div_le_one hd).mpr (by linarith [expNegInvGlue.nonneg (b - x)])⟩

/-! ### Exact gauge invariance on open sets -/

lemma hasDerivAt_on_open_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {S : Set ℂ} (hS : IsOpen S) (hf : DifferentiableOn ℝ f S)
    {w : ℂ} (hw : w ∈ S) (d : ℂ) :
    HasDerivAt (fun t : ℝ => f (w + d * (t : ℂ))) (fderiv ℝ f w d) 0 := by
  have hfa : HasFDerivAt f (fderiv ℝ f w) w := (hf.differentiableAt (hS.mem_nhds hw)).hasFDerivAt
  have hfa0 : HasFDerivAt f (fderiv ℝ f w) (w + d * ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hfa
  exact hfa0.comp_hasDerivAt 0 (hasDerivAt_shift_line w d)

lemma unit_deriv_eq_I_im {g : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hg : DifferentiableOn ℝ g S) (hunit : ∀ w ∈ S, ‖g w‖ = 1)
    {w : ℂ} (hw : w ∈ S) (d : ℂ) :
    let dg := deriv (fun t : ℝ => g (w + d * (t : ℂ))) 0
    dg = Complex.I * ((starRingEnd ℂ (g w) * dg).im : ℂ) * g w := by
  intro dg
  have hgd0 : HasDerivAt (fun t : ℝ => g (w + d * (t : ℂ))) (fderiv ℝ g w d) 0 :=
    hasDerivAt_on_open_line hS hg hw d
  have hdg : dg = fderiv ℝ g w d := hgd0.deriv
  have hgd : HasDerivAt (fun t : ℝ => g (w + d * (t : ℂ))) dg 0 := hdg ▸ hgd0
  have hconst : ∀ᶠ t : ℝ in nhds 0, (g (w + d * (t : ℂ))).re ^ 2 + (g (w + d * (t : ℂ))).im ^ 2 = 1 := by
    have hc : ContinuousAt (fun t : ℝ => w + d * (t : ℂ)) 0 := by fun_prop
    have hmem : ∀ᶠ y : ℂ in nhds w, y ∈ S := hS.mem_nhds hw
    filter_upwards [hc.eventually (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hmem)] with t ht
    have h1 := hunit _ ht
    have hsq : ‖g (w + d * (t : ℂ))‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq; linarith
  have hre0 : (starRingEnd ℂ (g w) * dg).re = 0 := by
    have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hgd
    have him_d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hgd
    have hsum_d := (hre_d.pow 2).add (him_d.pow 2)
    have h0_d : HasDerivAt (fun t : ℝ => (g (w + d * (t : ℂ))).re ^ 2 + (g (w + d * (t : ℂ))).im ^ 2) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hconst
    have heq := hsum_d.unique h0_d
    dsimp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply] at heq
    simp only [Complex.ofReal_zero, mul_zero, add_zero, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one] at heq
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linarith
  have hconj_mul : starRingEnd ℂ (g w) * dg = Complex.I * ((starRingEnd ℂ (g w) * dg).im : ℂ) := by
    apply Complex.ext <;> simp [hre0]
  have hgg : g w * starRingEnd ℂ (g w) = 1 := by
    rw [Complex.mul_conj', hunit w hw]; simp
  calc dg = (g w * starRingEnd ℂ (g w)) * dg := by rw [hgg, one_mul]
    _ = g w * (starRingEnd ℂ (g w) * dg) := by ring
    _ = Complex.I * ((starRingEnd ℂ (g w) * dg).im : ℂ) * g w := by
        conv_lhs => arg 2; rw [hconj_mul]
        ring

lemma gauge_cov_eq {U V : Field} {g : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hU1 : DifferentiableOn ℝ U.1 S) (hg : DifferentiableOn ℝ g S)
    (hunit : ∀ w ∈ S, ‖g w‖ = 1)
    (hV1 : ∀ w ∈ S, V.1 w = g w * U.1 w)
    (hVA1 : ∀ w ∈ S, V.2.1 w = U.2.1 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im)
    (hVA2 : ∀ w ∈ S, V.2.2 w = U.2.2 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im)
    {w : ℂ} (hw : w ∈ S) :
    covX V w = g w * covX U w ∧ covY V w = g w * covY U w := by
  have hcov : ∀ (d : ℂ) (A : ℂ → ℝ) (B : ℂ → ℝ),
      B w = A w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + d * (a : ℂ))) 0).im →
      deriv (fun a : ℝ => V.1 (w + d * (a : ℂ))) 0 - Complex.I * (B w : ℂ) * V.1 w =
      g w * (deriv (fun a : ℝ => U.1 (w + d * (a : ℂ))) 0 - Complex.I * (A w : ℂ) * U.1 w) := by
    intro d A B hBA
    have hc : ContinuousAt (fun a : ℝ => w + d * (a : ℂ)) 0 := by fun_prop
    have hev : ∀ᶠ a : ℝ in nhds 0, V.1 (w + d * (a : ℂ)) = g (w + d * (a : ℂ)) * U.1 (w + d * (a : ℂ)) := by
      have hmem : ∀ᶠ y : ℂ in nhds w, y ∈ S := hS.mem_nhds hw
      filter_upwards [hc.eventually (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hmem)] with a ha
      exact hV1 _ ha
    have hgd0 := hasDerivAt_on_open_line hS hg hw d
    have hUd0 := hasDerivAt_on_open_line hS hU1 hw d
    have hprod := (hgd0.mul hUd0).congr_of_eventuallyEq hev
    have hdu := unit_deriv_eq_I_im hS hg hunit hw d
    rw [hgd0.deriv] at hdu
    rw [hprod.deriv, hUd0.deriv]
    simp only [Complex.ofReal_zero, mul_zero, add_zero]
    rw [hdu, hV1 w hw, hBA, hgd0.deriv]
    push_cast; ring
  constructor
  · unfold covX
    simpa only [one_mul] using hcov 1 U.2.1 V.2.1 (by simpa only [one_mul] using hVA1 w hw)
  · unfold covY
    exact hcov Complex.I U.2.2 V.2.2 (hVA2 w hw)

lemma gauge_magB_eq {U V : Field} {g : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hg : ContDiffOn ℝ 2 g S) (hunit : ∀ w ∈ S, ‖g w‖ = 1)
    (hVA1 : ∀ w ∈ S, V.2.1 w = U.2.1 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + (a : ℂ))) 0).im)
    (hVA2 : ∀ w ∈ S, V.2.2 w = U.2.2 w + (starRingEnd ℂ (g w) * deriv (fun a : ℝ => g (w + Complex.I * (a : ℂ))) 0).im)
    (hA1 : DifferentiableOn ℝ U.2.1 S) (hA2 : DifferentiableOn ℝ U.2.2 S)
    {w : ℂ} (hw : w ∈ S) :
    magB V w = magB U w := by
  let a1 : ℂ → ℝ := fun z => (starRingEnd ℂ (g z) * fderiv ℝ g z 1).im
  let a2 : ℂ → ℝ := fun z => (starRingEnd ℂ (g z) * fderiv ℝ g z Complex.I).im
  have hg_d : ∀ z ∈ S, DifferentiableAt ℝ g z := fun z hz =>
    (hg.contDiffAt (hS.mem_nhds hz)).differentiableAt (by norm_num)
  have h1_ev : ∀ᶠ z : ℂ in nhds w, V.2.1 z = U.2.1 z + a1 z := by
    filter_upwards [hS.mem_nhds hw] with z hz
    rw [hVA1 z hz]; dsimp only [a1]; congr 3
    have h := hasDerivAt_on_open_line hS (hg.differentiableOn (by norm_num)) hz 1
    simpa only [one_mul] using h.deriv
  have h2_ev : ∀ᶠ z : ℂ in nhds w, V.2.2 z = U.2.2 z + a2 z := by
    filter_upwards [hS.mem_nhds hw] with z hz
    rw [hVA2 z hz]; dsimp only [a2]; congr 3
    exact (hasDerivAt_on_open_line hS (hg.differentiableOn (by norm_num)) hz Complex.I).deriv
  have hfg_d : DifferentiableAt ℝ (fderiv ℝ g) w :=
    ((hg.contDiffAt (hS.mem_nhds hw)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm : fderiv ℝ (fderiv ℝ g) w 1 Complex.I = fderiv ℝ (fderiv ℝ g) w Complex.I 1 :=
    ((hg.contDiffAt (hS.mem_nhds hw)).isSymmSndFDerivAt (n := 2) (by norm_num)).eq 1 Complex.I
  have hgx_d : HasDerivAt (fun t : ℝ => g (w + (t : ℂ))) (fderiv ℝ g w 1) 0 := by
    simpa only [one_mul] using hasDerivAt_on_open_line hS (hg.differentiableOn (by norm_num)) hw 1
  have hgy_d : HasDerivAt (fun t : ℝ => g (w + Complex.I * (t : ℂ))) (fderiv ℝ g w Complex.I) 0 :=
    hasDerivAt_on_open_line hS (hg.differentiableOn (by norm_num)) hw Complex.I
  have hf1_y : HasDerivAt (fun t : ℝ => fderiv ℝ g (w + Complex.I * (t : ℂ)) 1)
      (fderiv ℝ (fderiv ℝ g) w Complex.I 1) 0 := by
    let ev1 : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)
    have hfa : HasFDerivAt (fun z : ℂ => ev1 (fderiv ℝ g z)) (ev1.comp (fderiv ℝ (fderiv ℝ g) w)) w :=
      ev1.hasFDerivAt.comp w hfg_d.hasFDerivAt
    have hfa0 : HasFDerivAt (fun z : ℂ => ev1 (fderiv ℝ g z)) (ev1.comp (fderiv ℝ (fderiv ℝ g) w))
        (w + Complex.I * ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hfa
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfa0 (hasDerivAt_shift_im w)
  have hf2_x : HasDerivAt (fun t : ℝ => fderiv ℝ g (w + (t : ℂ)) Complex.I)
      (fderiv ℝ (fderiv ℝ g) w 1 Complex.I) 0 := by
    let evI : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ Complex.I
    have hfa : HasFDerivAt (fun z : ℂ => evI (fderiv ℝ g z)) (evI.comp (fderiv ℝ (fderiv ℝ g) w)) w :=
      evI.hasFDerivAt.comp w hfg_d.hasFDerivAt
    have hfa0 : HasFDerivAt (fun z : ℂ => evI (fderiv ℝ g z)) (evI.comp (fderiv ℝ (fderiv ℝ g) w))
        (w + ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero, add_zero]; exact hfa
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfa0 (hasDerivAt_shift_re w)
  have ha2d_raw : HasDerivAt (fun t : ℝ => a2 (w + (t : ℂ)))
      ((starRingEnd ℂ (fderiv ℝ g w 1) * fderiv ℝ g w Complex.I +
        starRingEnd ℂ (g w) * fderiv ℝ (fderiv ℝ g) w 1 Complex.I).im) 0 := by
    have hc : HasDerivAt (fun t : ℝ => starRingEnd ℂ (g (w + (t : ℂ)))) (starRingEnd ℂ (fderiv ℝ g w 1)) 0 :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hgx_d
    have hmul : HasDerivAt (fun t : ℝ => starRingEnd ℂ (g (w + (t : ℂ))) * fderiv ℝ g (w + (t : ℂ)) Complex.I)
        (starRingEnd ℂ (fderiv ℝ g w 1) * fderiv ℝ g w Complex.I +
          starRingEnd ℂ (g w) * fderiv ℝ (fderiv ℝ g) w 1 Complex.I) 0 := by
      have hm := hc.mul hf2_x
      refine hm.congr_deriv ?_
      rw [Complex.ofReal_zero, add_zero]
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hmul
  have ha1d_raw : HasDerivAt (fun t : ℝ => a1 (w + Complex.I * (t : ℂ)))
      ((starRingEnd ℂ (fderiv ℝ g w Complex.I) * fderiv ℝ g w 1 +
        starRingEnd ℂ (g w) * fderiv ℝ (fderiv ℝ g) w Complex.I 1).im) 0 := by
    have hc : HasDerivAt (fun t : ℝ => starRingEnd ℂ (g (w + Complex.I * (t : ℂ)))) (starRingEnd ℂ (fderiv ℝ g w Complex.I)) 0 :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hgy_d
    have hmul : HasDerivAt (fun t : ℝ => starRingEnd ℂ (g (w + Complex.I * (t : ℂ))) * fderiv ℝ g (w + Complex.I * (t : ℂ)) 1)
        (starRingEnd ℂ (fderiv ℝ g w Complex.I) * fderiv ℝ g w 1 +
          starRingEnd ℂ (g w) * fderiv ℝ (fderiv ℝ g) w Complex.I 1) 0 := by
      have hm := hc.mul hf1_y
      refine hm.congr_deriv ?_
      rw [Complex.ofReal_zero, mul_zero, add_zero]
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hmul
  have hda2 : dx a2 w = (starRingEnd ℂ (fderiv ℝ g w 1) * fderiv ℝ g w Complex.I +
      starRingEnd ℂ (g w) * fderiv ℝ (fderiv ℝ g) w 1 Complex.I).im := ha2d_raw.deriv
  have hda1 : dy a1 w = (starRingEnd ℂ (fderiv ℝ g w Complex.I) * fderiv ℝ g w 1 +
      starRingEnd ℂ (g w) * fderiv ℝ (fderiv ℝ g) w Complex.I 1).im := ha1d_raw.deriv
  have hcurl_a : dx a2 w - dy a1 w = 0 := by
    rw [hda2, hda1, hsymm, ← Complex.sub_im]
    have hdiff_eq : (starRingEnd ℂ (fderiv ℝ g w 1) * fderiv ℝ g w Complex.I +
          starRingEnd ℂ (g w) * fderiv ℝ (fderiv ℝ g) w Complex.I 1) -
        (starRingEnd ℂ (fderiv ℝ g w Complex.I) * fderiv ℝ g w 1 +
          starRingEnd ℂ (g w) * fderiv ℝ (fderiv ℝ g) w Complex.I 1) =
        starRingEnd ℂ (fderiv ℝ g w 1) * fderiv ℝ g w Complex.I -
        starRingEnd ℂ (fderiv ℝ g w Complex.I) * fderiv ℝ g w 1 := by ring
    rw [hdiff_eq]
    have hx_eq : fderiv ℝ g w 1 = Complex.I * (a1 w : ℂ) * g w := by
      have h := unit_deriv_eq_I_im hS (hg.differentiableOn (by norm_num)) hunit hw 1
      have hd : deriv (fun t : ℝ => g (w + 1 * (t : ℂ))) 0 = fderiv ℝ g w 1 := by
        simpa only [one_mul] using hgx_d.deriv
      simpa only [hd, a1] using h
    have hy_eq : fderiv ℝ g w Complex.I = Complex.I * (a2 w : ℂ) * g w := by
      have h := unit_deriv_eq_I_im hS (hg.differentiableOn (by norm_num)) hunit hw Complex.I
      have hd : deriv (fun t : ℝ => g (w + Complex.I * (t : ℂ))) 0 = fderiv ℝ g w Complex.I := hgy_d.deriv
      simpa only [hd, a2] using h
    rw [hx_eq, hy_eq]
    have hsimp : starRingEnd ℂ (Complex.I * (a1 w : ℂ) * g w) * (Complex.I * (a2 w : ℂ) * g w) -
        starRingEnd ℂ (Complex.I * (a2 w : ℂ) * g w) * (Complex.I * (a1 w : ℂ) * g w) = 0 := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hsimp, Complex.zero_im]
  have hdxV : dx V.2.2 w = dx U.2.2 w + dx a2 w := by
    have hA2d : HasDerivAt (fun t : ℝ => U.2.2 (w + (t : ℂ))) (dx U.2.2 w) 0 := by
      have h := hasDerivAt_on_open_line hS hA2 hw 1
      have hd : dx U.2.2 w = fderiv ℝ U.2.2 w 1 := by
        unfold dx; simpa only [one_mul] using h.deriv
      rw [hd]; simpa only [one_mul] using h
    have ha2d : HasDerivAt (fun t : ℝ => a2 (w + (t : ℂ))) (dx a2 w) 0 := by
      rw [hda2]; exact ha2d_raw
    have hev : ∀ᶠ t : ℝ in nhds 0, V.2.2 (w + (t : ℂ)) = U.2.2 (w + (t : ℂ)) + a2 (w + (t : ℂ)) := by
      have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := by fun_prop
      exact hc.eventually (by simpa only [Complex.ofReal_zero, add_zero] using h2_ev)
    exact ((hA2d.add ha2d).congr_of_eventuallyEq hev).deriv
  have hdyV : dy V.2.1 w = dy U.2.1 w + dy a1 w := by
    have hA1d : HasDerivAt (fun t : ℝ => U.2.1 (w + Complex.I * (t : ℂ))) (dy U.2.1 w) 0 := by
      have h := hasDerivAt_on_open_line hS hA1 hw Complex.I
      have hd : dy U.2.1 w = fderiv ℝ U.2.1 w Complex.I := h.deriv
      rw [hd]; exact h
    have ha1d : HasDerivAt (fun t : ℝ => a1 (w + Complex.I * (t : ℂ))) (dy a1 w) 0 := by
      rw [hda1]; exact ha1d_raw
    have hev : ∀ᶠ t : ℝ in nhds 0, V.2.1 (w + Complex.I * (t : ℂ)) = U.2.1 (w + Complex.I * (t : ℂ)) + a1 (w + Complex.I * (t : ℂ)) := by
      have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 := by fun_prop
      exact hc.eventually (by simpa only [Complex.ofReal_zero, mul_zero, add_zero] using h1_ev)
    exact ((hA1d.add ha1d).congr_of_eventuallyEq hev).deriv
  unfold magB; linarith

end GeoSlowDecay
