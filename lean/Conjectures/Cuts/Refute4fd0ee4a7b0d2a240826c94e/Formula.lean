import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Weight

/- Apply the real explicit formula of Pv06 twice to obtain a complex twisted prime sum. -/
noncomputable section
namespace Quarter
open MeasureTheory Complex Set ComplexConjugate
open scoped Classical FourierTransform ArithmeticFunction.vonMangoldt
open Conjectures.TriangleLogSaving.Pv06.ExplicitKernel
open AnalyticNumberTheory.RiemannZeta

lemma line_integrable {f : ℝ → ℝ} (hc : Continuous (lineWeight f)) (hs : HasCompactSupport (lineWeight f))
    {Q : ℝ} (hq : 0 ≤ Q) (hb : ∀ t, ‖linefun f t‖ ≤ Q / (1+|t|)^2) :
    Integrable (linefun f) := by
  have hi : Integrable (lineWeight f) := hc.integrable_of_hasCompactSupport hs
  have hF : Continuous (𝓕 (lineWeight f)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  have hC : Continuous (linefun f) := by
    have he : linefun f = fun t : ℝ => 𝓕 (lineWeight f) (-t) :=
      funext fun t => (linefun_eq f t).trans (Real.fourierInv_eq_fourier_neg _ _)
    rw [he]
    exact hF.comp continuous_neg
  refine (shape_integrable.const_mul Q).mono' hC.aestronglyMeasurable ?_
  filter_upwards [] with t
  apply (hb t).trans
  rw [div_eq_mul_inv,←Real.rpow_two,←Real.rpow_neg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by linarith [abs_nonneg t]) (by norm_num : -(2:ℝ) ≤ -(4/3:ℝ))) hq

lemma explicit_real (Z : ZetaZeroEnumeration) {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (h0 : f 0 = 0) {Q : ℝ} (hQ : 0 ≤ Q) (hb : ∀ t, ‖linefun f t‖ ≤ Q / (1+|t|)^2) :
    Summable (primeTerm f) ∧
    Summable (fun n => physicalPole f (Z.zero n)) ∧
    Summable (fun n => physicalPole f (trivialZetaZero n)) ∧
    (∑' n, primeTerm f n) = physicalPole f 1 -
      (∑' n, physicalPole f (Z.zero n)) - ∑' n, physicalPole f (trivialZetaZero n) := by
  have hC : Continuous (lineWeight f) := (continuous_ofReal.comp hf).mul (by fun_prop)
  have hS : HasCompactSupport (lineWeight f) :=
    (hs.comp_left (g:=Complex.ofReal) ofReal_zero).mul_right
  have hi : Integrable (lineWeight f) := hC.integrable_of_hasCompactSupport hS
  have hq := line_integrable hC hS hQ hb
  exact ⟨(primeSide hC hi hq).summable,compare_L1 Z hC hi hq h0 Q hQ hb⟩

lemma dual_line {X : ℝ} (hX : 1 ≤ X) {s : ℂ} (hs : 0 ≤ s.re) :
    (∀ t, ‖linefun (pulse X s) t‖ ≤ lineCt X s / (1+|t|)^2) ∧
    (∀ t, ‖linefun (quadr X s) t‖ ≤ lineCt X s / (1+|t|)^2) := by
  have hh (t : ℝ) : ‖V X (conj s) (line t+1/2)‖ ≤ lineCt X s / (1+|t|)^2 := by
    have h := line_bound hX (s:=conj s) (by simpa using hs) t
    simpa [lineCt] using h
  constructor
  · intro t
    rw [linefun,pulse_lap,norm_mul,norm_inv,Complex.norm_ofNat]
    apply (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity : 0 ≤ (2:ℝ)⁻¹)).trans
    linarith [line_bound hX hs t,hh t]
  · intro t
    rw [linefun,quadr_lap,norm_mul,norm_inv,norm_mul,norm_I,mul_one,Complex.norm_ofNat]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by positivity : 0 ≤ (2:ℝ)⁻¹)).trans
    linarith [line_bound hX hs t,hh t]

def mang (X : ℝ) (s : ℂ) (n : ℕ) :=
  ((Λ n * win (Real.log n - Real.log X):ℝ):ℂ) * (n:ℂ)^(-s)

lemma combine_arith (X : ℝ) (s : ℂ) (n : ℕ) :
    primeTerm (pulse X s) n + primeTerm (quadr X s) n * I = mang X s n := by
  by_cases hn : n = 0
  · simp [mang,primeTerm,hn,ArithmeticFunction.map_zero]
  have hn0 : (0:ℝ) < n := by positivity
  have he : Complex.exp ((1/2-s)*(Real.log n:ℂ)) = (Real.sqrt n:ℂ) * (n:ℂ)^(-s) := by
    have hreal : Complex.exp (1/2*(Real.log n:ℂ)) = (Real.sqrt n:ℂ) := by
      rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hn0,ofReal_exp]
      push_cast; ring_nf
    rw [←hreal,Complex.cpow_def_of_ne_zero (by exact_mod_cast hn : (n:ℂ) ≠ 0),
      ←Complex.ofReal_natCast, ←ofReal_log hn0.le, ←Complex.exp_add]
    congr 1; ring
  have hz : (Real.sqrt n:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn0).ne'
  have hw : (pulse X s (Real.log n) : ℂ) + (quadr X s (Real.log n) : ℂ) * I =
      (win (Real.log n-Real.log X):ℂ) * ((Real.sqrt n:ℂ) * (n:ℂ)^(-s)) := by
    rw [pulse,quadr,re_add_im,wave,he]
  simp only [primeTerm,hn,↓reduceIte,ofReal_div,ofReal_mul,mang]
  field_simp
  linear_combination (Λ n : ℂ) * hw

lemma explicit_twist (Z : ZetaZeroEnumeration) {X : ℝ} (hX : 1 ≤ X) {s : ℂ} (hs : 0 ≤ s.re) :
    Summable (mang X s) ∧
    Summable (fun n => V X s (Z.zero n)) ∧
    Summable (fun n => V X s (trivialZetaZero n)) ∧
    (∑' n, mang X s n) = V X s 1 -
      (∑' n, V X s (Z.zero n)) - ∑' n, V X s (trivialZetaZero n) := by
  have hf := wave_cont X s
  have hc := wave_compact X s
  have h0 := wave_early hX s (le_refl 0)
  have hq : 0 ≤ lineCt X s := by unfold lineCt; positivity
  obtain ⟨hr,hi⟩ := dual_line hX hs
  obtain ⟨pr,zr,tr,er⟩ := explicit_real Z (f:=pulse X s) (continuous_re.comp hf)
    (hc.comp_left (g:=Complex.re) rfl) (by simp [pulse,h0]) hq hr
  obtain ⟨pi,zi,ti,ei⟩ := explicit_real Z (f:=quadr X s) (continuous_im.comp hf)
    (hc.comp_left (g:=Complex.im) rfl) (by simp [quadr,h0]) hq hi
  refine ⟨(pr.add (pi.mul_right I)).congr (combine_arith X s),
    (zr.add (zi.mul_right I)).congr (fun n => combine_physical hX s (Z.zero n)),
    (tr.add (ti.mul_right I)).congr (fun n => combine_physical hX s (trivialZetaZero n)),?_⟩
  simp_rw [←combine_arith,←combine_physical hX]
  rw [pr.tsum_add (pi.mul_right I),zr.tsum_add (zi.mul_right I),tr.tsum_add (ti.mul_right I),
    tsum_mul_right,tsum_mul_right,tsum_mul_right,er,ei]
  ring
end Quarter
