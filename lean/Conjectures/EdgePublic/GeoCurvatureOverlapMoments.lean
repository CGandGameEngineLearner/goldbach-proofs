import Mathlib
noncomputable section
open MeasureTheory
namespace COV31

def R (t : ℝ) (z : ℂ) : ℝ := Real.exp (-t-‖z‖^2/(4*t))/(4*Real.pi*t)

def W (a b : ℂ) (s : ℝ) : ℝ := Real.exp (-s-‖a-b‖^2/(4*s))/(4*Real.pi)

def weight (i : Bool) (z : ℂ) : ℝ := if i then z.im^2 else 1

def gauss (v : ℝ) (m z : ℂ) : ℝ :=
  Real.exp (-(1/(4*v))*‖z-m‖^2)/(4*Real.pi*v)

def moment (i : Bool) (v : ℝ) (m : ℂ) : ℝ := if i then m.im^2+2*v else 1

def joint (i : Bool) (a b : ℂ) (t u : ℝ) (z : ℂ) : ℝ :=
  weight i z * R t (z-a) * R u (z-b)

def value (i : Bool) (a b : ℂ) (t u : ℝ) : ℝ :=
  (W a b (t+u)/(t+u)) *
    (if i then ((u*a.im + t*b.im)/(t+u))^2 + 2*(t*u/(t+u)) else 1)

def slope (a b : ℂ) := (a.im^2+a.im*b.im+b.im^2)/3

def target (i : Bool) (a b : ℂ) (s : ℝ) :=
  if i then slope a b * W a b s + (s*W a b s)/3 else W a b s

abbrev μ : Measure ℝ := volume.restrict (Set.Ioi 0)
end COV31
end



noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal Real
namespace COV31

theorem real_sq_moment (u : ℝ) (s : ℝ≥0) (hs : s ≠ 0) :
    (∫ x : ℝ, gaussianPDFReal u s x * x ^ 2) = u ^ 2 + (s : ℝ) := by
  have h := variance_eq_sub (memLp_id_gaussianReal' (μ := u) (v := s) 2 (by norm_num))
  rw [variance_id_gaussianReal] at h
  change (s : ℝ) = (∫ x : ℝ, x ^ 2 ∂gaussianReal u s) -
    (∫ x : ℝ, x ∂gaussianReal u s) ^ 2 at h
  rw [integral_id_gaussianReal, integral_gaussianReal_eq_integral_smul hs] at h
  simpa only [smul_eq_mul, add_comm] using sub_eq_iff_eq_add.mp h.symm

theorem complexProd (f g : ℝ → ℝ) :
    (∫ z : ℂ, f z.re * g z.im) = (∫ x : ℝ, f x) * ∫ y : ℝ, g y := by
  have h := Complex.volume_preserving_equiv_real_prod.integral_comp'
    (fun p : ℝ × ℝ => f p.1 * g p.2)
  exact h.trans (integral_prod_mul (μ := volume) (ν := volume) f g)

theorem gauss_fac (v : ℝ) (hv : 0 < v) (m z : ℂ) :
    let s : ℝ≥0 := ⟨2 * v, by positivity⟩
    gauss v m z = gaussianPDFReal m.re s z.re * gaussianPDFReal m.im s z.im := by
  intro s
  have e : -(1 / (4 * v)) * ‖z - m‖ ^ 2 =
      -(z.re - m.re) ^ 2 / (2 * s) + -(z.im - m.im) ^ 2 / (2 * s) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    change _ = _ / (2 * (2 * v)) + _ / (2 * (2 * v))
    ring
  unfold gauss gaussianPDFReal
  rw [e, Real.exp_add, mul_mul_mul_comm (Real.sqrt _ )⁻¹, ← sq, inv_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 2 * π * (s : ℝ))]
  change _ = (2 * π * (2 * v))⁻¹ * _
  ring

theorem moments (i : Bool) (v : ℝ) (hv : 0 < v) (m : ℂ) :
    Integrable (fun z => weight i z * gauss v m z) ∧
    (∫ z : ℂ, weight i z * gauss v m z) = moment i v m := by
  let s : ℝ≥0 := ⟨2 * v, by positivity⟩
  have hs : s ≠ 0 := by
    apply ne_of_gt
    change (0 : ℝ) < 2 * v
    positivity
  let g := fun x : ℝ => gaussianPDFReal m.im s x * (if i then x ^ 2 else 1)
  have hg : (∫ x : ℝ, g x) = moment i v m := by
    cases i
    · simpa [g, moment] using integral_gaussianPDFReal_eq_one m.im hs
    · exact real_sq_moment m.im s hs
  have hint : (∫ z : ℂ, weight i z * gauss v m z) = moment i v m := by
    calc
      _ = ∫ z : ℂ, gaussianPDFReal m.re s z.re * g z.im := by
        apply integral_congr_ae
        filter_upwards with z
        have fac : gauss v m z = gaussianPDFReal m.re s z.re * gaussianPDFReal m.im s z.im :=
          gauss_fac v hv m z
        rw [fac]
        unfold weight g
        ring
      _ = moment i v m := by
        rw [complexProd (gaussianPDFReal m.re s) g, integral_gaussianPDFReal_eq_one _ hs, hg,
          one_mul]
  refine ⟨Integrable.of_integral_ne_zero ?_, hint⟩
  rw [hint]
  unfold moment
  split <;> positivity

end COV31
end


open MeasureTheory

namespace COV31

theorem conv (mom : ∀ (i : Bool) (v : ℝ), 0 < v → ∀ m : ℂ,
    Integrable (fun z => weight i z * gauss v m z) ∧
    (∫ z : ℂ, weight i z * gauss v m z) = moment i v m)
    (i : Bool) (a b : ℂ) (t u : ℝ) (ht : 0 < t) (hu : 0 < u) :
    Integrable (joint i a b t u) ∧ (∫ z, joint i a b t u z) = value i a b t u := by
  let v := t*u/(t+u)
  let m : ℂ := ⟨(u*a.re+t*b.re)/(t+u), (u*a.im+t*b.im)/(t+u)⟩
  have hv : 0 < v := by unfold v; positivity
  have hexp (z : ℂ) :
      (-t - ‖z-a‖^2/(4*t)) + (-u - ‖z-b‖^2/(4*u)) =
      (-(t+u) - ‖a-b‖^2/(4*(t+u))) + (-(1/(4*v))*‖z-m‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, m, v]
    field_simp
    ring
  have hprod (z : ℂ) : R t (z-a) * R u (z-b) = W a b (t+u)/(t+u) * gauss v m z := by
    unfold R W gauss
    rw [div_mul_div_comm, ← Real.exp_add, hexp, Real.exp_add]
    unfold v
    field_simp
  have hfn : joint i a b t u = fun z => W a b (t+u)/(t+u) * (weight i z * gauss v m z) := by
    funext z
    rw [joint, mul_assoc, hprod, mul_left_comm]
  obtain ⟨hi, he⟩ := mom i v hv m
  rw [hfn]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he]
  rfl

private theorem slice_poly (s A B C : ℝ) (hs : 0 < s) :
    IntegrableOn (fun t => A*t^2+B*t+C) (Set.Ioo 0 s) ∧
    (∫ t in Set.Ioo 0 s, A*t^2+B*t+C) = A*s^3/3 + B*s^2/2 + C*s := by
  have ha : Continuous (fun t : ℝ => A*t^2) := by fun_prop
  have hb : Continuous (fun t : ℝ => B*t) := by fun_prop
  have hab : Continuous (fun t : ℝ => A*t^2+B*t) := ha.add hb
  have hc : Continuous (fun _ : ℝ => C) := continuous_const
  refine ⟨((ha.add hb).add hc).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le,
    intervalIntegral.integral_add (hab.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  norm_num
  ring

theorem slice (i : Bool) (a b : ℂ) (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun t => value i a b t (s-t)) (Set.Ioo 0 s) ∧
    (∫ t in Set.Ioo 0 s, value i a b t (s-t)) = target i a b s := by
  cases i
  · have hfn : (fun t : ℝ => value false a b t (s-t)) = fun _ => W a b s / s := by
      funext t
      simp [value]
    rw [hfn]
    refine ⟨continuous_const.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self, ?_⟩
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    change s * (W a b s / s) = W a b s
    field_simp
  · let A := W a b s / s * ((b.im - a.im)^2 / s^2 - 2/s)
    let B := W a b s / s * (2*a.im*(b.im - a.im)/s + 2)
    let C := W a b s / s * a.im^2
    have hfn : (fun t : ℝ => value true a b t (s-t)) = fun t => A*t^2+B*t+C := by
      funext t
      simp only [value, add_sub_cancel, ite_true, A, B, C]
      field_simp
      ring
    rw [hfn]
    refine ⟨(slice_poly s A B C hs).1, ?_⟩
    rw [(slice_poly s A B C hs).2]
    simp only [target, ite_true, slope, A, B, C]
    field_simp
    ring

end COV31


noncomputable section
open MeasureTheory
namespace COV31

theorem shear (F : ℝ → ℝ → ℝ) (B : ℝ → ℝ) (hf : Measurable (Function.uncurry F))
    (hn : ∀ t u, 0 < t → 0 < u → 0 ≤ F t u) (hb : Integrable B μ)
    (hs : ∀ s : ℝ, 0 < s → IntegrableOn (fun t => F t (s-t)) (Set.Ioo 0 s) ∧
      (∫ t in Set.Ioo 0 s, F t (s-t)) = B s) :
    Integrable (Function.uncurry F) (μ.prod μ) ∧
      (∫ p, Function.uncurry F p ∂(μ.prod μ)) = ∫ s, B s ∂μ := by
  let U := Set.Ioi (0 : ℝ)
  have hU : MeasurableSet U := measurableSet_Ioi
  let G := (U ×ˢ U).indicator (Function.uncurry F)
  let φ (p : ℝ × ℝ) := (p.2, p.1 - p.2)
  let H := G ∘ φ
  let ν : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  have hp : MeasurePreserving φ ν ν := measurePreserving_prod_sub_swap volume volume
  have hg : Measurable G := hf.indicator (hU.prod hU)
  have hh : Measurable H := hg.comp hp.measurable
  have hslice (s : ℝ) :
      (fun t => H (s,t)) = (Set.Ioo 0 s).indicator (fun t => F t (s-t)) := by
    funext t
    simp only [H, Function.comp_apply, G, φ, U, Set.indicator, Set.mem_prod, Set.mem_Ioi,
      Set.mem_Ioo, sub_pos, Function.uncurry_apply_pair]
  have hpos (s t : ℝ) : ‖H (s,t)‖ = H (s,t) := by
    rw [Real.norm_eq_abs]
    apply abs_of_nonneg
    change 0 ≤ (U ×ˢ U).indicator (Function.uncurry F) (t,s-t)
    by_cases hmem : (t,s-t) ∈ U ×ˢ U
    · rw [Set.indicator_of_mem hmem]
      exact hn t (s-t) hmem.1 hmem.2
    · rw [Set.indicator_of_notMem hmem]
  have hsections (s : ℝ) : Integrable (fun t => H (s,t)) ∧
      (∫ t : ℝ, H (s,t)) = U.indicator B s := by
    rw [hslice]
    by_cases h : 0 < s
    · rw [integrable_indicator_iff measurableSet_Ioo, integral_indicator measurableSet_Ioo,
        Set.indicator_of_mem (show s ∈ U from h)]
      exact hs s h
    · rw [Set.Ioo_eq_empty_of_le (le_of_not_gt h),
        Set.indicator_of_notMem (show s ∉ U from h)]
      simp
  have hB : Integrable (U.indicator B) := (integrable_indicator_iff hU).mpr hb
  have hint : Integrable H ν := by
    apply (integrable_prod_iff hh.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun s => (hsections s).1, ?_⟩
    apply hB.congr
    apply Filter.Eventually.of_forall
    intro s
    simp_rw [hpos]
    exact (hsections s).2.symm
  have hi : Integrable G ν := (hp.integrable_comp hg.aestronglyMeasurable).mp hint
  have hmap := integral_map_of_stronglyMeasurable (μ := ν) hp.measurable hg.stronglyMeasurable
  rw [hp.map_eq] at hmap
  rw [show μ.prod μ = ν.restrict (U ×ˢ U) from Measure.prod_restrict U U]
  refine ⟨(integrable_indicator_iff (hU.prod hU)).mp hi, ?_⟩
  calc
    _ = ∫ p, G p ∂ν := (integral_indicator (hU.prod hU)).symm
    _ = ∫ p, H p ∂ν := hmap
    _ = ∫ s : ℝ, ∫ t : ℝ, H (s,t) := integral_prod H hint
    _ = ∫ s : ℝ, U.indicator B s :=
      integral_congr_ae (Filter.Eventually.of_forall fun s => (hsections s).2)
    _ = _ := integral_indicator hU

end COV31
end

noncomputable section
open MeasureTheory
namespace COV31

theorem wint (a b : ℂ) : Integrable (W a b) μ ∧ Integrable (fun s => s*W a b s) μ := by
  have hi : Integrable (fun s => Real.exp (-s)) μ := by
    simpa [μ, IntegrableOn] using Real.GammaIntegral_convergent (show (0:ℝ)<1 by norm_num)
  have hj : Integrable (fun s => Real.exp (-s)*s) μ := by
    simpa [μ, IntegrableOn, show (2:ℝ)-1=1 by norm_num] using
      Real.GammaIntegral_convergent (show (0:ℝ)<2 by norm_num)
  have hb (s : ℝ) (hs : 0 < s) : W a b s ≤ Real.exp (-s)/(4*Real.pi) :=
    div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (sub_le_self _ (by positivity))) (by positivity)
  have hpos (s : ℝ) : 0 ≤ W a b s := by unfold W; positivity
  constructor
  · apply (hi.div_const (4*Real.pi)).mono' (by unfold W; fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (hpos s)]
    exact hb s hs
  · apply (hj.div_const (4*Real.pi)).mono' (by unfold W; fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    change 0 < s at hs
    rw [Real.norm_of_nonneg (mul_nonneg hs.le (hpos s)),mul_comm (Real.exp (-s)),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hb s hs) hs.le

theorem target_int (i : Bool) (a b : ℂ) : Integrable (target i a b) μ := by
  obtain ⟨h1,h2⟩ := wint a b
  cases i
  · exact h1
  · exact (h1.const_mul _).add (h2.div_const _)

theorem value_meas (i : Bool) (a b : ℂ) : Measurable (Function.uncurry (value i a b)) := by
  unfold Function.uncurry value W
  cases i <;> simp <;>
    fun_prop

theorem value_pos (i : Bool) (a b : ℂ) (t u : ℝ) (ht : 0 < t) (hu : 0 < u) :
    0 ≤ value i a b t u := by
  cases i <;> simp [value, W] <;> positivity

def green (z : ℂ) : ℝ := ∫ t, R t z ∂μ

theorem combine (i : Bool) (a b : ℂ)
    (hc : ∀ t u, 0 < t → 0 < u →
      Integrable (joint i a b t u) ∧ (∫ z, joint i a b t u z) = value i a b t u)
    (hi : Integrable (Function.uncurry (value i a b)) (μ.prod μ))
    (he : (∫ p, Function.uncurry (value i a b) p ∂(μ.prod μ)) = ∫ s, target i a b s ∂μ) :
    (∫ z : ℂ, weight i z * green (z-a) * green (z-b)) = ∫ s, target i a b s ∂μ := by
  let F : (ℝ × ℝ) × ℂ → ℝ := fun p => joint i a b p.1.1 p.1.2 p.2
  have hp : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), 0 < p.1 ∧ 0 < p.2 := by
    unfold μ
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  have hm : Measurable F := by
    cases i <;> simp [F,joint,weight,R] <;>
      fun_prop
  have hf : Integrable F ((μ.prod μ).prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [hp] with p h
      exact (hc p.1 p.2 h.1 h.2).1
    · apply hi.congr
      filter_upwards [hp] with p h
      change value i a b p.1 p.2 = _
      rw [← (hc p.1 p.2 h.1 h.2).2]
      apply integral_congr_ae
      filter_upwards with z
      have ht := h.1
      have hu := h.2
      change joint i a b p.1 p.2 z = ‖joint i a b p.1 p.2 z‖
      exact (Real.norm_of_nonneg (by
        cases i <;> simp [joint,weight,R] <;>
          positivity)).symm
  rw [← he]
  calc
    _ = ∫ z : ℂ, ∫ p, F (p,z) ∂(μ.prod μ) := by
      apply integral_congr_ae
      filter_upwards with z
      change _ = ∫ p, (weight i z * R p.1 (z-a))*R p.2 (z-b) ∂(μ.prod μ)
      rw [integral_prod_mul (fun t => weight i z * R t (z-a)) (fun u => R u (z-b)),
        integral_const_mul]
      rfl
    _ = ∫ p, F p ∂((μ.prod μ).prod volume) := (integral_prod_symm F hf).symm
    _ = _ := by
      rw [integral_prod F hf]
      apply integral_congr_ae
      filter_upwards [hp] with p h
      exact (hc p.1 p.2 h.1 h.2).2
end COV31
end




theorem Conjectures.EdgePublic.GeoCurvatureOverlapMoments : (by
  classical
  exact (let G := fun z : ℂ => ∫ t in Set.Ioi (0:ℝ), Real.exp (-t-‖z‖^2/(4*t))/(4*Real.pi*t)
let P := fun a b : ℂ => ∫ z : ℂ, G (z-a)*G (z-b)
let I := fun a b : ℂ => ∫ z : ℂ, z.im^2*G (z-a)*G (z-b)

∀ a b : ℂ, a ≠ b →
 let W := fun s : ℝ => Real.exp (-s-‖a-b‖^2/(4*s))/(4*Real.pi)
 P a b = (∫ s in Set.Ioi (0:ℝ), W s) ∧
 I a b = (a.im^2+a.im*b.im+b.im^2)/3*P a b+(∫ s in Set.Ioi (0:ℝ), s*W s)/3)) := by
  intro G P I a b _ W₀
  have h (i : Bool) :
      (∫ z : ℂ, COV31.weight i z * COV31.green (z-a) * COV31.green (z-b)) =
        ∫ s, COV31.target i a b s ∂COV31.μ := by
    obtain ⟨hi,he⟩ := COV31.shear (COV31.value i a b) (COV31.target i a b)
      (COV31.value_meas i a b) (COV31.value_pos i a b) (COV31.target_int i a b)
      (COV31.slice i a b)
    exact COV31.combine i a b (COV31.conv COV31.moments i a b) hi he
  have hP : P a b = ∫ s, COV31.W a b s ∂COV31.μ := by
    have hx := h false
    simp [COV31.weight,COV31.target] at hx
    exact hx
  refine ⟨hP,?_⟩
  rw [hP]
  have hI := h true
  change I a b = ∫ s, COV31.slope a b * COV31.W a b s +
    (s * COV31.W a b s) / 3 ∂COV31.μ at hI
  obtain ⟨hi,hj⟩ := COV31.wint a b
  rw [MeasureTheory.integral_add (hi.const_mul (COV31.slope a b)) (hj.div_const 3),
    MeasureTheory.integral_const_mul,MeasureTheory.integral_div] at hI
  exact hI
