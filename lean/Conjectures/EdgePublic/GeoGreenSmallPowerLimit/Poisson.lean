import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.PoissonBasic

noncomputable section
namespace GLim.Tri.PS

open MeasureTheory
open scoped Real FourierTransform SchwartzMap

lemma b_pos : 0 < b := by unfold b; positivity
lemma b_sq : b^2 = 3/4 := by
  rw [b,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

def coord (x y : ℝ) : ℂ := ⟨x+y/2,b*y⟩

lemma coord_int (p : ℤ × ℤ) : coord p.1 p.2 = L p := by
  apply Complex.ext <;> simp [coord,L] <;> ring

lemma coord_sq (x y : ℝ) : ‖coord x y‖^2 = x^2+x*y+y^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change (x+y/2)*(x+y/2) + b*y*(b*y) = _
  rw [show b*y*(b*y) = b^2*y^2 by ring,b_sq]
  ring

lemma dual_coords (p : ℤ × ℤ) :
    (dual p).re = p.1 ∧ (dual p).im = ((p.2:ℝ) - (p.1:ℝ)/2)/b := by simp [dual]

lemma dual_sq (p : ℤ × ℤ) :
    ‖dual p‖^2 = (4/3:ℝ) * ((p.1 : ℝ)^2 - (p.1:ℝ)*p.2 + (p.2:ℝ)^2) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, (dual_coords p).1,
    (dual_coords p).2, ← sq, ← sq, div_pow, b_sq]
  ring

lemma coord_lower (x y : ℝ) : x^2 + y^2 ≤ 2 * ‖coord x y‖^2 := by
  rw [coord_sq]; nlinarith [sq_nonneg (x+y)]

lemma dual_lower (p : ℤ × ℤ) : (p.1 : ℝ)^2 + (p.2:ℝ)^2 ≤ 2 * ‖dual p‖^2 := by
  rw [dual_sq]; nlinarith [sq_nonneg ((p.1:ℝ) - p.2)]

lemma wt_bound {x y r : ℝ} (h : x^2 + y^2 ≤ 2 * r^2) :
    (1 + x^2)*(1 + y^2) ≤ 4 * (1 + r^4) := by
  have h₁ : 2*x^2*y^2 ≤ (x^2 + y^2)^2 := by nlinarith [sq_nonneg (x^2),sq_nonneg (y^2)]
  have h₂ := pow_le_pow_left₀ (by positivity) h 2
  nlinarith [sq_nonneg (r^2-1)]

lemma wt_bound' {x y r s C : ℝ} (hs : 0 ≤ s)
    (h : x^2 + y^2 ≤ 2 * r^2) (hb : (1 + r^4)*s ≤ C) :
    s ≤ 4*C * wt x * wt y := by
  rw [wt,wt,← div_eq_mul_inv,← div_eq_mul_inv,← div_mul_eq_div_div]
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right (wt_bound h) hs, hb]

lemma schwartz_majorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : 𝓢(ℂ, E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℂ) (x y : ℝ), x^2 + y^2 ≤ 2 * ‖z‖^2 →
      ‖f z‖ ≤ C * wt x * wt y := by
  let S := SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 4 0 f
  have hs (z : ℂ) : (1 + ‖z‖^4)*‖f z‖ ≤ S := by
    rw [add_mul,one_mul]
    exact add_le_add (f.norm_le_seminorm ℝ z) (f.norm_pow_mul_le_seminorm ℝ 4 z)
  have h₀ : 0 ≤ S := le_trans (by positivity) (hs 0)
  exact ⟨4*S,by positivity,fun z _ _ h => wt_bound' (norm_nonneg _) h (hs z)⟩

lemma summable_L {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : 𝓢(ℂ, E)) : Summable fun p => f (L p) := by
  obtain ⟨C,_,hc⟩ := schwartz_majorant f
  exact summable_prod_wt C fun p => hc _ _ _ (by rw [← coord_int]; exact coord_lower _ _)

lemma summable_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : 𝓢(ℂ, E)) : Summable fun p => f (dual p) := by
  obtain ⟨C,_,hc⟩ := schwartz_majorant f
  exact summable_prod_wt C fun p => hc _ _ _ (dual_lower p)

lemma integral_coord {f : ℂ → ℂ} (hf : Integrable f) :
    (∫ y : ℝ, ∫ x : ℝ, f (coord x y)) = b⁻¹ • (∫ z, f z) := by
  let F (p : ℝ × ℝ) := f (Complex.measurableEquivRealProd.symm p)
  have hi : Integrable F ((volume : Measure ℝ).prod volume) :=
    Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable hf
  have he : (∫ z, f z) = ∫ y : ℝ, ∫ x : ℝ, F (x,y) :=
    (Complex.volume_preserving_equiv_real_prod.symm.integral_comp' f).symm.trans
      (integral_prod_symm _ hi)
  rw [he]
  have h := Measure.integral_comp_mul_left (fun y : ℝ => ∫ x : ℝ, F (x,y)) b
  rw [abs_of_pos (inv_pos.mpr b_pos)] at h
  refine Eq.trans ?_ h
  exact integral_congr_ae (.of_forall fun y => integral_add_right_eq_self
    (fun x : ℝ => F (x,b*y)) (y/2))

lemma inner_eq (z w : ℂ) : inner ℝ z w = z.re*w.re + z.im*w.im := by
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  change (w * star z).re = _
  simp [Complex.mul_re]
  ring

lemma pairing (p : ℤ × ℤ) (x y : ℝ) :
    inner ℝ (coord x y) (dual p) = x*p.1 + y*p.2 := by
  rw [inner_eq,(dual_coords p).1,(dual_coords p).2]
  change (x+y/2)*_ + b*y*_ = _
  have hb := b_pos
  field_simp
  ring

def integrand (f : ℂ → ℂ) (w z : ℂ) :=
  Complex.exp (↑(-2 * π * inner ℝ z w) * Complex.I) * f z

lemma integrand_int {f : ℂ → ℂ} (hf : Integrable f) (w : ℂ) : Integrable (integrand f w) := by
  have hc : Continuous fun z : ℂ => Complex.exp (↑(-2 * π * inner ℝ z w) * Complex.I) := by
    fun_prop
  refine hf.norm.mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [integrand,norm_mul,Complex.norm_exp]
  simp

lemma row_eq {f : ℂ → ℂ} (hf : Integrable f) (p : ℤ × ℤ) :
    𝓕 (row (fun x y => f (coord x y)) p.1) p.2 = b⁻¹ • 𝓕 f (dual p) := by
  rw [Real.fourier_eq' f]
  change _ = b⁻¹ • ∫ z, integrand f (dual p) z
  rw [← integral_coord (integrand_int hf _), phase_integral]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change phase _ y * 𝓕 (fun x => f (coord x y)) (p.1:ℝ) = _
  rw [phase_integral,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← mul_assoc,phase,phase,← Complex.exp_add,integrand,pairing]
  push_cast
  ring_nf

theorem poisson_fn {f : ℂ → ℂ} (hc' : Continuous f) (hi : Integrable f)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (z : ℂ) (x y : ℝ), x^2 + y^2 ≤ 2 * ‖z‖^2 →
      ‖f z‖ ≤ C * wt x * wt y)
    (hs' : Summable fun p => 𝓕 f (dual p)) :
    (∑' p, f (L p)) = b⁻¹ • ∑' p, 𝓕 f (dual p) := by
  let F (x y : ℝ) := f (coord x y)
  have hr (p : ℤ × ℤ) : 𝓕 (row F p.1) p.2 = b⁻¹ • 𝓕 f (dual p) :=
    row_eq hi p
  have hs : Summable fun p : ℤ × ℤ => 𝓕 (row F p.1) p.2 :=
    (hs'.const_smul (b⁻¹)).congr fun p => (hr p).symm
  have hc (x y : ℝ) : coord x y = (x:ℂ) + y * ((1:ℂ)/2 + Complex.I*b) := by
    apply Complex.ext <;> simp [coord] <;> ring
  have hx (y : ℝ) : Continuous fun x => F x y := by
    unfold F
    simp_rw [hc]
    fun_prop
  have hy (x : ℝ) : Continuous (F x) := by
    change Continuous (fun y => f (coord x y))
    simp_rw [hc]
    fun_prop
  have he := ps_two hx hy hC (fun x y => h _ x y (coord_lower x y)) hs
  simp_rw [hr,tsum_const_smul''] at he
  simpa only [F,coord_int] using he

theorem poisson (f : 𝓢(ℂ, ℂ)) :
    (∑' p, f (L p)) = b⁻¹ • ∑' p, 𝓕 f (dual p) := by
  obtain ⟨C,hC,h⟩ := schwartz_majorant f
  exact poisson_fn f.continuous f.integrable hC h (summable_dual (𝓕 f))

end GLim.Tri.PS
end

noncomputable section
namespace GLim.Tri

open MeasureTheory
open scoped Real FourierTransform SchwartzMap

def FT (f : ℂ → ℝ) (w : ℂ) :=
  ∫ z : ℂ, f z * Real.cos (2*π*(z.re*w.re+z.im*w.im))

def thetaSum (v : ℝ) : ℝ := ∑' p : ℤ × ℤ, Real.exp (-v*‖L p‖^2)

def asSchwartz (f : ℂ → ℝ) (h : ContDiff ℝ ⊤ f)
    (h' : ∀ j k : ℕ, ∃ C : ℝ, ∀ z : ℂ, (1+‖z‖)^k*‖iteratedFDeriv ℝ j f z‖ ≤ C) :
    𝓢(ℂ, ℝ) where
  toFun := f
  smooth' := h.of_le le_top
  decay' := by
    intro k j
    obtain ⟨C,hC⟩ := h' j k
    exact ⟨C,fun z => (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z)
      (by linarith : ‖z‖ ≤ 1+‖z‖) k) (norm_nonneg _)).trans (hC z)⟩

def complexify (f : 𝓢(ℂ, ℝ)) : 𝓢(ℂ, ℂ) := f.postcompCLM Complex.ofRealCLM

theorem re_fourier (f : 𝓢(ℂ, ℝ)) (w : ℂ) :
    (𝓕 (complexify f) w).re = FT f w := by
  change (𝓕 (complexify f : ℂ → ℂ) w).re = _
  rw [Real.fourier_eq']
  change Complex.reCLM (∫ z, PS.integrand (complexify f) w z) = _
  rw [← Complex.reCLM.integral_comp_comm (PS.integrand_int (complexify f).integrable w)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [PS.integrand,complexify,SchwartzMap.postcompCLM_apply,Complex.ofRealCLM_apply,
    Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.exp_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_one,add_zero,
    Real.exp_zero,one_mul,PS.inner_eq]
  rw [neg_mul,neg_mul,Real.cos_neg,mul_comm]

theorem poisson_real (f : 𝓢(ℂ, ℝ)) :
    (∑' p, f (L p)) = (∑' p, FT f (dual p)) / b := by
  have he := congrArg Complex.re (PS.poisson (complexify f))
  rw [Complex.re_tsum (PS.summable_L _), Complex.smul_re,
    Complex.re_tsum (PS.summable_dual _)] at he
  simp only [re_fourier,smul_eq_mul] at he
  rw [div_eq_inv_mul]
  exact he

theorem poisson_special (f : 𝓢(ℂ, ℝ)) (v : ℝ)
    (hL : ∀ p, p ≠ (0,0) → f (L p) = Real.exp (-v * ‖L p‖^2))
    (hd : ∀ p, p ≠ (0,0) → FT f (dual p) = 0) :
    Summable (fun p => Real.exp (-v * ‖L p‖^2)) ∧
    FT f 0 / b - f 0 = thetaSum v - 1 := by
  let w : ℤ × ℤ → ℝ := fun p => if p = (0,0) then 1-f 0 else 0
  have h0 : L (0,0) = 0 := by simp [L]
  have hd0 : dual (0,0) = 0 := by simp [dual]
  have hw : HasSum w (1-f 0) := by
    exact hasSum_ite_eq ((0,0) : ℤ × ℤ) (1-f 0)
  have hg : (fun p => Real.exp (-v * ‖L p‖^2)) = (fun p => f (L p)) + w := by
    ext p
    by_cases h : p = (0,0)
    · simp [h,h0,w]
    simp [w,h,hL p h]
  have he := poisson_real f
  rw [tsum_eq_single (f := fun p => FT f (dual p)) (0,0) hd,hd0] at he
  unfold thetaSum
  rw [hg]
  constructor
  · exact (PS.summable_L f).add hw.summable
  change _ = (∑' p, (f (L p) + w p)) - 1
  rw [Summable.tsum_add (PS.summable_L f) hw.summable,he,hw.tsum_eq]
  ring

theorem aux_poisson (ha : aux) {v : ℝ} (hv : 0 < v) :
    ∃ f : 𝓢(ℂ, ℝ), (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧
      (∀ z, f z ≤ Real.exp (-v * ‖z‖^2)) ∧ (∀ w, 0 ≤ FT f w) ∧
      Summable (fun p => Real.exp (-v * ‖L p‖^2)) ∧ FT f 0 / b - f 0 = thetaSum v - 1 := by
  obtain ⟨f,hs,hd,hr,hf,hL,hft,hdual⟩ := ha v hv
  exact ⟨asSchwartz f hs hd,hr,hf,hft,poisson_special (asSchwartz f hs hd) v hL hdual⟩

namespace PS

lemma gaussian_decay {v : ℝ} (hv : 0 < v) (z : ℂ) :
    (1 + ‖z‖^4) * Real.exp (-v * ‖z‖^2) ≤ 1 + 4/v^2 := by
  have ht : 0 ≤ v*‖z‖^2 := by positivity
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),add_mul,one_mul]
  have he : v*‖z‖^2/2 ≤ Real.exp (v*‖z‖^2/2) := by
    linarith [Real.add_one_le_exp (v*‖z‖^2/2)]
  have hh := pow_le_pow_left₀ (by positivity) he 2
  rw [sq (Real.exp _),← Real.exp_add,add_halves] at hh
  have hl : ‖z‖^4 ≤ 4/v^2 * Real.exp (v*‖z‖^2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < v^2)]
    linarith
  exact add_le_add (Real.one_le_exp_iff.mpr ht) hl

def cg (v : ℝ) (z : ℂ) := (Real.exp (-v*‖z‖^2) : ℂ)

lemma cg_eq (v : ℝ) :
    cg v = fun z => Complex.exp (-(v:ℂ)*(‖z‖:ℂ)^2) := by
  funext z
  simp [cg,Complex.ofReal_exp]

lemma cg_int {v : ℝ} (hv : 0 < v) : Integrable (cg v) := by
  rw [cg_eq]
  simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < (v:ℂ).re from hv) 0 (0:ℂ)

lemma cg_transform {v : ℝ} (hv : 0 < v) (w : ℂ) :
    𝓕 (cg v) w = ((π/v * Real.exp (-(π^2/v)*‖w‖^2) : ℝ) : ℂ) := by
  rw [cg_eq,fourier_gaussian_innerProductSpace (show 0 < (v:ℂ).re from hv),
    Complex.finrank_real_complex]
  push_cast
  rw [div_self (by norm_num : (2:ℂ) ≠ 0),Complex.cpow_one]
  congr 2
  ring

lemma cg_bound {v : ℝ} (hv : 0 < v) (z : ℂ) (x y : ℝ)
    (h : x^2 + y^2 ≤ 2 * ‖z‖^2) :
    ‖cg v z‖ ≤ 4*(1+4/v^2) * wt x * wt y := by
  rw [cg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact wt_bound' (Real.exp_pos _).le h (gaussian_decay hv _)

end PS

lemma gaussian_dual_summable {v : ℝ} (hv : 0 < v) :
    Summable fun p => Real.exp (-v * ‖dual p‖^2) := by
  refine PS.summable_prod_wt (4*(1+4/v^2)) fun p => ?_
  simpa only [PS.cg,Complex.norm_real] using PS.cg_bound hv (dual p) _ _ (PS.dual_lower p)

lemma gaussian_summable {v : ℝ} (hv : 0 < v) :
    Summable fun p => Real.exp (-v * ‖L p‖^2) := by
  refine PS.summable_prod_wt (4*(1+4/v^2)) fun p => ?_
  rw [← PS.coord_int]
  simpa only [PS.cg,Complex.norm_real] using
    PS.cg_bound hv (PS.coord p.1 p.2) _ _ (PS.coord_lower p.1 p.2)

theorem poisson_gaussian {v : ℝ} (hv : 0 < v) :
    thetaSum v = π/(b*v) * ∑' p, Real.exp (-(π^2/v)*‖dual p‖^2) := by
  have hs : Summable fun p => 𝓕 (PS.cg v) (dual p) := by
    simp_rw [PS.cg_transform hv]
    exact Complex.ofRealCLM.summable
      ((gaussian_dual_summable (by positivity : 0 < π^2/v)).mul_left _)
  have he := PS.poisson_fn (f := PS.cg v) (by unfold PS.cg; fun_prop)
    (PS.cg_int hv) (by positivity) (PS.cg_bound hv) hs
  simp_rw [PS.cg_transform hv,PS.cg,← Complex.ofReal_tsum,tsum_mul_left,Complex.real_smul,
    ← Complex.ofReal_mul] at he
  unfold thetaSum
  exact (Complex.ofReal_injective he).trans (by ring)

lemma dual_ge {p : ℤ × ℤ} (hp : p ≠ (0,0)) : 1 ≤ 2 * ‖dual p‖^2 := by
  refine le_trans ?_ (PS.dual_lower p)
  have hs (k : ℤ) (hk : k ≠ 0) : 1 ≤ (k : ℝ)^2 :=
    (one_le_sq_iff_one_le_abs _).mpr (by exact_mod_cast Int.one_le_abs hk)
  by_cases h : p.1 = 0
  · have h' : p.2 ≠ 0 := fun h' => hp (Prod.ext h h')
    linarith [hs _ h',sq_nonneg (p.1:ℝ)]
  linarith [hs _ h,sq_nonneg (p.2:ℝ)]

lemma dual_pos {p : ℤ × ℤ} (hp : p ≠ (0,0)) : 0 < ‖dual p‖ := by
  by_contra! hh
  have h' := le_antisymm hh (norm_nonneg _)
  have h := dual_ge hp
  rw [h'] at h
  norm_num at h

lemma D_summable :
    Summable fun p : ℤ × ℤ => if p = (0,0) then 0 else 1/(b^2*‖dual p‖^4) := by
  refine PS.summable_prod_wt (4*(5/b^2)) fun p => ?_
  by_cases h : p = (0,0)
  · rw [ite_eq_left h,norm_zero]
    have hx := PS.wt_pos (p.1:ℝ)
    have hy := PS.wt_pos (p.2:ℝ)
    positivity
  have hp := dual_pos h
  have hb := PS.b_pos
  rw [ite_eq_right h,Real.norm_of_nonneg (by positivity)]
  apply PS.wt_bound' (by positivity) (PS.dual_lower p)
  have he := pow_le_pow_left₀ zero_le_one (dual_ge h) 2
  field_simp
  linarith

end GLim.Tri
end

noncomputable section
namespace GLim.Tri
open MeasureTheory Set
open scoped Real

lemma D_pos : 0 < D := by
  unfold D
  refine div_pos (D_summable.tsum_pos (fun p => ?_) (1,0) ?_) (by positivity)
  · split <;> positivity
  · rw [ite_eq_right (by simp : ((1,0) : ℤ × ℤ) ≠ (0,0))]
    have := dual_pos (p := (1,0)) (by simp)
    have hb := PS.b_pos
    positivity

def profile (v : ℝ) := π/(8*b*v) * (thetaSum (v/2) - 2*π/(b*v))

namespace PS

lemma inv_integral {a : ℝ} (ha : 0 < a) :
    (∫ v : ℝ in Ioi 0, Real.exp (-(a / v)) / v^3) = (1/a)^2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2) ha
  rw [Real.Gamma_two,mul_one,Real.rpow_two] at h
  simp only [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one] at h
  refine Eq.trans ?_ h
  rw [← integral_comp_rpow_Ioi (fun t : ℝ => t * Real.exp (-(a*t)))
    (by norm_num : (-1:ℝ) ≠ 0)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
  have hv' : 0 < v := hv
  rw [show (-1:ℝ)-1 = -2 by norm_num,Real.rpow_neg hv'.le,Real.rpow_two,
    Real.rpow_neg_one,← div_eq_mul_inv a v,smul_eq_mul,abs_neg,abs_one,one_mul]
  field_simp

def term (p : ℤ × ℤ) (v : ℝ) : ℝ :=
  if p = (0,0) then 0 else π^2/(4*b^2) * (Real.exp (-(2*π^2*‖dual p‖^2/v)) / v^3)

def coeff (p : ℤ × ℤ) : ℝ := if p = (0,0) then 0 else 1/(b^2*‖dual p‖^4)

lemma term_integral (p : ℤ × ℤ) :
    (∫ v in Ioi 0, term p v) = coeff p / (4*π^2) / 4 := by
  by_cases hp : p = (0,0)
  · simp [term,coeff,hp]
  have hd := dual_pos hp
  have hb := b_pos
  simp only [term,coeff,ite_eq_right hp]
  rw [integral_const_mul,inv_integral (by positivity)]
  field_simp
  ring

lemma term_int (p : ℤ × ℤ) : IntegrableOn (term p) (Ioi 0) := by
  by_cases hp : p = (0,0)
  · have hz : term p = fun _ => 0 := funext fun _ => ite_eq_left hp
    rw [hz]; exact integrable_zero _ _ _
  by_contra h
  have he := term_integral p
  rw [integral_undef h,coeff,ite_eq_right hp] at he
  have hd := dual_pos hp
  have hb := b_pos
  exact (ne_of_gt (by positivity : 0 < 1/(b^2*‖dual p‖^4)/(4*π^2)/4)) he.symm

lemma profile_eq {v : ℝ} (hv : 0 < v) : profile v / v = ∑' p, term p v := by
  have hs := gaussian_dual_summable (by positivity : 0 < π^2/(v/2))
  have h0 : dual (0,0) = 0 := by simp [dual]
  rw [profile,poisson_gaussian (by positivity : 0 < v/2),hs.tsum_eq_add_tsum_ite (0,0)]
  simp only [h0,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    Real.exp_zero]
  rw [show π/(b*(v/2)) = 2*π/(b*v) by ring, mul_add,mul_one,add_sub_cancel_left,
    ← mul_assoc,div_eq_mul_inv _ v, mul_right_comm,← tsum_mul_left]
  refine tsum_congr fun p => ?_
  by_cases hp : p = (0,0)
  · simp [term,hp]
  rw [ite_eq_right hp,term,ite_eq_right hp,show -(π^2/(v/2))*‖dual p‖^2 =
    -(2*π^2*‖dual p‖^2/v) by ring]
  ring

lemma term_summable : Summable (fun p => ∫ v in Ioi 0, ‖term p v‖) := by
  refine ((D_summable.div_const (4*π^2)).div_const 4).congr (fun p => ?_)
  change coeff p / (4*π^2) / 4 = _
  rw [← term_integral p]
  refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
  have : 0 < v := hv
  exact (Real.norm_of_nonneg (show 0 ≤ term p v by unfold term; split <;> positivity)).symm

end PS

theorem profile_integral :
    (∫ v : ℝ in Ioi 0, profile v / v) = D / 4 := by
  have hi := integral_tsum_of_summable_integral_norm PS.term_int PS.term_summable
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi (fun v hv => PS.profile_eq hv)) ?_
  rw [← hi]
  simp_rw [PS.term_integral,tsum_div_const]
  rfl

theorem profile_int : IntegrableOn (fun v => profile v / v) (Ioi 0) := by
  by_contra h
  have he := profile_integral
  rw [integral_undef h] at he
  exact (ne_of_gt (div_pos D_pos (by norm_num : (0:ℝ) < 4))) he.symm

end GLim.Tri
end
