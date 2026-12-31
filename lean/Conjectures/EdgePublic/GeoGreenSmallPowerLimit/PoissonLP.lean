import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Poisson

noncomputable section
namespace GLim.Tri.LP

open MeasureTheory Filter Topology
open scoped Real FourierTransform SchwartzMap ComplexConjugate

def arg (z w : ℂ) := 2*π*(inner ℝ w z)
def gauss (R : ℝ) (w : ℂ) := Real.exp (-(π^2*R^2)*‖w‖^2)

lemma arg_cont (z : ℂ) : Continuous (arg z) := by unfold arg; fun_prop
lemma gauss_cont (R : ℝ) : Continuous (gauss R) := by unfold gauss; fun_prop

lemma cos_transform {g : ℂ → ℝ} (hi : Integrable (fun w => (g w : ℂ))) (z : ℂ) :
    (𝓕 (fun w => (g w : ℂ)) z).re = ∫ w, g w * Real.cos (arg z w) := by
  rw [Real.fourier_eq']
  change Complex.reCLM (∫ w, PS.integrand (fun w => (g w:ℂ)) z w) = _
  rw [← Complex.reCLM.integral_comp_comm (PS.integrand_int hi z)]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [PS.integrand,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.exp_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,mul_one,add_zero,Real.exp_zero,one_mul,arg]
  rw [neg_mul,neg_mul,Real.cos_neg,mul_comm]

variable {f : 𝓢(ℂ, ℝ)}

theorem fourier_real (hr : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) (w : ℂ) :
    𝓕 (complexify f) w = (FT f w:ℂ) := by
  apply Complex.ext
  · exact re_fourier f w
  rw [Complex.ofReal_im,← Complex.conj_eq_iff_im]
  have he : 𝓕 (complexify f) w = ∫ z, PS.integrand (complexify f) w z :=
    Real.fourier_eq' (complexify f : ℂ → ℂ) w
  rw [he,← integral_conj,← integral_neg_eq_self (PS.integrand (complexify f) w)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp [PS.integrand,complexify,hr (-z) z (norm_neg _),inner_neg_left,← Complex.exp_conj]
  left
  congr 1
  rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  ring

lemma ft_cont (f : 𝓢(ℂ, ℝ)) : Continuous (FT f) := by
  have hc : Continuous (fun w => (𝓕 (complexify f) w).re) :=
    Complex.continuous_re.comp (𝓕 (complexify f)).continuous
  simpa only [re_fourier] using hc

lemma ft_int (f : 𝓢(ℂ, ℝ)) : Integrable (FT f) := by
  have h0 : Integrable (fun x => 𝓕 (complexify f) x) := (𝓕 (complexify f)).integrable
  have hi := Complex.reCLM.integrable_comp h0
  change Integrable (fun w => FT f w)
  simpa only [Function.comp_def,Complex.reCLM_apply,re_fourier] using hi

lemma ft_bd (f : 𝓢(ℂ, ℝ)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ w, |FT f w - FT f 0| ≤ M := by
  let S := SchwartzMap.seminorm ℝ 0 0 (𝓕 (complexify f))
  have h (w : ℂ) : |FT f w| ≤ S := by
    rw [← re_fourier]
    exact (Complex.abs_re_le_norm _).trans (SchwartzMap.norm_le_seminorm ℝ _ _)
  exact ⟨S+S,add_nonneg ((abs_nonneg _).trans (h 0)) ((abs_nonneg _).trans (h 0)),
    fun w => (abs_sub _ _).trans (add_le_add (h w) (h 0))⟩

theorem inversion (hr : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) (z : ℂ) :
    (∫ w, FT f w * Real.cos (arg z w)) = f z := by
  have he : (fun w => (FT f w:ℂ)) = 𝓕 (complexify f : ℂ → ℂ) :=
    funext fun w => (fourier_real hr w).symm
  have hi : Integrable (fun w => (FT f w:ℂ)) := by
    rw [he]
    exact (𝓕 (complexify f)).integrable
  rw [← cos_transform hi,he]
  have h := (complexify f).continuous.fourierInv_fourier_eq (complexify f).integrable
    (𝓕 (complexify f)).integrable
  have e := congrFun h (-z)
  rw [Real.fourierInv_eq_fourier_neg,neg_neg] at e
  rw [e]
  exact hr _ _ (norm_neg _)

lemma gauss_int {R : ℝ} (hR : 0 < R) : Integrable (gauss R) := by
  have hi := Complex.reCLM.integrable_comp (PS.cg_int (by positivity : 0 < π^2*R^2))
  unfold gauss
  simpa only [Function.comp_def,Complex.reCLM_apply,PS.cg,Complex.ofReal_re] using hi

lemma gauss_transform {R : ℝ} (hR : 0 < R) (z : ℂ) :
    (∫ w, gauss R w * Real.cos (arg z w)) =
      1/(π*R^2) * Real.exp (-‖z‖^2 / R^2) := by
  have hi : Integrable (fun w => (gauss R w : ℂ)) :=
    PS.cg_int (by positivity : 0 < π^2*R^2)
  rw [← cos_transform hi]
  change (𝓕 (PS.cg (π^2*R^2)) z).re = _
  rw [PS.cg_transform (by positivity),Complex.ofReal_re]
  congr 1
  · field_simp
  congr 1
  field_simp

lemma gauss_sq_int {R : ℝ} (hR : 0 < R) :
    Integrable (fun w => gauss R w^2) ∧
    (∫ w, gauss R w^2) = 1/(2*π*R^2) := by
  have h (w : ℂ) : gauss R w^2 = Real.exp (-(2*π^2*R^2)*‖w‖^2) := by
    rw [gauss,sq,← Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  have hv : 0 < 2*π^2*R^2 := by positivity
  constructor
  · have hi := Complex.reCLM.integrable_comp (PS.cg_int hv)
    simpa only [Function.comp_def,Complex.reCLM_apply,PS.cg,Complex.ofReal_re] using hi
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hv,Complex.finrank_real_complex]
  norm_num
  field_simp

def err (f : 𝓢(ℂ, ℝ)) (R : ℝ) (w : ℂ) := gauss R w * |FT f w - FT f 0|

lemma err_int (f : 𝓢(ℂ, ℝ)) {R : ℝ} (hR : 0 < R) : Integrable (err f R) := by
  obtain ⟨M,_,hM⟩ := ft_bd f
  refine ((gauss_int hR).mul_const M).mono' (Continuous.aestronglyMeasurable ?_) ?_
  · exact (gauss_cont R).mul ((ft_cont f).sub continuous_const).abs
  · filter_upwards with w
    have hp : 0 ≤ gauss R w := (Real.exp_pos _).le
    rw [err,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM w) hp

def scaledErr (f : 𝓢(ℂ, ℝ)) (R : ℝ) (w : ℂ) := gauss 1 w * |FT f (R⁻¹ • w) - FT f 0|

lemma scaled_cont (f : 𝓢(ℂ, ℝ)) (R : ℝ) : Continuous (scaledErr f R) := by
  have hc : Continuous (fun w : ℂ => R⁻¹ • w) := by fun_prop
  have ht : Continuous (fun w : ℂ => FT f (R⁻¹ • w)) := (ft_cont f).comp' hc
  unfold scaledErr
  exact (gauss_cont 1).mul (ht.sub continuous_const).abs

lemma scaled_lim_pt (f : 𝓢(ℂ, ℝ)) (w : ℂ) :
    Tendsto (fun R => scaledErr f R w) atTop (𝓝 0) := by
  have h : Tendsto (fun R : ℝ => R⁻¹ • w) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const w
  have h' := (((ft_cont f).tendsto 0 |>.comp h).sub_const (FT f 0)).abs
  simpa [scaledErr,Function.comp_def] using h'.const_mul (gauss 1 w)

lemma scaled_lim (f : 𝓢(ℂ, ℝ)) :
    Tendsto (fun R => ∫ w, scaledErr f R w) atTop (𝓝 0) := by
  obtain ⟨M,_,hM⟩ := ft_bd f
  have ht : Tendsto (fun R => ∫ w, scaledErr f R w) atTop (𝓝 (∫ _w : ℂ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := scaledErr f) (f := fun _ => 0) _
      (.of_forall fun R => (scaled_cont f R).aestronglyMeasurable)
      (.of_forall fun R => .of_forall fun w => ?_)
      ((gauss_int zero_lt_one).mul_const M) (.of_forall (scaled_lim_pt f))
    have hp : 0 ≤ gauss 1 w := (Real.exp_pos _).le
    unfold scaledErr
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM _) hp
  simpa only [integral_zero] using ht

lemma err_lim (f : 𝓢(ℂ, ℝ)) :
    Tendsto (fun R => R^2 * ∫ w, err f R w) atTop (𝓝 0) := by
  have ht := scaled_lim f
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have he : scaledErr f R = fun w => err f R (R⁻¹ • w) := by
    funext w
    unfold scaledErr err gauss
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    congr 2
    field_simp
  rw [he,Measure.integral_comp_inv_smul_of_nonneg volume _ hR.le,Complex.finrank_real_complex,
    smul_eq_mul]

variable {n : ℕ}
def wave (I : Finset (Fin n)) (z : Fin n → ℂ) (c : Fin n → ℝ) (w : ℂ) :=
  ∑ i ∈ I, c i * Real.cos (arg (z i) w)
def energy (I : Finset (Fin n)) (z : Fin n → ℂ) (c : Fin n → ℝ) (w : ℂ) :=
  ∑ i ∈ I, ∑ j ∈ I, c i * c j * Real.cos (arg (z i - z j) w)

variable (I : Finset (Fin n)) (z : Fin n → ℂ) (c : Fin n → ℝ)

lemma wave_le (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (w : ℂ) :
    |wave I z c w| ≤ I.card := by
  unfold wave
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ I, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (hc i).1]
      exact (mul_le_of_le_one_right (hc i).1 (Real.abs_cos_le_one _)).trans (hc i).2
    _ = _ := by simp

lemma wave_sq_le (w : ℂ) : wave I z c w ^ 2 ≤ energy I z c w := by
  let S := ∑ i ∈ I, c i * Real.sin (arg (z i) w)
  have h : energy I z c w = wave I z c w^2 + S^2 := by
    unfold energy wave S
    simp only [sq,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    simp only [arg,inner_sub_right,mul_sub,Real.cos_sub]
    ring
  rw [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma int_cos {g : ℂ → ℝ} (hg : Integrable g) (z : ℂ) :
    Integrable (fun w => g w * Real.cos (arg z w)) := by
  refine hg.norm.mono' (hg.aestronglyMeasurable.mul
    (Real.continuous_cos.comp' (arg_cont z)).aestronglyMeasurable) (.of_forall fun w => ?_)
  rw [norm_mul,Real.norm_eq_abs (Real.cos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

lemma weighted_wave {R : ℝ} (hR : 0 < R) :
    Integrable (fun w => gauss R w * wave I z c w) ∧
    (∫ w, gauss R w * wave I z c w) =
      1/(π*R^2) * ∑ i ∈ I, c i * Real.exp (-‖z i‖^2 / R^2) := by
  have he (w : ℂ) : gauss R w * wave I z c w =
      ∑ i ∈ I, c i * (gauss R w * Real.cos (arg (z i) w)) := by
    simp only [wave,Finset.mul_sum,mul_left_comm (gauss _ _) (c _)]
  have hi (i : Fin n) := (int_cos (gauss_int hR) (z i)).const_mul (c i)
  simp_rw [he]
  refine ⟨integrable_finsetSum I fun i _ => hi i,?_⟩
  rw [integral_finsetSum I fun i _ => hi i,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,gauss_transform hR,mul_left_comm]

lemma weighted_energy (hr : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) :
    Integrable (fun w => FT f w * energy I z c w) ∧
    (∫ w, FT f w * energy I z c w) = ∑ i ∈ I, ∑ j ∈ I, c i * c j * f (z i - z j) := by
  have he (w : ℂ) : FT f w * energy I z c w =
      ∑ i ∈ I, ∑ j ∈ I, (c i * c j) * (FT f w * Real.cos (arg (z i-z j) w)) := by
    simp only [energy,Finset.mul_sum,mul_left_comm (FT f _) (c _ * c _)]
  have hi (i j : Fin n) := (int_cos (ft_int f) (z i-z j)).const_mul (c i*c j)
  have hj (i : Fin n) := integrable_finsetSum I fun j _ => hi i j
  simp_rw [he]
  refine ⟨integrable_finsetSum I fun i _ => hj i,?_⟩
  rw [integral_finsetSum I fun i _ => hj i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum I fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,inversion hr]

lemma scalar {T A u M E q r : ℝ} (hA : 0 ≤ A) (hu : |u| ≤ M) (hE : u^2 ≤ E)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 ≤ r) :
    2*r*T * (q*u) - r^2*T * q^2 - (2*r*M+r^2)*(q*|A-T|) ≤ A * E := by
  let d := 2*r*q*u-r^2*q^2
  have hd : |d| ≤ (2*r*M+r^2)*q := by
    unfold d
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*r*q),abs_of_nonneg (by positivity : 0 ≤ r^2*q^2)]
    linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*r*q),
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hq hq1) (sq_nonneg r)]
  have he : (T-A)*d ≤ |A-T| *((2*r*M+r^2)*q) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_sub_comm T A]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  have hs : d ≤ E := by unfold d; nlinarith only [hE,sq_nonneg (u-r*q)]
  unfold d at he hs
  linarith only [he,mul_le_mul_of_nonneg_left hs hA]

lemma weighted_lower (hr : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) (hft : ∀ w, 0 ≤ FT f w)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) {R : ℝ} (hR : 0 < R) {r : ℝ} (hr' : 0 ≤ r) :
    2*r*FT f 0 * (1/(π*R^2) * ∑ i ∈ I, c i * Real.exp (-‖z i‖^2 / R^2)) -
      r^2*FT f 0 * (1/(2*π*R^2)) - (2*r*I.card+r^2)*(∫ w, err f R w) ≤
        ∑ i ∈ I, ∑ j ∈ I, c i * c j * f (z i-z j) := by
  obtain ⟨hi,he⟩ := weighted_energy I z c hr
  obtain ⟨hw,hw'⟩ := weighted_wave I z c hR
  obtain ⟨hg,hg'⟩ := gauss_sq_int hR
  have hw1 := hw.const_mul (2*r*FT f 0)
  have hg1 := hg.const_mul (r^2*FT f 0)
  have hd := (err_int f hR).const_mul (2*r*I.card+r^2)
  rw [← he,← hw',← hg',← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub hw1 hg1,← integral_sub (hw1.sub' hg1) hd]
  refine integral_mono ((hw1.sub' hg1).sub' hd) hi fun w => ?_
  exact scalar (hft w) (wave_le I z c hc w) (wave_sq_le I z c w)
    (show 0 ≤ gauss R w from (Real.exp_pos _).le)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity : 0 ≤ π^2*R^2)) (sq_nonneg ‖w‖))) hr'

theorem lower (hr : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) (hft : ∀ w, 0 ≤ FT f w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ n : ℕ,
      ∀ (I : Finset (Fin n)) (z : Fin n → ℂ) (c : Fin n → ℝ),
      (∀ i, 0 ≤ c i ∧ c i ≤ 1) →
      2 * FT f 0 / b * (∑ i ∈ I, c i * Real.exp (-‖z i‖^2 / R^2)) -
        π * R^2 * FT f 0 / (2*b^2) - ((I.card:ℝ) + R^2)*ε ≤
        ∑ i ∈ I, ∑ j ∈ I, c i * c j * f (z i-z j) := by
  have hb := PS.b_pos
  have h₁ : ∀ᶠ R in atTop, (2*(π/b))*(R^2 * ∫ w, err f R w) ≤ ε := by
    have h := (err_lim f).const_mul (2*(π/b))
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds hε)
  have h₂ : ∀ᶠ R in atTop, (π/b)^2*(R^2 * ∫ w, err f R w) ≤ ε := by
    have h := (err_lim f).const_mul ((π/b)^2)
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds hε)
  obtain ⟨R₀,h₀⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and (h₁.and h₂))
  refine ⟨R₀,(h₀ R₀ le_rfl).1,?_⟩
  intro R hR n I z c hc
  obtain ⟨hp,h₁',h₂'⟩ := h₀ R hR
  let r := (π/b)*R^2
  have ht : 2*r*FT f 0 * (1/(π*R^2)) = 2*FT f 0 / b := by
    unfold r
    field_simp
  have hs : r^2*FT f 0 * (1/(2*π*R^2)) = π * R^2 * FT f 0 / (2*b^2) := by
    unfold r
    field_simp
  refine le_trans ?_ (weighted_lower I z c hr hft hc hp (show 0 ≤ r by unfold r; positivity))
  rw [← mul_assoc (2*r*FT f 0),ht,hs]
  refine sub_le_sub_left ?_ _
  unfold r
  linarith only [mul_le_mul_of_nonneg_left h₁' (Nat.cast_nonneg (α := ℝ) I.card),
    mul_le_mul_of_nonneg_left h₂' (sq_nonneg R)]

end GLim.Tri.LP

namespace GLim.Tri

open Filter Topology MeasureTheory
open scoped Real

lemma thetaSum_cont {v : ℝ} (hv : 0 < v) : ContinuousAt thetaSum v := by
  suffices ContinuousOn thetaSum (Set.Ici (v/2)) from
    this.continuousAt (le_mem_nhds (by linarith : v/2 < v))
  unfold thetaSum
  refine continuousOn_tsum (fun p => by fun_prop)
    (gaussian_summable (by positivity : 0 < v/2)) ?_
  intro p x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hx) (sq_nonneg _)

lemma profile_cont {v : ℝ} (hv : 0 < v) : ContinuousAt profile v := by
  have hb := PS.b_pos
  have h : ContinuousAt (fun t => thetaSum (t/2)) v :=
    (thetaSum_cont (by positivity : 0 < v/2)).comp' (f := fun t : ℝ => t/2)
      (by fun_prop)
  unfold profile
  exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
    (by change (8*b*v:ℝ) ≠ 0; positivity)).mul
    (h.sub (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (by change (b*v:ℝ) ≠ 0; positivity)))

lemma profile_nonneg {v : ℝ} (hv : 0 < v) : 0 ≤ profile v := by
  have he := PS.profile_eq hv
  rw [← div_mul_cancel₀ (profile v) hv.ne',he]
  exact mul_nonneg (tsum_nonneg fun p => by unfold PS.term; split <;> positivity) hv.le

end GLim.Tri
end
