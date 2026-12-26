import Mathlib
import Conjectures.TriangleLogSaving.Br01.Z08Wave

section PartLp
noncomputable section
namespace Osc
open MeasureTheory
open scoped ENNReal

structure Mom {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (p : ℕ) (f : X → E) (A : ℝ) : Prop where
  pos : 1 ≤ p
  mem : MemLp f p μ
  le : lpNorm f p μ ≤ A

namespace Mom
variable {X E B : Type} [MeasurableSpace X] [NormedAddCommGroup E] [NormedAddCommGroup B]
    {μ : Measure X} {p q : ℕ} {f g : X → E} {h : X → B} {A C : ℝ}

lemma one (hf : Mom μ p f A) : (1:ℝ≥0∞) ≤ p := by exact_mod_cast hf.pos
lemma nn (hf : Mom μ p f A) : 0 ≤ A := lpNorm_nonneg.trans hf.le
lemma weak (hf : Mom μ p f A) (hc : A ≤ C) : Mom μ p f C :=
  ⟨hf.pos,hf.mem,hf.le.trans hc⟩
lemma meas (hf : Mom μ p f A) : AEStronglyMeasurable f μ := hf.mem.aestronglyMeasurable
lemma int [IsFiniteMeasure μ] (hf : Mom μ p f A) : Integrable f μ :=
  hf.mem.integrable hf.one
lemma power_int (hf : Mom μ p f A) : Integrable (fun x => ‖f x‖^p) μ :=
  hf.mem.integrable_norm_pow (by have := hf.pos;omega)

lemma pow_eq (hp : 1 ≤ p) (hm : AEStronglyMeasurable f μ) :
    lpNorm f p μ ^ p = ∫ x, ‖f x‖^p ∂μ := by
  have ht : (p:ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast (show p ≠ 0 by omega))
    (by simp) hm]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  rw [← Real.rpow_mul_natCast (integral_nonneg (fun _ => by positivity)), inv_mul_cancel₀ ht,
    Real.rpow_one]

lemma power (hf : Mom μ p f A) : (∫ x, ‖f x‖^p ∂μ) ≤ A^p := by
  rw [← pow_eq hf.pos hf.meas]
  exact pow_le_pow_left₀ lpNorm_nonneg hf.le _

lemma make (hp : 1 ≤ p) (hA : 0 ≤ A) (hm : AEStronglyMeasurable f μ)
    (hi : Integrable (fun x => ‖f x‖^p) μ)
    (hb : (∫ x, ‖f x‖^p ∂μ) ≤ A^p) : Mom μ p f A := by
  refine ⟨hp, ?_, le_of_pow_le_pow_left₀ (by omega : p ≠ 0) hA ?_⟩
  · apply (integrable_norm_rpow_iff hm (by exact_mod_cast (show p ≠ 0 by omega)) (by simp)).mp
    simpa using hi
  rw [pow_eq hp hm]; exact hb

lemma smaller [IsProbabilityMeasure μ] (hf : Mom μ p f A) (hq : 1 ≤ q) (hqp : q ≤ p) :
    Mom μ q f A := by
  have he : (q:ℝ≥0∞) ≤ p := by exact_mod_cast hqp
  refine ⟨hq,hf.mem.mono_exponent he, ?_⟩
  exact (ENNReal.toReal_mono hf.mem.ne (eLpNorm_le_eLpNorm_of_exponent_le he)).trans hf.le

lemma via (hf : Mom μ p f A) (hh : AEStronglyMeasurable h μ)
    (hb : ∀ᵐ x ∂μ, ‖h x‖ ≤ ‖f x‖) : Mom μ p h A :=
  ⟨hf.pos,hf.mem.of_le hh hb,
    (ENNReal.toReal_mono hf.mem.ne (eLpNorm_mono_ae hh hb)).trans hf.le⟩

lemma add (hf : Mom μ p f A) (hg : Mom μ p g C) :
    Mom μ p (fun x => f x + g x) (A+C) :=
  ⟨hf.pos,hf.mem.add hg.mem,(lpNorm_add_le hf.mem hf.one).trans (add_le_add hf.le hg.le)⟩

lemma sub (hf : Mom μ p f A) (hg : Mom μ p g C) :
    Mom μ p (fun x => f x - g x) (A+C) :=
  ⟨hf.pos,hf.mem.sub hg.mem,(lpNorm_sub_le hf.mem hf.one).trans (add_le_add hf.le hg.le)⟩

lemma smul {𝕜 : Type} [NormedField 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (hf : Mom μ p f A) (c : 𝕜) : Mom μ p (fun x => c • f x) (‖c‖*A) := by
  refine ⟨hf.pos,hf.mem.const_smul c,?_⟩
  change lpNorm (c • f) _ _ ≤ _
  rw [lpNorm_const_smul]
  exact mul_le_mul_of_nonneg_left hf.le (norm_nonneg _)

lemma sum {ι : Type} (s : Finset ι) (F : ι → X → E) (M : ι → ℝ)
    (hp : 1 ≤ p) (hf : ∀ i ∈ s, Mom μ p (F i) (M i)) :
    Mom μ p (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, M i) := by
  have hi := fun i h => (hf i h).mem
  refine ⟨hp,memLp_finsetSum s hi,?_⟩
  rw [show (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, F i by ext; simp]
  exact (lpNorm_sum_le hi (by exact_mod_cast hp)).trans
    (Finset.sum_le_sum fun i h => (hf i h).le)
end Mom
end Osc
end
end PartLp

section PartPower
noncomputable section
namespace Osc
open MeasureTheory Filter
open scoped ENNReal
variable {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
    {μ : Measure X} {ν : Measure Y} {p : ℕ} {f : X → E} {A : ℝ}

lemma lp_nat (hp : 1 ≤ p) (hm : AEStronglyMeasurable f μ)
    (hi : Integrable (fun x => ‖f x‖^p) μ) : MemLp f p μ := by
  apply (integrable_norm_rpow_iff hm (by exact_mod_cast (show p ≠ 0 by omega)) (by simp)).mp
  simpa using hi

lemma integral_power [NormedSpace ℝ E] [IsFiniteMeasure μ] (hp : 1 ≤ p)
    (hm : AEStronglyMeasurable f μ) (hi : Integrable (fun x => ‖f x‖^p) μ) :
    ‖∫ x, f x ∂μ‖^p ≤ (∫ x, ‖f x‖^p ∂μ) * (μ.real Set.univ)^(p-1) := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hq := lp_nat hp hm hi
  have hn : 0 ≤ 1/(1:ℝ≥0∞).toReal-1/(p:ℝ≥0∞).toReal := by
    simpa using sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hp')
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show (1:ℝ≥0∞) ≤ p by exact_mod_cast hp) hm
  have hv := ENNReal.toReal_mono (ENNReal.mul_ne_top hq.ne
    (ENNReal.rpow_ne_top_of_nonneg hn (measure_ne_top μ _))) he
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eLpNorm, toReal_eLpNorm,
    lpNorm_one_eq_integral_norm hm, ENNReal.toReal_one, ENNReal.toReal_natCast] at hv
  apply (pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm f).trans hv) p).trans
  rw [mul_pow, Mom.pow_eq hp hm, ← Real.rpow_mul_natCast ENNReal.toReal_nonneg,
    show (1/1 - 1/(p:ℝ))*p = ((p-1:ℕ):ℝ) by
      rw [Nat.cast_sub hp,Nat.cast_one]
      have ht : (p:ℝ) ≠ 0 := by linarith
      field_simp, Real.rpow_natCast]
  exact le_rfl

lemma Mom.integral_norm [IsProbabilityMeasure μ] (hf : Mom μ p f A) :
    (∫ x, ‖f x‖ ∂μ) ≤ A := by
  have hh := (hf.smaller (q := 1) le_rfl hf.pos).le
  simpa [lpNorm_one_eq_integral_norm hf.meas] using hh

lemma Mom.mean [IsProbabilityMeasure μ] [NormedSpace ℝ E] (hf : Mom μ p f A) :
    ‖∫ x, f x ∂μ‖ ≤ A := (norm_integral_le_integral_norm _).trans hf.integral_norm

lemma Mom.from_mono {g : X → ℝ} (hp : 1 ≤ p) (hA : 0 ≤ A)
    (hm : AEStronglyMeasurable f μ)
    (hi : Integrable g μ) (he : ∀ᵐ x ∂μ, ‖f x‖^p ≤ g x) (hb : (∫ x, g x ∂μ) ≤ A^p) :
    Mom μ p f A := by
  have hj : Integrable (fun x => ‖f x‖^p) μ :=
    hi.mono' ((hm.norm.aemeasurable.pow_const p).aestronglyMeasurable) (he.mono fun x hx => by simpa [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) p)] using hx)
  exact Mom.make hp hA hm hj ((integral_mono_ae hj hi he).trans hb)
end Osc
end
end PartPower

section PartBound
noncomputable section
namespace Osc
open MeasureTheory Filter
namespace Mom
variable {X E H : Type} [MeasurableSpace X] [NormedAddCommGroup E] [NormedAddCommGroup H]
    {μ : Measure X} {p : ℕ} {f : X → E} {g : X → ℝ} {A C : ℝ}

lemma scale_major (hg : Mom μ p g A) (hc : 0 ≤ C) (hm : AEStronglyMeasurable f μ)
    (he : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * g x) : Mom μ p f (C*A) := by
  have hh := hg.smul C
  rw [Real.norm_eq_abs, abs_of_nonneg hc] at hh
  exact hh.via hm (he.mono fun x hx => hx.trans (le_abs_self _))

lemma to_norm (hf : Mom μ p f A) : Mom μ p (fun x => ‖f x‖) A :=
  hf.via hf.meas.norm (Eventually.of_forall fun x => by simp)

lemma from_const [IsProbabilityMeasure μ] (hp : 1 ≤ p) (hA : 0 ≤ A)
    (hm : AEStronglyMeasurable f μ) (he : ∀ᵐ x ∂μ, ‖f x‖ ≤ A) : Mom μ p f A :=
  Mom.from_mono hp hA hm (integrable_const (A^p))
    (he.mono fun x hx => pow_le_pow_left₀ (norm_nonneg _) hx p) (by simp)

lemma via_diff {g : X → E} (hg : Mom μ p g A) (hh : Mom μ p (fun x => f x - g x) C) :
    Mom μ p f (A+C) := by
  simpa using hg.add hh

lemma via_norm (hf : Mom μ p (fun x => ‖f x‖) A) (hm : AEStronglyMeasurable f μ) :
    Mom μ p f A :=
  hf.via hm (Eventually.of_forall fun x => by simp)

lemma const_mul {𝕜 : Type} [NormedField 𝕜] {g : X → 𝕜} (hg : Mom μ p g A) (c : 𝕜) :
    Mom μ p (fun x => c * g x) (‖c‖ * A) := hg.smul c
end Mom
end Osc
end
end PartBound

section PartSymm
noncomputable section
namespace Osc
open Real MeasureTheory Finset

lemma axis_exp {g : ℝ → ℝ} (hg : Continuous g)
    (ha : ∀ t, g (t+1/2) = -g t) {B : ℝ} (hb : ∀ t, |g t| ≤ B) (u : ℝ) :
    (∫ t, exp (u*g t) ∂unitLaw) ≤ exp (u^2 * B^2 / 2) := by
  have he := flip_int (fun x => exp (u*x)) ha
  have hi : Integrable (fun t => exp (u*g t)) unitLaw := unit_int (by fun_prop)
  have hj : Integrable (fun t => exp (u*(-g t))) unitLaw := unit_int (by fun_prop)
  have hh : (∫ t, exp (u*g t) ∂unitLaw) = ∫ t, cosh (u*g t) ∂unitLaw := by
    simp only [cosh_eq,integral_div,integral_add hi
      (show Integrable (fun t => exp (-(u*g t))) unitLaw by simpa using hj)]
    simp only [mul_neg] at he
    rw [he];ring
  rw [hh]
  have hm : (∫ _t, exp (u^2 * B^2 / 2) ∂unitLaw) = exp (u^2 * B^2 / 2) := by simp
  refine le_trans ?_ hm.le
  apply integral_mono (unit_int (by fun_prop)) (integrable_const _)
  intro t
  refine (cosh_le_exp_half_sq _).trans (exp_le_exp.mpr ?_)
  rw [mul_pow]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb t) 2

variable {ι α : Type} [Fintype ι] {s : Finset α} {j : α → ι}
  {g : α → ℝ → ℝ} {B : α → ℝ} {V : ℝ} {p : ℕ}

lemma sum_exp (hj : Set.InjOn j (s:Set α)) (hg : ∀ i ∈ s, Continuous (g i))
    (ha : ∀ i ∈ s, ∀ t, g i (t+1/2) = -g i t)
    (hb : ∀ i ∈ s, ∀ t, |g i t| ≤ B i)
    (hv : (∑ i ∈ s, (B i)^2) ≤ V^2) (u : ℝ) (hu : (u*V)^2 ≤ 2) :
    (∫ x, exp (u * ∑ i ∈ s, g i (x (j i))) ∂cube ι) ≤ 3 := by
  let f (i : α) (t : ℝ) := exp (u*g i t)
  simp only [Finset.mul_sum,Real.exp_sum]
  rw [cube_prod_inj s j hj f]
  apply (prod_le_prod₀ (s := s) (f := fun i => ∫ t, f i t ∂unitLaw)
    (fun i _ => integral_nonneg (fun t => (exp_pos _).le))
    (fun i hi => axis_exp (hg i hi) (ha i hi) (hb i hi) u)).trans
  rw [← Real.exp_sum,← Finset.sum_div,← Finset.mul_sum]
  apply le_trans _ exp_one_lt_three.le
  rw [exp_le_exp,div_le_iff₀ (by norm_num)]
  exact (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
    (by rw [mul_pow] at hu;linarith)

lemma pow_signed {x : ℝ} (hv : 0 < V) (p : ℕ) :
    ‖x‖^p ≤ (V^p * p.factorial) * (exp (V⁻¹*x) + exp ((-V⁻¹)*x)) := by
  have hh := Real.pow_div_factorial_le_exp (|x|/V) (by positivity) p
  have ht : exp (|x|/V) ≤ exp (V⁻¹*x) + exp ((-V⁻¹)*x) := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h,div_eq_inv_mul]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos h,div_eq_inv_mul,neg_mul,mul_neg]
    exact le_add_of_nonneg_left (exp_pos _).le
  have hn := hh.trans ht
  rw [div_pow,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at hn
  rw [Real.norm_eq_abs]
  exact hn.trans_eq (by ring)
end Osc
end
end PartSymm

section PartKhin
noncomputable section
namespace Osc
open MeasureTheory Real Finset
variable {ι α : Type} [Fintype ι] {s : Finset α} {j : α → ι}
  {g : α → ℝ → ℝ} {B : α → ℝ} {V : ℝ} {p : ℕ}

lemma real_khin (hj : Set.InjOn j (s:Set α)) (hg : ∀ i ∈ s, Continuous (g i))
    (ha : ∀ i ∈ s, ∀ t, g i (t+1/2) = -g i t)
    (hb : ∀ i ∈ s, ∀ t, |g i t| ≤ B i)
    (hv : (∑ i ∈ s, (B i)^2) ≤ V^2) (hp : 1 ≤ p) (hV : 0 < V) :
    Mom (cube ι) p (fun x => ∑ i ∈ s, g i (x (j i))) (6*p.factorial*V) := by
  let F (x : ι → ℝ) := ∑ i ∈ s, g i (x (j i))
  have hf : Continuous F := continuous_finsetSum _ fun i hi => (hg _ hi).comp (continuous_apply _)
  let H (u : ℝ) (x : ι → ℝ) := exp (u*F x)
  have hi (u) : Integrable (H u) (cube ι) := cube_int (by unfold H;fun_prop)
  have he : AEStronglyMeasurable F (cube ι) := hf.aestronglyMeasurable
  apply Mom.from_mono hp (by positivity) he
    (((hi V⁻¹).add (hi (-V⁻¹))).const_mul (V^p*p.factorial))
    (Filter.Eventually.of_forall fun x => pow_signed hV p)
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (hi _) (hi _),mul_pow]
  have h₁ : (∫ x, H V⁻¹ x ∂cube ι) ≤ 3 :=
    sum_exp hj hg ha hb hv _ (by rw [inv_mul_cancel₀ hV.ne'];norm_num)
  have h₂ : (∫ x, H (-V⁻¹) x ∂cube ι) ≤ 3 :=
    sum_exp hj hg ha hb hv _ (by rw [neg_mul,inv_mul_cancel₀ hV.ne'];norm_num)
  have h₃ : (1:ℝ) ≤ 6*(p.factorial:ℝ) := by
    have : (1:ℝ) ≤ p.factorial := by exact_mod_cast Nat.factorial_pos p
    linarith
  have hh := pow_le_pow_right₀ h₃ hp
  rw [pow_one] at hh
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by positivity : 0 ≤ V^p*(p.factorial:ℝ))).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hh (pow_nonneg hV.le p)))

def kh (p : ℕ) : ℝ := 12*p.factorial

lemma khin {G : α → ℝ → ℂ} (hj : Set.InjOn j (s:Set α))
    (hg : ∀ i ∈ s, Continuous (G i))
    (ha : ∀ i ∈ s, ∀ t, G i (t+1/2) = -G i t)
    (hb : ∀ i ∈ s, ∀ t, ‖G i t‖ ≤ B i)
    (hv : (∑ i ∈ s, (B i)^2) ≤ V^2) (hp : 1 ≤ p) (hV : 0 < V) :
    Mom (cube ι) p (fun x => ∑ i ∈ s, G i (x (j i))) (kh p * V) := by
  have hr := real_khin (g := fun i t => (G i t).re) hj
    (fun i hi => Complex.continuous_re.comp (hg _ hi))
    (by intro i hi t; rw [ha _ hi];rfl)
    (fun i hi t => (Complex.abs_re_le_norm _).trans (hb i hi t)) hv hp hV
  have hh := real_khin (g := fun i t => (G i t).im) hj
    (fun i hi => Complex.continuous_im.comp (hg _ hi))
    (by intro i hi t; rw [ha _ hi];rfl)
    (fun i hi t => (Complex.abs_im_le_norm _).trans (hb i hi t)) hv hp hV
  apply (hr.to_norm.add hh.to_norm).weak (show _ ≤ kh p * V by unfold kh;linarith) |>.via
  · exact (continuous_finsetSum _ fun i hi =>
      (hg _ hi).comp (continuous_apply _)).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.re_sum,Complex.im_sum]
  simp only [Real.norm_eq_abs]
  exact le_abs_self _
end Osc
end
end PartKhin

section PartWide
noncomputable section
namespace Osc
open Complex Finset
variable {G : ℂ → ℂ} {K r : ℕ} {z s : ℂ}

lemma sqrt_powers (a : ℕ) : Real.sqrt (2^a) = (Real.sqrt 2)^a := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]

lemma Close.wing_le (hz : Close K z) (hg : Rsv.IsLogGamma G) (d : ℕ → ℝ)
    (b : ℝ) (hr : 0 < r) (hs : s = I ∨ s = -I) (k : Bool) :
    ‖wing G K (Real.log K) d b z r s k‖ ≤ height / Real.sqrt r := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ a ∈ powers K r, 2 * Real.exp 17/Real.sqrt r * (Real.sqrt 2)⁻¹ ^ a := by
      refine sum_le_sum fun a ha => ?_
      have hn : r*2^a ∈ Icc 1 K := mem_Icc.mpr ⟨by change 0 < _; positivity,(powers_mem hr).mp ha⟩
      apply (hz.short hg d b hn hs k).trans_eq
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.sqrt_mul (by positivity),sqrt_powers,
        inv_pow,div_mul_eq_div_div,div_eq_mul_inv _ ((Real.sqrt 2)^a)]
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (sum_dyadic _) (by positivity)).trans_eq
      unfold height;ring

lemma Close.row_le (hz : Close K z) (hg : Rsv.IsLogGamma G) (d : ℕ → ℝ)
    (b : ℝ) (hr : 0 < r) (k : Bool) (t : ℝ) :
    ‖row G K (Real.log K) d b z k r t‖ ≤ 2*height/Real.sqrt r := by
  exact (oscillate_le _ _ _).trans
    ((add_le_add (hz.wing_le hg d b hr (Or.inl rfl) k)
      (hz.wing_le hg d b hr (Or.inr rfl) k)).trans_eq (by ring))

lemma harmonic_upper (K : ℕ) :
    (∑ i ∈ Icc 1 K, (i:ℝ)⁻¹) ≤ 1 + Real.log K := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,Rat.cast_natCast] using
    harmonic_le_one_add_log K

lemma all_var (hk : 100 ≤ Real.log K) :
    ∑ r ∈ axes K, (2*height/Real.sqrt r)^2 ≤ (2*height*Real.log K)^2 := by
  simp_rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_eq_mul_inv]
  rw [← mul_sum,mul_pow (2*height) (Real.log K)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hs : axes K ⊆ Icc 1 K := axes_sub.trans (filter_subset _ _)
  exact (sum_le_sum_of_subset_of_nonneg hs (by intros;positivity)).trans
    ((harmonic_upper K).trans (by nlinarith))

lemma Close.total_mom (hz : Close K z) (hg : Rsv.IsLogGamma G)
    (d : ℕ → ℝ) (b : ℝ) (k : Bool) {p : ℕ} (hp : 1 ≤ p) :
    Mom (cube (Fin (K+1))) p (total (axes K) (row G K (Real.log K) d b z k))
      (kh p * (2*height*Real.log K)) := by
  have he : Set.InjOn (ix K) (axes K:Set ℕ) := ix_inj.mono (by exact axes_sub)
  have hh := height_pos
  have hh' : 0 < Real.log K := by linarith [hz.log]
  exact khin (G := row G K (Real.log K) d b z k) he
    (fun i _ => oscillate_cont _ _) (fun i _ => oscillate_neg _ _)
    (fun i hi => hz.row_le hg d b (odds_mem.mp (axes_sub hi)).1 k)
    (all_var hz.log) hp (by positivity)
end Osc
end
end PartWide
