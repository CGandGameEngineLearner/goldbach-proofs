import Conjectures.Goldbach.Ogp06LocalLaw.Omit.Count

section
/-! The centered characteristic function. A frequency is allowed to
vary with the scale, for later changes of the smoothing parameter. -/
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Classical Real Topology
namespace OGP.CL

def unit (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)
def centered (w b : ℝ) (j : ℕ) := unit (-w*b) * unit w ^ j
def normal (t : ℝ) := Real.exp (-(t^2/2))
def logPhi (w y : ℝ) := ((unit w - 1) - w*Complex.I) * (y:ℂ)

lemma unit_norm (t : ℝ) : ‖unit t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma unit_zero : unit 0 = 1 := by simp [unit]

lemma unit_add (t s : ℝ) : unit (t+s) = unit t * unit s := by
  rw [unit,unit,unit,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma center_norm (w b : ℝ) (j : ℕ) : ‖centered w b j‖ = 1 := by
  rw [centered,norm_mul,norm_pow,unit_norm,unit_norm,one_pow,one_mul]

lemma center_eq (w b : ℝ) (j : ℕ) : centered w b j = unit (w*(j-b)) := by
  rw [centered,show unit w ^ j = unit ((j:ℝ)*w) by
    rw [unit,unit,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_nat_mul],
    ← unit_add]
  congr 1
  ring

lemma normal_pos (t : ℝ) : 0 < normal t := Real.exp_pos _

lemma logPhi_eq (w y : ℝ) :
    unit (-w*y) * Complex.exp ((unit w - 1)*y) = Complex.exp (logPhi w y) := by
  rw [unit,← Complex.exp_add,logPhi]
  congr 1
  push_cast
  ring

lemma norm_I (t : ℝ) : ‖(t:ℂ)*Complex.I‖ = |t| := by
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

lemma logPhi_error {y : ℝ} (hy : 0 ≤ y) (w : ℝ) :
    ‖logPhi w y - (Complex.ofReal (-((w*√y)^2/2)))‖ ≤
      |w| * (w*√y)^2 * Real.exp |w| := by
  have hh := Complex.norm_exp_sub_sum_le_norm_mul_exp ((w:ℂ)*Complex.I) 3
  rw [norm_I] at hh
  have he : (∑ m ∈ range 3, ((w:ℂ)*Complex.I)^m / ↑m.factorial) =
      1+w*Complex.I - (w:ℂ)^2/2 := by
    norm_num [sum_range_succ,Nat.factorial,mul_pow,Complex.I_sq]
    ring
  rw [he] at hh
  rw [mul_pow,Real.sq_sqrt hy]
  have ht : logPhi w y - (Complex.ofReal (-(w^2*y/2))) =
      (Complex.exp ((w:ℂ)*Complex.I) - (1+w*Complex.I - (w:ℂ)^2/2)) * (y:ℂ) := by
    rw [logPhi,unit]
    push_cast
    ring
  rw [ht,norm_mul,Complex.norm_real,Real.norm_of_nonneg hy]
  refine (mul_le_mul_of_nonneg_right hh hy).trans_eq ?_
  rw [show |w|^3=|w| * w^2 by rw [pow_succ',sq_abs]]
  ring

lemma continuous_unit : Continuous unit := by unfold unit; fun_prop

lemma approach {f g : ℝ → ℂ} {z : ℂ} (hg : Tendsto g atTop (𝓝 z))
    (he : Tendsto (fun X => ‖f X-g X‖) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 z) := by
  have he' : Tendsto (fun X => f X-g X) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr he
  simpa only [sub_add_cancel,zero_add] using he'.add hg

end OGP.CL
end
end

section
/-! The error from cubic and higher terms vanishes at a central
frequency. Center and frequency may be taken at comparable scales. -/
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Classical Real Topology
namespace OGP.CL

def Frequency (w : ℝ → ℝ) (t : ℝ) : Prop :=
  Tendsto (fun X => w X * √(center X)) atTop (𝓝 t)

variable {w : ℝ → ℝ} {t : ℝ}

lemma Frequency.small (hw : Frequency w t) : Tendsto w atTop (𝓝 0) := by
  have h := (show Tendsto (fun X => w X * √(center X)) atTop (𝓝 t) from hw).div_atTop
    (Real.tendsto_sqrt_atTop.comp center_top)
  refine h.congr' ?_
  filter_upwards [center_top.eventually_gt_atTop 0] with X hx
  exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hx).ne'

lemma Frequency.weighted (hw : Frequency w t) :
    Tendsto (fun X => |w X| * Real.log (center X)) atTop (𝓝 0) := by
  have h₁ := (show Tendsto (fun X => w X * √(center X)) atTop (𝓝 t) from hw).abs
  have h₂ := (log_over_power (by norm_num : (0:ℝ)<1/2)).comp center_top
  have h := h₁.mul h₂
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [center_top.eventually_gt_atTop 0] with X hx
  change |w X * √(center X)| * (Real.log (center X)/center X^(1/2:ℝ)) = _
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),← Real.sqrt_eq_rpow]
  field_simp

lemma Frequency.near (hw : Frequency w t) :
    Tendsto (fun X => ‖unit (w X) - 1‖) atTop (𝓝 0) := by
  have h := (continuous_unit.continuousAt.tendsto.comp hw.small)
  rw [unit_zero] at h
  exact tendsto_iff_norm_sub_tendsto_zero.mp h

lemma Frequency.weighted_error (hw : Frequency w t) (C : ℝ) :
    Tendsto (fun X => ‖unit (w X)-1‖ * (C*Real.log (center X))) atTop (𝓝 0) := by
  suffices Tendsto (fun X => ‖unit (w X)-1‖*Real.log (center X)) atTop (𝓝 0) by
    simpa only [mul_zero,mul_left_comm C] using this.const_mul C
  have ht := hw.weighted.const_mul 2
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [center_top.eventually_ge_atTop 1] with X hx
    exact mul_nonneg (norm_nonneg _) (Real.log_nonneg hx)
  filter_upwards [center_top.eventually_ge_atTop 1,hw.small.abs.eventually
    (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with X hx hw'
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hx)
  unfold unit
  have he := Complex.norm_exp_sub_one_le (x := (w X:ℂ)*Complex.I)
    ((norm_I _).le.trans (le_of_lt hw'))
  rwa [norm_I] at he

lemma Frequency.gaussian (hw : Frequency w t) :
    Tendsto (fun X => Complex.exp (logPhi (w X) (center X))) atTop (𝓝 (normal t:ℂ)) := by
  have hs := (show Tendsto (fun X => w X * √(center X)) atTop (𝓝 t) from hw)
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (((hs.pow 2).div_const 2).neg)
  have he := (hw.small.abs.mul (hs.pow 2)).mul hw.small.abs.rexp
  rw [abs_zero,zero_mul,zero_mul] at he
  have hu : Tendsto (fun X => logPhi (w X) (center X)) atTop (𝓝 (Complex.ofReal (-(t^2/2)))) := by
    refine approach ht (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he)
    filter_upwards [center_top.eventually_ge_atTop 0] with X hx
    exact logPhi_error hx (w X)
  simpa only [normal,Complex.ofReal_exp] using hu.cexp

end OGP.CL
end
end

section
/-! The central limit under the damped positive sample. -/
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Classical Real Topology
namespace OGP.CL

def trimCount (N : ℕ) (h : ℤ) (n : ℕ) := trim N h (index h n)
def centeredSum (A : Sample) (F : ℕ → ℕ) (w b : ℝ) :=
  A.valC (fun n => centered w b (F n))

variable {w : ℝ → ℝ} {t X D M : ℝ} {A : Sample} {N k : ℕ} {h : ℤ}
    {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}

lemma centeredSum_eq (A : Sample) (F : ℕ → ℕ) (w b : ℝ) :
    centeredSum A F w b = unit (-w*b) * A.valC (fun n => unit w ^ F n) :=
  A.valC_mul _ _

def err (D w X : ℝ) (A : Sample) :=
  ‖unit w - 1‖ * (lossConstant D * Real.log (center X)) +
  (2*A.total * Real.exp (-(center X)) + 1/levelAt X +
    A.total*(4*center X/Real.log X + 2*(‖unit w - 1‖ * (11*Real.log (center X)))))

lemma sum_bd (s : Setup N h X) (ha : AP N (levelAt X) A) (hf : Fits X A)
    (hd : A.total ≤ D) {w : ℝ} (hu : ‖unit w-1‖ ≤ 1)
    (hb : ‖unit w-1‖*(11*Real.log (center X)) ≤ 1) :
    ‖centeredSum A (trimCount N h) w (center X) -
      A.total * Complex.exp (logPhi w (center X))‖ ≤ err D w X A := by
  rw [centeredSum_eq,← logPhi_eq,mul_left_comm (A.total:ℂ),← mul_sub,norm_mul,unit_norm,one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (s.restore ha hf hd (unit_norm _)) (s.estimate ha hf (unit_norm _) hu le_rfl hb))

lemma e_limit : Tendsto (fun X : ℝ => Real.exp (-(center X))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp center_top)

lemma l_limit : Tendsto (fun X : ℝ => 4*center X/Real.log X) atTop (𝓝 0) := by
  have h := ((log_over_power (s := 1) zero_lt_one).comp Real.tendsto_log_atTop).const_mul 4
  simpa only [Function.comp_def,Real.rpow_one,center,← mul_div_assoc,mul_zero] using h

lemma err_limit {A : ℝ → Sample} (hA : Tendsto (fun X => (A X).total) atTop (𝓝 M))
    (hw : Frequency w t) (D : ℝ) :
    Tendsto (fun X => err D (w X) X (A X)) atTop (𝓝 0) := by
  have h₁ := (hA.const_mul 2).mul e_limit
  have h₂ : Tendsto (fun X => 1/levelAt X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop level_top
  have h₃ := hA.mul (l_limit.add ((hw.weighted_error 11).const_mul 2))
  simpa only [err,mul_zero,add_zero] using
    (hw.weighted_error (lossConstant D)).add ((h₁.add h₂).add h₃)

theorem smooth (f : Form N k χ a) (hh : h ≠ 0)
    (hm : Tendsto (fun X => (Grid.dataAt k a X).total) atTop (𝓝 M)) (hw : Frequency w t) :
    Tendsto (fun X => centeredSum (Grid.dataAt k a X) (trimCount N h) (w X) (center X))
      atTop (𝓝 ((M:ℂ) * normal t)) := by
  obtain ⟨D,_,hD⟩ := Grid.total_limit f.wave
  have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp hm).mul hw.gaussian
  refine approach ht (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (err_limit (A := Grid.dataAt k a) hm hw D))
  filter_upwards [setup f.level hh,Grid.distribution f,hw.near.eventually
    (gt_mem_nhds zero_lt_one),(hw.weighted_error 11).eventually (gt_mem_nhds zero_lt_one)]
    with X s ha hu hb
  exact sum_bd s ha (grid_fits k a s.one.le) (hD X (zero_lt_one.trans s.one))
    (le_of_lt hu) (le_of_lt hb)

end OGP.CL
end
end

section
/-! Bounded dilations change the central parameter by a vanishing amount. -/
noncomputable section
open Finset Filter OGP.Gain.Pairs
open scoped Classical Real Topology
namespace OGP.CL

def freq (t X : ℝ) := t/√(center X)
def probe (F : ℕ → ℕ) (t X : ℝ) (n : ℕ) := centered (freq t X) (center X) (F n)

lemma probe_norm (F : ℕ → ℕ) (t X : ℝ) (n : ℕ) : ‖probe F t X n‖ = 1 :=
  center_norm _ _ _

lemma probe_zero (F : ℕ → ℕ) (X : ℝ) (n : ℕ) : probe F 0 X n = 1 := by
  simp [probe,freq,centered,unit_zero]

variable {c M : ℝ} {N k : ℕ} {h : ℤ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}

lemma scaled_top (hc : 0 < c) : Tendsto (fun X : ℝ => c*X) atTop atTop :=
  tendsto_id.const_mul_atTop hc

lemma scale_diff (hc : 0 < c) : Tendsto (fun X : ℝ => center (c*X)-center X) atTop (𝓝 0) := by
  have ht : Tendsto (fun X : ℝ => Real.log c/Real.log X + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using
      ((tendsto_const_nhds (x := Real.log c)).div_atTop Real.tendsto_log_atTop).add_const 1
  have h := ht.log one_ne_zero
  rw [Real.log_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1,(scaled_top hc).eventually_gt_atTop 1] with X hx hu
  have hp := Real.log_pos hx
  have hp' := Real.log_pos hu
  rw [center,center,← Real.log_div hp'.ne' hp.ne',Real.log_mul hc.ne' (zero_lt_one.trans hx).ne',add_div,
    div_self hp.ne']

lemma scale_ratio (hc : 0 < c) :
    Tendsto (fun X : ℝ => √(center X)/√(center (c*X))) atTop (𝓝 1) := by
  have ht := (scale_diff hc).div_atTop (center_top.comp (scaled_top hc))
  have hu := (ht.const_sub 1).sqrt
  rw [sub_zero,Real.sqrt_one] at hu
  refine hu.congr' ?_
  filter_upwards [center_top.eventually_ge_atTop 0,(center_top.comp
    (scaled_top hc)).eventually_gt_atTop 0] with X hx h
  change 0 < center (c*X) at h
  change √(1-(center (c*X)-center X)/center (c*X)) = _
  rw [sub_div,div_self h.ne',sub_sub_cancel,Real.sqrt_div hx]

lemma scaled_freq (t : ℝ) (hc : 0 < c) : Frequency (fun X => freq t (c*X)) t := by
  have hh := (scale_ratio hc).const_mul t
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards with X
  unfold freq
  ring

lemma recenter (A : Sample) (F : ℕ → ℕ) (w b y : ℝ) :
    centeredSum A F w b = unit (-w*(b-y)) * centeredSum A F w y := by
  rw [centeredSum_eq,centeredSum_eq,← mul_assoc,← unit_add,
    show -w*(b-y) + -w*y = -w*b by ring]

theorem smooth_scale (f : Form N k χ a) (hh : h ≠ 0)
    (hm : Tendsto (fun X => (Grid.dataAt k a X).total) atTop (𝓝 M)) (t : ℝ) (hc : 0 < c) :
    Tendsto (fun X => (Grid.dataAt k a (X/c)).valC (probe (trimCount N h) t X))
      atTop (𝓝 ((M:ℂ)*normal t)) := by
  have hw := scaled_freq t hc
  have h₁ := smooth f hh hm hw
  have h₂ := continuous_unit.continuousAt.tendsto.comp (hw.small.neg.mul (scale_diff hc))
  rw [neg_zero,zero_mul,unit_zero] at h₂
  have ht := (h₂.mul h₁).comp (tendsto_id.atTop_div_const hc)
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards with X
  change unit (-freq t (c*(X/c))*(center (c*(X/c))-center (X/c))) *
    centeredSum _ _ (freq t (c*(X/c))) (center (X/c)) = _
  rw [mul_div_cancel₀ _ hc.ne',← recenter]
  rfl

end OGP.CL
end
end
