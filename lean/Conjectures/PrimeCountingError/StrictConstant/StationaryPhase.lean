import Mathlib
import Conjectures.PrimeCountingError.StrictConstant.WavePacket

-- Prime-counting error project. Strict coefficient bound under RH.

-- PrimeError.CurvedOutside
section
noncomputable section

open Set Real Filter

open StrictPCE.Oscillatory StrictPCE.Coefficient.Rectangle StrictPCE.Mellin

namespace StrictPCE.Curved

def rate (u v x : ℝ) := u - v/x

def reciprocal (u v : ℝ) : Jet where
  f x := x/(u*x-v)
  d x := -v/(u*x-v)^2
  dd x := 2*u*v/(u*x-v)^3

variable {a b u v x T t : ℝ}

lemma reciprocal_eq (hx : 0 < x) (hn : u*x-v ≠ 0) :
    (reciprocal u v).f x * rate u v x = 1 := by
  change x/(u*x-v) * (u-v/x) = 1
  field_simp
  rw [mul_comm x u,div_self hn]

lemma reciprocal_regular (h : ∀ x ∈ Icc a b, u*x-v ≠ 0) :
    (reciprocal u v).Regular a b := by
  have hd (x : ℝ) : HasDerivAt (fun y => u*y-v) u x := by
    simpa using (((hasDerivAt_id' x).const_mul u).sub_const v)
  constructor
  · intro x hx
    change HasDerivAt (fun y => y/(u*y-v)) (-v/(u*x-v)^2) x
    convert (hasDerivAt_id' x).div (hd x) (h x hx) using 1
    congr 1
    ring
  · intro x hx
    change HasDerivAt (fun y => -v/(u*y-v)^2) (2*u*v/(u*x-v)^3) x
    convert (hasDerivAt_const x (-v)).div ((hd x).pow 2) (pow_ne_zero 2 (h x hx)) using 1
    have hn := h x hx
    simp only [Pi.pow_apply]
    field_simp
    ring
  · exact continuous_const.continuousOn.div
      (((continuous_const.mul continuous_id).sub continuous_const).pow 3).continuousOn
      (fun x hx => pow_ne_zero 3 (h x hx))

def outer (a T t : ℝ) := t ≤ a*T/2 ∨ 2*T ≤ t

theorem separated (ha : 0 < a) (ha' : a < 1) (hT : 0 < T) (ht : outer a T t)
    (hx : x ∈ Icc a 1) :
    a/4 ≤ |T/(T+|t|) * x - t/(T+|t|)| := by
  have hp : 0 < T+|t| := by positivity
  rw [div_mul_eq_mul_div, ← sub_div,abs_div,abs_of_pos hp, le_div_iff₀ hp]
  rcases ht with ht|ht
  · apply le_trans _ (le_abs_self _)
    rcases le_total 0 t with hn|hn
    · rw [abs_of_nonneg hn]
      have he : t ≤ T := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left hx.1 hT.le,
        mul_le_mul_of_nonneg_left he ha.le,ht]
    · rw [abs_of_nonpos hn]
      nlinarith [mul_le_mul_of_nonneg_left hx.1 hT.le]
  · apply le_trans _ (neg_le_abs _)
    rw [abs_of_pos (by linarith : 0 < t)]
    nlinarith [mul_le_mul_of_nonneg_left hx.2 hT.le]

def box (a : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  ((Icc 0 1 ×ˢ Icc (-1) 1) ×ˢ Icc a 1) ∩
    {z | a/4 ≤ |z.1.1*z.2-z.1.2|}

lemma compact_box (a : ℝ) : IsCompact (box a) :=
  ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (by fun_prop))

lemma box_mem (ha : 0 < a) (ha' : a < 1) (hT : 0 < T) (ht : outer a T t)
    (hx : x ∈ Icc a 1) :
    ((T/(T+|t|),t/(T+|t|)),x) ∈ box a := by
  have hp : 0 < T+|t| := by positivity
  refine ⟨⟨⟨⟨by positivity,(div_le_one hp).mpr (le_add_of_nonneg_right (abs_nonneg _))⟩,
    ⟨(le_div_iff₀ hp).mpr ?_, (div_le_one hp).mpr ?_⟩⟩,hx⟩,separated ha ha' hT ht hx⟩
  · linarith [neg_le_abs t]
  · linarith [le_abs_self t]

lemma uniform_bound (ha : 0 < a) {F : Jet} (hF : F.Regular a 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ box a, |(reciprocal z.1.1 z.1.2).secondStep F z.2| ≤ C := by
  have hz : MapsTo (fun z : (ℝ × ℝ) × ℝ => z.2) (box a) (Icc a 1) :=
    fun _ h => h.1.2
  have hc : ContinuousOn (fun z : (ℝ × ℝ) × ℝ => z.2) (box a) :=
    continuous_snd.continuousOn
  have hn : ∀ z ∈ box a, z.1.1*z.2-z.1.2 ≠ 0 := fun z h =>
    abs_pos.mp (lt_of_lt_of_le (by positivity : 0 < a/4) h.2)
  have hq : ContinuousOn (fun z : (ℝ × ℝ) × ℝ => z.1.1*z.2-z.1.2) (box a) :=
    (by fun_prop : Continuous (fun z : (ℝ × ℝ) × ℝ => z.1.1*z.2-z.1.2)).continuousOn
  have hf : ContinuousOn (fun z : (ℝ × ℝ) × ℝ => (reciprocal z.1.1 z.1.2).f z.2)
      (box a) := hc.div hq hn
  have hd : ContinuousOn (fun z : (ℝ × ℝ) × ℝ => (reciprocal z.1.1 z.1.2).d z.2)
      (box a) := (continuous_fst.snd.neg.continuousOn).div (hq.pow 2)
        (fun z h => pow_ne_zero 2 (hn _ h))
  have hdd : ContinuousOn (fun z : (ℝ × ℝ) × ℝ => (reciprocal z.1.1 z.1.2).dd z.2)
      (box a) := ((continuous_const.mul continuous_fst.fst).mul continuous_fst.snd).continuousOn.div
        (hq.pow 3) (fun z h => pow_ne_zero 3 (hn _ h))
  have h₀ := hF.cf.comp hc hz
  have h₁ := hF.cd.comp hc hz
  have h₂ := hF.cont.comp hc hz
  have hr : ContinuousOn (fun z => (reciprocal z.1.1 z.1.2).secondStep F z.2) (box a) :=
    (hd.mul ((hd.mul h₀).add (hf.mul h₁))).add (hf.mul
      (((hdd.mul h₀).add (hd.mul h₁)).add ((hd.mul h₁).add (hf.mul h₂))))
  obtain ⟨M,hM⟩ := (compact_box a).exists_bound_of_continuousOn hr
  exact ⟨|M|,abs_nonneg _,fun z h => by
    rw [← Real.norm_eq_abs]; exact (hM z h).trans (le_abs_self _)⟩

end StrictPCE.Curved
end
end

-- PrimeError.CurvedFar
section
noncomputable section

open Set Real Filter

open scoped Topology

open StrictPCE.Oscillatory StrictPCE.Coefficient.Rectangle StrictPCE.Mellin

namespace StrictPCE.Curved

def speed (T t : ℝ) : ℂ := -↑(T+|t|) * Complex.I

lemma speed_norm {T : ℝ} (hT : 0 < T) (t : ℝ) : ‖speed T t‖ = T+|t| := by
  rw [speed,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    Complex.norm_I,mul_one]

lemma carrier_derivative (T t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => cis (carrier T t y))
      (↑(T-t/x) * Complex.I * cis (carrier T t x)) x := by
  have hd : HasDerivAt (carrier T t) (T-t/x) x := by
    simpa only [carrier,mul_one,div_eq_mul_inv] using!
      (((hasDerivAt_id' x).const_mul T).sub ((hasDerivAt_log hx.ne').const_mul t))
  unfold cis
  convert (hd.ofReal_comp.mul_const Complex.I).cexp using 1
  ring

lemma carrier_phase {a T : ℝ} (ha : 0 < a) (hT : 0 < T) (t : ℝ) :
    Phase (rate (T/(T+|t|)) (t/(T+|t|))) (fun x => cis (carrier T t x)) (speed T t) a 1 := by
  constructor
  · exact continuous_const.continuousOn.sub
      (continuous_const.continuousOn.div continuous_id.continuousOn
        (fun x hx => (ha.trans_le hx.1).ne'))
  · intro x hx
    have hp := ha.trans_le hx.1
    have he : (T+|t|) * rate (T/(T+|t|)) (t/(T+|t|)) x = T-t/x := by
      unfold rate
      field_simp
    have hn : -speed T t = (↑(T+|t|):ℂ) * Complex.I := by
      rw [speed, neg_mul (↑(T+|t|):ℂ),neg_neg]
    rw [hn,mul_right_comm _ Complex.I,← Complex.ofReal_mul,he]
    exact carrier_derivative T t hp
  · exact fun x _ => (norm_cis _).le

namespace Window

variable (w : Window)

lemma regular_base : (Jet.ofFun w.base).Regular w.a 1 := by
  refine Jet.regular_of_contDiff fun x hx => ?_
  have hp := w.pos.trans_le hx.1
  exact w.smooth.contDiffAt.div (contDiffAt_id.sqrt hp.ne') (sqrt_pos.2 hp).ne'

lemma zero_base {x : ℝ} (hx : x ∉ Ioo w.a 1) :
    w.base x = 0 ∧ deriv w.base x = 0 := by
  have h : w.base =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [w.vanishes hx] with y hy
    simp [base,hy]
  exact ⟨h.eq_of_nhds,by simp [h.deriv_eq]⟩

lemma bound_integral {T t C : ℝ} (hT : 0 < T) (ht : outer w.a T t)
    (h : ∀ x ∈ Icc w.a 1,
      |(reciprocal (T/(T+|t|)) (t/(T+|t|))).secondStep (Jet.ofFun w.base) x| ≤ C) :
    ‖∫ y in w.a..1, w.wave T t y‖ ≤ C*(1-w.a)/(T+|t|)^2 := by
  have hp := hT
  have hB : 0 < T+|t| := by positivity
  let u := T/(T+|t|)
  let v := t/(T+|t|)
  have hne (x : ℝ) (hx : x ∈ Icc w.a 1) : u*x-v ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (div_pos w.pos (by norm_num : (0:ℝ)<4))
      (separated w.pos w.small hp ht hx))
  have hp' := reciprocal_regular hne
  have hbn : speed T t ≠ 0 := norm_pos_iff.mp (by rw [speed_norm hp]; exact hB)
  have hl := w.zero_base (x := w.a) (fun h => lt_irrefl _ h.1)
  have hr := w.zero_base (x := 1) (fun h => lt_irrefl _ h.2)
  have he := Jet.flat (P := reciprocal u v) (F := Jet.ofFun w.base) w.small.le hbn (carrier_phase w.pos hp t)
    (fun x hx => reciprocal_eq (w.pos.trans_le hx.1) (hne x hx)) hp' w.regular_base
    hl.1 hr.1 hl.2 hr.2 (M := C) h
  rw [speed_norm hp] at he
  exact he

lemma absent {T t : ℝ} (hp : 0 < T) (ht : outer w.a T t) : w.lead T t = 0 := by
  have hz : t/T ∉ Ioo w.a 1 := by
    intro hx
    have hm := (lt_div_iff₀ hp).mp hx.1
    have hh := (div_lt_one hp).mp hx.2
    rcases ht with ht|ht <;> linarith [mul_pos w.pos hp]
  simp [lead,(w.vanishes hz).eq_of_nhds]

lemma far_norm {T t C : ℝ} (hT : 1 ≤ T) (hC : 0 ≤ C)
    (hh : ‖∫ y in w.a..1, w.wave T t y‖ ≤ C*(1-w.a)/(T+|t|)^2) :
    ‖w.packet T t‖ ≤ C * poisson T t := by
  have hp := zero_lt_one.trans_le hT
  rw [packet,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
  have hs : √(T/(2*π)) ≤ T :=
    (sqrt_le_iff.mpr ⟨hp.le,(div_le_self hp.le (by linarith [Real.pi_gt_three])).trans
      (by nlinarith)⟩)
  have he' : ‖∫ y in w.a..1, w.wave T t y‖ ≤ C / (T+|t|)^2 :=
    hh.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hC (by linarith [w.pos])) (sq_nonneg _))
  apply (mul_le_mul hs he' (norm_nonneg _) hp.le).trans
  rw [poisson,← mul_div_assoc,← mul_div_assoc,mul_comm T C]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by nlinarith [sq_abs t,mul_nonneg hp.le (abs_nonneg t)])

theorem far :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ t : ℝ, outer w.a T t →
      ‖w.packet T t - w.lead T t‖ ≤ C * poisson T t := by
  obtain ⟨C,hC,h⟩ := uniform_bound w.pos w.regular_base
  refine ⟨C,hC,?_⟩
  intro T hT t ht
  have hp := zero_lt_one.trans_le hT
  rw [w.absent hp ht,sub_zero]
  exact w.far_norm hT hC (w.bound_integral hp ht
    (fun x hx => h ((T/(T+|t|),t/(T+|t|)),x) (box_mem w.pos w.small hp ht hx)))

end Window

end StrictPCE.Curved
end
end

-- PrimeError.CurvedCoordinate
section
noncomputable section

open Set Real Filter

open scoped Topology

namespace StrictPCE.Curved.Saddle

def phi (x : ℝ) := x - 1 - log x

def first (x : ℝ) := dslope phi 1 x

def factor (x : ℝ) := dslope first 1 x

def coord (x : ℝ) := (x-1) * √(2 * factor x)

variable {x : ℝ}

lemma analytic_phi (hx : 0 < x) : AnalyticAt ℝ phi x :=
  (analyticAt_id.sub analyticAt_const).sub (analyticAt_log hx)

lemma analytic_first (hx : 0 < x) : AnalyticAt ℝ first x :=
  (analytic_phi hx).dslope 1

lemma analytic_factor (hx : 0 < x) : AnalyticAt ℝ factor x :=
  (analytic_first hx).dslope 1

lemma phi_deriv (hx : 0 < x) : HasDerivAt phi (rate 1 1 x) x := by
  simpa only [phi,rate,one_div] using!
    (((hasDerivAt_id' x).sub_const 1).sub (hasDerivAt_log hx.ne'))

lemma rate_deriv (hx : 0 < x) :
    HasDerivAt (rate 1 1) (1/x^2) x := by
  change HasDerivAt (fun y : ℝ => 1-1/y) (1/x^2) x
  simpa only [one_div,neg_div,neg_neg,Pi.inv_apply] using!
    (((hasDerivAt_id' x).inv hx.ne').const_sub 1)

lemma phi_one : phi 1 = 0 := by simp [phi]

lemma first_one : first 1 = 0 := by
  rw [first,dslope_same,(phi_deriv one_pos).deriv]
  simp [rate]

lemma phi_eq (x : ℝ) : phi x = (x-1)*first x := by
  simpa only [smul_eq_mul,phi_one,sub_zero] using! (sub_smul_dslope phi 1 x).symm

lemma phi_factor (x : ℝ) : phi x = (x-1)^2 * factor x := by
  have h : (x-1)*factor x = first x := by
    simpa only [smul_eq_mul,first_one,sub_zero] using! (sub_smul_dslope first 1 x)
  rw [phi_eq,← h,sq,mul_assoc]

lemma rate_eq (hx : 0 < x) :
    rate 1 1 x = first x + (x-1)*deriv first x := by
  have h := ((hasDerivAt_id' x).sub_const 1).mul
    (analytic_first hx).differentiableAt.hasDerivAt
  have h' : HasDerivAt phi (first x + (x-1)*deriv first x) x := by
    rw [show phi = fun y => (y-1)*first y from funext phi_eq]
    simpa only [one_mul] using! h
  exact (phi_deriv hx).unique h'

lemma factor_one : factor 1 = 1/2 := by
  have he : rate 1 1 =ᶠ[𝓝 1] fun x => first x + (x-1)*deriv first x := by
    filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ)<1)] with x hx
    exact rate_eq hx
  have hl := (analytic_first one_pos).differentiableAt.hasDerivAt
  have hd := hl.add (((hasDerivAt_id' 1).sub_const 1).mul
    (analytic_first one_pos).deriv.differentiableAt.hasDerivAt)
  have h : HasDerivAt (rate 1 1) (deriv first 1 + deriv first 1) 1 := by
    rw [he.hasDerivAt_iff]
    simpa only [one_mul,sub_self,zero_mul,add_zero] using! hd
  rw [factor,dslope_same]
  linarith only [h.unique (rate_deriv one_pos)]

lemma factor_pos (hx : 0 < x) : 0 < factor x := by
  by_cases hx' : x = 1
  · rw [hx',factor_one]; norm_num
  have h : 0 < phi x := sub_pos.mpr (log_lt_sub_one_of_pos hx hx')
  rw [phi_factor] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

lemma coord_smooth (hx : 0 < x) {n : WithTop ℕ∞} : ContDiffAt ℝ n coord x :=
  (contDiffAt_id.sub contDiffAt_const).mul
    ((contDiffAt_const.mul (analytic_factor hx).contDiffAt).sqrt
      (mul_pos (by norm_num : (0:ℝ)<2) (factor_pos hx)).ne')

lemma coord_deriv : deriv coord 1 = 1 := by
  have h : ContDiffAt ℝ 1 (fun x => √(2*factor x)) 1 :=
    (contDiffAt_const.mul (analytic_factor one_pos).contDiffAt).sqrt
      (mul_pos (by norm_num : (0:ℝ)<2) (factor_pos one_pos)).ne'
  have hd := ((hasDerivAt_id' 1).sub_const 1).mul (h.differentiableAt one_ne_zero).hasDerivAt
  have he : HasDerivAt coord 1 1 := by
    convert hd using 1
    · rfl
    · rw [factor_one]
      norm_num
  exact he.deriv

theorem coord_sq (hx : 0 < x) : coord x ^ 2 = 2 * phi x := by
  rw [coord,mul_pow,sq_sqrt (mul_nonneg (by norm_num) (factor_pos hx).le),phi_factor]
  ring

theorem coord_mul_deriv (hx : 0 < x) : coord x * deriv coord x = rate 1 1 x := by
  have he : (fun y => (coord y)^2) =ᶠ[𝓝 x] fun y => 2 * phi y := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact coord_sq hy
  have hd := ((coord_smooth hx (n := 1)).differentiableAt one_ne_zero).hasDerivAt
  have h : HasDerivAt (fun y => (coord y)^2) (2*rate 1 1 x) x := by
    rw [he.hasDerivAt_iff]
    exact (phi_deriv hx).const_mul _
  have hu := h.unique (hd.pow 2)
  norm_num at hu
  linarith only [hu]

theorem coord_neg (hx : 0 < x) (hl : x < 1) : coord x < 0 :=
  mul_neg_of_neg_of_pos (sub_neg.mpr hl) (sqrt_pos.mpr
    (mul_pos (by norm_num) (factor_pos hx)))

theorem coord_pos (hx : 1 < x) : 0 < coord x :=
  mul_pos (sub_pos.mpr hx) (sqrt_pos.mpr
    (mul_pos (by norm_num) (factor_pos (one_pos.trans hx))))

end StrictPCE.Curved.Saddle
end
end

-- PrimeError.CurvedGaussian
section
noncomputable section

open Real Filter MeasureTheory

open StrictPCE.Coefficient.Rectangle

namespace StrictPCE.Curved.Saddle

def damp (t : ℝ) : ℂ := 1 - (t:ℂ)*Complex.I

def gauss (t x : ℝ) : ℂ := Complex.exp (-(damp t / 2) * (x:ℂ)^2)

def scale (t : ℝ) := √(t/(2*π))

def full (t : ℝ) : ℂ := ↑(scale t) * (∫ x : ℝ, gauss t x)

lemma damp_re (t : ℝ) : (damp t).re = 1 := by simp [damp]

lemma damp_im (t : ℝ) : (damp t).im = -t := by simp [damp]

lemma damp_ne (t : ℝ) : damp t ≠ 0 := by
  intro h
  have h' := damp_re t
  rw [h,Complex.zero_re] at h'
  norm_num at h'

lemma damp_half (t : ℝ) : 0 < (damp t / 2).re := by
  rw [Complex.div_ofNat_re,damp_re]; norm_num

lemma damp_norm {t : ℝ} (ht : 0 < t) : t ≤ ‖damp t‖ := by
  simpa only [damp_im,abs_neg,abs_of_pos ht] using Complex.abs_im_le_norm (damp t)

lemma scale_nonneg (t : ℝ) : 0 ≤ scale t := sqrt_nonneg _

lemma scale_le {t : ℝ} (ht : 0 < t) : scale t ≤ √t :=
  sqrt_le_sqrt (div_le_self ht.le (by linarith [Real.pi_gt_three]))

lemma gaussian_square {t : ℝ} (ht : 0 < t) : (full t)^2 = (t:ℂ)/damp t := by
  have h : (∫ x : ℝ, gauss t x)^2 = (π:ℂ)/(damp t/2) :=
    integral_gaussian_sq_complex (damp_half t)
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn := damp_ne t
  rw [full,mul_pow,h,← Complex.ofReal_pow,scale,sq_sqrt (by positivity)]
  push_cast
  field_simp

lemma power_half_re {z : ℂ} (hz : z ≠ 0) :
    0 ≤ (z^(1/2:ℂ)).re := by
  rw [Complex.cpow_def_of_ne_zero hz,Complex.exp_re]
  have he : (Complex.log z * (1/2:ℂ)).im = z.arg / 2 := by
    rw [mul_one_div,Complex.div_ofNat_im,Complex.log_im]
  rw [he]
  exact mul_nonneg (exp_pos _).le
    (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Complex.neg_pi_lt_arg z])
      (by linarith [Complex.arg_le_pi z]))

lemma full_re (t : ℝ) : 0 ≤ (full t).re := by
  have h : (∫ x : ℝ, gauss t x) = ((π:ℂ)/(damp t/2))^(1/2:ℂ) :=
    integral_gaussian_complex (damp_half t)
  rw [full,Complex.re_ofReal_mul,h]
  exact mul_nonneg (scale_nonneg _) (power_half_re
    (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (div_ne_zero (damp_ne _) (by norm_num))))

lemma cis_square : (cis (π/4))^2 = Complex.I := by
  rw [sq,← cis_add,show π/4+π/4 = π/2 by ring,cis,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I]

lemma root_lower (t : ℝ) : 1/2 ≤ ‖full t + cis (π/4)‖ := by
  apply le_trans _ (Complex.abs_re_le_norm _)
  apply le_trans _ (le_abs_self _)
  rw [Complex.add_re,cis_re,cos_pi_div_four]
  have hs : 1 ≤ √(2:ℝ) := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
  linarith [full_re t]

lemma square_gap {t : ℝ} (ht : 0 < t) :
    ‖(full t)^2 - (cis (π/4))^2‖ ≤ 1/t := by
  rw [gaussian_square ht,cis_square]
  have he : (t:ℂ) / damp t - Complex.I = -Complex.I / damp t := by
    rw [div_sub' (damp_ne t)]
    congr 1
    rw [damp]
    linear_combination (t:ℂ) * Complex.I_sq
  rw [he,norm_div,norm_neg,Complex.norm_I]
  exact one_div_le_one_div_of_le ht (damp_norm ht)

theorem gaussian_error {t : ℝ} (ht : 0 < t) :
    ‖full t - cis (π/4)‖ ≤ 2 / t := by
  have h := square_gap ht
  rw [sq_sub_sq,norm_mul] at h
  have hu := mul_le_mul_of_nonneg_left (root_lower t) (norm_nonneg (full t - cis (π/4)))
  rw [show 2/t = 2*(1/t) by ring]
  linarith only [h,hu]

end StrictPCE.Curved.Saddle
end
end

-- PrimeError.CurvedGaussTail
section
noncomputable section

open Set Real Filter MeasureTheory

open StrictPCE.Oscillatory

namespace StrictPCE.Curved.Saddle

def inverse : Jet where
  f x := x⁻¹
  d x := -1/x^2
  dd x := 2/x^3

def unitJet : Jet := ⟨fun _ => 1,fun _ => 0,fun _ => 0⟩

def part (t a b : ℝ) := corrected unitJet.f inverse.f (gauss t) (damp t) a b

variable {a b : ℝ}

lemma inverse_regular (ha : 0 < a) : inverse.Regular a b := by
  constructor
  · intro x hx
    exact (hasDerivAt_id' x).inv (ha.trans_le hx.1).ne'
  · intro x hx
    have hp := ha.trans_le hx.1
    change HasDerivAt (fun y => -1/y^2) (2/x^3) x
    convert (hasDerivAt_const x (-1:ℝ)).div ((hasDerivAt_id' x).pow 2)
      (by simpa using pow_ne_zero 2 hp.ne') using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  · exact continuous_const.continuousOn.div (continuous_id.pow 3).continuousOn
      (fun _ hx => pow_ne_zero 3 (ha.trans_le hx.1).ne')

lemma unit_regular : unitJet.Regular a b :=
  ⟨fun x _ => hasDerivAt_const x 1,fun x _ => hasDerivAt_const x 0,continuous_const.continuousOn⟩

lemma gauss_bound (t x : ℝ) : ‖gauss t x‖ ≤ 1 := by
  rw [gauss,norm_cexp_neg_mul_sq,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (damp_half t).le) (sq_nonneg x)

lemma gauss_phase (t : ℝ) : Phase id (gauss t) (damp t) a b := by
  refine ⟨continuous_id.continuousOn,?_,fun x _ => gauss_bound t x⟩
  intro x _
  have hd := ((((hasDerivAt_id' x).ofReal_comp).pow 2).const_mul
    (-(damp t / 2))).cexp
  unfold gauss
  convert! hd using 1
  simp only [id_eq,Pi.pow_apply,Complex.ofReal_one]
  ring

lemma step_edge (x : ℝ) : (inverse.f * inverse.step unitJet) x = -1/x^3 := by
  simp only [Pi.mul_apply,inverse,Jet.step,unitJet]
  ring

lemma step_amplitude (x : ℝ) : inverse.secondStep unitJet x = 3/x^4 := by
  simp only [inverse,Jet.secondStep,Jet.step,Jet.stepD,unitJet]
  ring

lemma integrable_step (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x => 3/x^4) volume a b ∧
    (∫ x in a..b, 3/x^4) ≤ 1/a^3 := by
  have hc : ContinuousOn (fun x : ℝ => 3/x^4) (Icc a b) :=
    continuous_const.continuousOn.div (continuous_id.pow 4).continuousOn
      (fun _ hx => pow_ne_zero 4 (ha.trans_le hx.1).ne')
  have hd (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt (fun y => -1/y^3) (3/x^4) x := by
    rw [uIcc_of_le hab] at hx
    have hp := ha.trans_le hx.1
    convert (hasDerivAt_const x (-1:ℝ)).div ((hasDerivAt_id' x).pow 3)
      (by simpa using pow_ne_zero 3 hp.ne') using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hab
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, neg_div,neg_div,sub_neg_eq_add]
  exact add_le_of_nonpos_left (neg_nonpos.mpr (by have := ha.trans_le hab; positivity))

lemma part_tail (t : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ‖part t a b‖ ≤ (3/a^3)/‖damp t‖^2 := by
  have hp (x : ℝ) (hx : x ∈ Icc a b) : inverse.f x * id x = 1 :=
    inv_mul_cancel₀ (ha.trans_le hx.1).ne'
  have he := gauss_phase (a := a) (b := b) t
  have hstep := Jet.two_steps hab (damp_ne t) he hp (inverse_regular ha) unit_regular
  apply hstep.trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hedge (x : ℝ) (hx : a ≤ x) : |(inverse.f * inverse.step unitJet) x| ≤ 1/a^3 := by
    have hp := ha.trans_le hx
    rw [step_edge,neg_div,abs_neg,abs_of_pos (by positivity)]
    gcongr
  obtain ⟨hi,hs⟩ := integrable_step ha hab
  have hu : ‖integral (inverse.secondStep unitJet) (gauss t) a b‖ ≤ 1/a^3 := by
    apply le_trans _ hs
    refine intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall ?_) hi
    intro x hx
    have hp := ha.trans hx.1
    rw [step_amplitude,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (gauss_bound t x)
  exact (add_le_add hu (edge_bound hab he (hedge _ le_rfl) (hedge _ hab))).trans_eq (by ring)

end StrictPCE.Curved.Saddle
end
end

-- PrimeError.CurvedWing
section
noncomputable section

open Set Real Filter MeasureTheory

open StrictPCE.Oscillatory

namespace StrictPCE.Curved.Saddle

abbrev weight := reciprocal 1 1

variable {F : Jet} {M K r x h : ℝ}

structure Vanishes (F : Jet) (M x : ℝ) : Prop where
  val : |F.f x| ≤ M * |x-1|^2
  fst : |F.d x| ≤ M * |x-1|
  snd : |F.dd x| ≤ M

lemma weight_bounds (hK : 2 ≤ K) (hx : 0 < x) (hk : x ≤ K) (hr : 0 < |x-1|) :
    |weight.f x| ≤ K / |x-1| ∧
    |weight.d x| ≤ K / |x-1|^2 ∧ |weight.dd x| ≤ K / |x-1|^3 := by
  simp only [weight,reciprocal,one_mul,mul_one,abs_div,abs_neg,abs_pow,abs_of_pos hx,
    abs_one,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact ⟨by gcongr, by gcongr; linarith, by gcongr⟩

theorem wing_bounds (hK : 2 ≤ K)
    (hx : 0 < x) (hk : x ≤ K) (hr : 0 < |x-1|) (hf : Vanishes F M x) :
    |weight.f x * F.f x| ≤ K * M * |x-1| ∧
    |weight.f x * weight.step F x| ≤ 2*K^2*M / |x-1| ∧
    |weight.secondStep F x| ≤ 6*K^2*M / |x-1|^2 := by
  have hk' : 0 < K := by linarith
  obtain ⟨hp,hd,hd'⟩ := weight_bounds hK hx hk hr
  let r := |x-1|
  have h1 : |weight.step F x| ≤ 2*K*M := by
    unfold Jet.step
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply (add_le_add (mul_le_mul hd hf.val (abs_nonneg _) (by positivity))
      (mul_le_mul hp hf.fst (abs_nonneg _) (by positivity))).trans_eq
    field_simp
    ring
  have h2 : |weight.stepD F x| ≤ 4*K*M / r := by
    unfold Jet.stepD
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans
    simp only [abs_mul]
    have hm := mul_le_mul hd hf.fst (abs_nonneg _) (by positivity)
    apply (add_le_add (add_le_add (mul_le_mul hd' hf.val (abs_nonneg _) (by positivity)) hm)
      (add_le_add hm (mul_le_mul hp hf.snd (abs_nonneg _) (by positivity)))).trans_eq
    unfold r
    field_simp
    ring
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    apply (mul_le_mul hp hf.val (abs_nonneg _) (by positivity)).trans_eq
    field_simp
  · rw [abs_mul]
    apply (mul_le_mul hp h1 (abs_nonneg _) (by positivity)).trans_eq
    ring
  · rw [Jet.secondStep]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply (add_le_add (mul_le_mul hd h1 (abs_nonneg _) (by positivity))
      (mul_le_mul hp h2 (abs_nonneg _) (by positivity))).trans_eq
    unfold r
    field_simp
    ring

variable {a b : ℝ} {D f : ℝ → ℝ} {E : ℝ → ℂ} {B : ℂ}

lemma kernel_majorant (hab : a ≤ b) (hh : 0 < h)
    (hsep : ∀ x ∈ Icc a b, h ≤ |x-1|) :
    IntervalIntegrable (fun x => 1/(x-1)^2) volume a b ∧
    (∫ x in a..b, 1/(x-1)^2) ≤ 2/h := by
  have hn (x : ℝ) (hx : x ∈ Icc a b) : x-1 ≠ 0 := abs_pos.mp (hh.trans_le (hsep _ hx))
  have hc : ContinuousOn (fun x => 1/(x-1)^2) (Icc a b) :=
    continuous_const.continuousOn.div ((continuous_id.sub continuous_const).pow 2).continuousOn
      fun x hx => pow_ne_zero 2 (hn x hx)
  have hd (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun y : ℝ => -(y-1)⁻¹) (1/(x-1)^2) x := by
    rw [uIcc_of_le hab] at hx
    simpa only [neg_div,neg_neg] using! (((hasDerivAt_id' x).sub_const 1).inv (hn x hx)).neg
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hab
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  apply (le_abs_self _).trans
  apply (abs_sub _ _).trans
  rw [abs_neg,abs_inv,abs_neg,abs_inv,show (2:ℝ)/h = h⁻¹+h⁻¹ by ring]
  exact add_le_add (inv_anti₀ hh (hsep _ ⟨hab,le_rfl⟩)) (inv_anti₀ hh (hsep _ ⟨le_rfl,hab⟩))

lemma integrated_bound (hab : a ≤ b) (hh : 0 < h) (e : Phase D E B a b)
    (hsep : ∀ x ∈ Icc a b, h ≤ |x-1|) (hM : 0 ≤ M)
    (hf : ∀ x ∈ Icc a b, |f x| ≤ M / |x-1|^2) :
    ‖integral f E a b‖ ≤ M * (2/h) := by
  obtain ⟨hi,he⟩ := kernel_majorant hab hh hsep
  apply le_trans _ (mul_le_mul_of_nonneg_left he hM)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le hab _ (hi.const_mul M)
  refine Eventually.of_forall fun x hx => ?_
  have hm := Ioc_subset_Icc_self hx
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_one_div]
  apply (mul_le_of_le_one_right (abs_nonneg _) (e.bound x hm)).trans
  simpa only [sq_abs] using hf x hm

theorem wing (hab : a ≤ b) (ha : 0 < a) (hk : b ≤ K)
    (hK : 2 ≤ K) (hM : 0 ≤ M) (hh : 0 < h)
    (hsep : ∀ x ∈ Icc a b, h ≤ |x-1|) (hB : B ≠ 0)
    (e : Phase (rate 1 1) E B a b) (hF : F.Regular a b)
    (hf : ∀ x ∈ Icc a b, Vanishes F M x) :
    ‖corrected F.f weight.f E B a b‖ ≤ (16*K^2*M/h) / ‖B‖^2 := by
  have hn (x : ℝ) (hx : x ∈ Icc a b) : 1*x-1 ≠ 0 := by
    rw [one_mul]
    exact abs_pos.mp (hh.trans_le (hsep _ hx))
  have he (x : ℝ) (hx : x ∈ Icc a b) := wing_bounds hK
    (ha.trans_le hx.1) (hx.2.trans hk) (hh.trans_le (hsep x hx)) (hf _ hx)
  have hu (x : ℝ) (hx : x ∈ Icc a b) : |(weight.f * weight.step F) x| ≤ 2*K^2*M/h :=
    (he x hx).2.1.trans (div_le_div_of_nonneg_left (by positivity) hh (hsep _ hx))
  apply (Jet.two_steps hab hB e
    (fun x hx => reciprocal_eq (ha.trans_le hx.1) (hn x hx)) (reciprocal_regular hn) hF).trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (add_le_add (integrated_bound hab hh e hsep (by positivity : 0 ≤ 6*K^2*M)
    (fun x hx => (he x hx).2.2)) (edge_bound hab e (hu _ ⟨le_rfl,hab⟩)
      (hu _ ⟨hab,le_rfl⟩))).trans_eq (by ring)

end StrictPCE.Curved.Saddle
end
end

-- PrimeError.CurvedModel
section
noncomputable section

open Set Real Filter

open scoped Topology

open StrictPCE.Oscillatory StrictPCE.Coefficient.Rectangle

namespace StrictPCE.Curved.Saddle

def wave (t x : ℝ) := Complex.exp (-damp t * (phi x:ℂ))

def localModel (t a b : ℝ) (f : ℝ → ℝ) :=
  corrected f weight.f (wave t) (damp t) a b

variable {a b x : ℝ}

lemma wave_eq (t : ℝ) (hx : 0 < x) : wave t x = gauss t (coord x) := by
  rw [wave,gauss,← Complex.ofReal_pow,coord_sq hx,Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 1
  ring

lemma wave_deriv (t : ℝ) (hx : 0 < x) :
    HasDerivAt (wave t) (-damp t * (rate 1 1 x:ℂ) * wave t x) x := by
  unfold wave
  convert ((phi_deriv hx).ofReal_comp.const_mul (-damp t)).cexp using 1
  ring

lemma damp_phase (ha : 0 < a) (t : ℝ) : Phase (rate 1 1) (wave t) (damp t) a b := by
  refine ⟨?_,fun x hx => wave_deriv t (ha.trans_le hx.1),?_⟩
  · exact continuous_const.continuousOn.sub
      (continuous_const.continuousOn.div continuous_id.continuousOn
        (fun _ hx => (ha.trans_le hx.1).ne'))
  · intro x hx
    rw [wave_eq t (ha.trans_le hx.1)]
    exact gauss_bound _ _

lemma coord_C1 (hx : 0 < x) : ContDiffAt ℝ 2 (deriv coord) x :=
  (coord_smooth hx (n := 3)).derivWithin (by norm_num)

lemma transformed_edge (hx : 0 < x) (hn : x ≠ 1) :
    weight.f x * deriv coord x = (coord x)⁻¹ := by
  have hc : coord x ≠ 0 := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact (coord_neg hx h).ne
    · exact (coord_pos h).ne'
  apply mul_right_cancel₀ hc
  rw [inv_mul_cancel₀ hc]
  rw [mul_assoc,mul_comm (deriv coord x),coord_mul_deriv hx]
  exact reciprocal_eq hx (by rw [one_mul]; exact sub_ne_zero.mpr hn)

theorem model_eq (t : ℝ) (ha : 0 < a) (hl : a < 1) (hr : 1 < b) :
    localModel t a b (deriv coord) = part t (coord a) (coord b) := by
  have hb := one_pos.trans hr
  have hab := hl.trans hr
  have hd (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt coord (deriv coord x) x := by
    rw [uIcc_of_le hab.le] at hx
    exact ((coord_smooth (ha.trans_le hx.1) (n := 1)).differentiableAt one_ne_zero).hasDerivAt
  have hc : ContinuousOn (deriv coord) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact fun _ hx => (coord_C1 (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have hg : Continuous (gauss t) := by unfold gauss; fun_prop
  have hi : integral (deriv coord) (wave t) a b = ∫ u in coord a..coord b, gauss t u := by
    rw [integral,← intervalIntegral.integral_deriv_smul_comp hd hc hg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab.le] at hx
    simp only [wave_eq t (ha.trans_le hx.1),Function.comp_apply,Complex.real_smul]
  rw [localModel,corrected,hi,part,corrected,integral,edge,edge]
  simp only [Pi.mul_apply,transformed_edge ha hl.ne,transformed_edge hb hr.ne',
    wave_eq t ha, wave_eq t hb,unitJet,inverse,Complex.ofReal_one,one_mul,mul_one]

theorem rate_zero (t : ℝ) (ha : 0 < a) (hl : a < 1) (hr : 1 < b) :
    localModel t a b (rate 1 1) = 0 := by
  have hn := damp_ne t
  have hab := hl.trans hr
  have e := damp_phase (b := b) ha t
  have h : (∫ x in a..b, -damp t * (rate 1 1 x:ℂ) * wave t x) = wave t b - wave t a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := wave t) ?_ ?_
    · rw [uIcc_of_le hab.le]; exact e.deriv
    · exact ((continuous_const.continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn e.cont)).mul e.continuous).intervalIntegrable_of_Icc hab.le
  simp_rw [mul_assoc,intervalIntegral.integral_const_mul] at h
  have hva : weight.f a * rate 1 1 a = 1 :=
    reciprocal_eq ha (by rw [one_mul]; exact sub_ne_zero.mpr hl.ne)
  have hvb : weight.f b * rate 1 1 b = 1 :=
    reciprocal_eq (one_pos.trans hr) (by rw [one_mul]; exact sub_ne_zero.mpr hr.ne')
  rw [localModel,corrected,integral,edge,Pi.mul_apply,Pi.mul_apply,hva,hvb,
    Complex.ofReal_one,one_mul,one_mul,← h,neg_mul, mul_neg,inv_mul_cancel_left₀ hn,add_neg_cancel]

end StrictPCE.Curved.Saddle
end
end

-- PrimeError.CurvedGaussLimit
section
noncomputable section

open Set Real Filter MeasureTheory

open scoped Topology

open StrictPCE.Oscillatory StrictPCE.Coefficient.Rectangle

namespace StrictPCE.Curved.Saddle

def endValue (t x : ℝ) : ℂ := (↑(x⁻¹):ℂ) * gauss t x

lemma part_eq (t a b : ℝ) :
    part t a b = (∫ x in a..b, gauss t x) +
      (damp t)⁻¹ * (endValue t b - endValue t a) := by
  simp only [part,corrected,Oscillatory.integral,unitJet,inverse,edge,endValue,Complex.ofReal_one,
    Pi.mul_apply,one_mul,mul_one]

lemma gauss_cont (t : ℝ) : Continuous (gauss t) := by
  unfold gauss
  fun_prop

lemma part_adjacent (t a b c : ℝ) : part t a b + part t b c = part t a c := by
  rw [part_eq,part_eq,part_eq,add_add_add_comm,intervalIntegral.integral_add_adjacent_intervals
    ((gauss_cont t).intervalIntegrable _ _) ((gauss_cont t).intervalIntegrable _ _)]
  ring

lemma gauss_neg (t x : ℝ) : gauss t (-x) = gauss t x := by simp [gauss]

lemma endValue_neg (t x : ℝ) : endValue t (-x) = -endValue t x := by
  simp [endValue,gauss_neg]

lemma part_neg (t a b : ℝ) : part t (-b) (-a) = part t a b := by
  rw [part_eq,part_eq,endValue_neg,endValue_neg,← intervalIntegral.integral_comp_neg]
  simp_rw [gauss_neg]
  ring

lemma endValue_limit (t : ℝ) : Tendsto (endValue t) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (tendsto_inv_atTop_zero (𝕜 := ℝ))
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [endValue,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (gauss_bound t _)

theorem part_limit (t : ℝ) :
    Tendsto (fun R => part t (-R) R) atTop (𝓝 (∫ x : ℝ, gauss t x)) := by
  have hi : Integrable (gauss t) := integrable_cexp_neg_mul_sq (damp_half t)
  have hm : Tendsto (fun R : ℝ => ∫ x in -R..R, gauss t x) atTop
      (𝓝 (∫ x : ℝ, gauss t x)) :=
    intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have he := endValue_limit t
  simpa only [part_eq,endValue_neg,neg_zero,sub_zero,mul_zero,add_zero] using!
    hm.add ((he.sub he.neg).const_mul (damp t)⁻¹)

variable {a b t : ℝ}

lemma discarded (ha : a < 0) (hb : 0 < b) (t : ℝ) :
    ‖(∫ x : ℝ, gauss t x) - part t a b‖ ≤
      (3/(-a)^3 + 3/b^3)/‖damp t‖^2 := by
  apply le_of_tendsto ((part_limit t).sub_const (part t a b)).norm
  filter_upwards [eventually_ge_atTop (-a),eventually_ge_atTop b] with R hR hr
  have he : part t (-R) R - part t a b = part t (-a) R + part t b R := by
    have hl : part t (-R) a = part t (-a) R := by simpa using part_neg t (-a) R
    rw [← part_adjacent t (-R) a,hl,← part_adjacent t a b]
    ring
  rw [he,add_div]
  exact (norm_add_le _ _).trans (add_le_add (part_tail t (neg_pos.mpr ha) hR)
    (part_tail t hb hr))

def modelError (a b : ℝ) := 3/(-a)^3 + 3/b^3 + 2

theorem part_estimate (ha : a < 0) (hb : 0 < b) (ht : 1 ≤ t) :
    ‖↑(scale t) * part t a b - cis (π/4)‖ ≤ modelError a b / t := by
  let M := 3/(-a)^3+3/b^3
  have hna := neg_pos.mpr ha
  have hm : 0 ≤ M := by unfold M; positivity
  have hp := zero_lt_one.trans_le ht
  have hs : scale t ≤ t :=
    (scale_le hp).trans (sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩)
  have hg : ‖(∫ x : ℝ, gauss t x) - part t a b‖ ≤ M / t^2 :=
    (discarded ha hb t).trans (div_le_div_of_nonneg_left hm (by positivity)
      (pow_le_pow_left₀ hp.le (damp_norm hp) 2))
  apply (norm_sub_le_norm_sub_add_norm_sub _ (full t) _).trans
  rw [modelError,add_div]
  refine add_le_add ?_ (gaussian_error hp)
  rw [norm_sub_rev,full,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (scale_nonneg t)]
  exact (mul_le_mul hs hg (norm_nonneg _) hp.le).trans_eq
    (show t * (M/t^2) = M/t by field_simp)

end StrictPCE.Curved.Saddle
end
end

-- PrimeError.CurvedCenter
section
noncomputable section

open Set Real Filter MeasureTheory

open StrictPCE.Oscillatory

namespace StrictPCE.Curved.Saddle

variable {F : Jet} {a b M K h : ℝ} {E : ℝ → ℂ} {B : ℂ}

lemma inner (hh : 0 < h) (ha : 0 < 1-h) (hk : 1+h ≤ K)
    (hM : 0 ≤ M) (hK : 2 ≤ K) (hB : ‖B‖⁻¹ ≤ h^2)
    (e : Phase (rate 1 1) E B (1-h) (1+h))
    (hf : ∀ x ∈ Icc (1-h) (1+h), Vanishes F M x) :
    ‖corrected F.f weight.f E B (1-h) (1+h)‖ ≤ (2+2*K)*M*h^3 := by
  have hab : 1-h ≤ 1+h := by linarith
  have hp : 0 < K := by linarith
  have he (x : ℝ) (hx : x ∈ Icc (1-h) (1+h)) (hd : |x-1| = h) :
      |(weight.f * F.f) x| ≤ K*M*h := by
    rw [← hd]
    exact (wing_bounds hK (ha.trans_le hx.1) (hx.2.trans hk)
      (by rwa [hd]) (hf _ hx)).1
  have hl := he _ ⟨le_rfl,hab⟩ (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hh])
  have hr := he _ ⟨hab,le_rfl⟩ (by rw [add_sub_cancel_left,abs_of_pos hh])
  have hi : ‖integral F.f E (1-h) (1+h)‖ ≤ M*h^2*(1+h-(1-h)) := by
    refine integral_bound hab e fun x hx => (hf x hx).val.trans ?_
    have hx' : |x-1| ≤ h := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx' 2) hM
  rw [corrected]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_inv]
  exact (add_le_add hi (mul_le_mul hB (edge_bound hab e hl hr)
    (norm_nonneg _) (sq_nonneg _))).trans_eq (by ring)

lemma to_width (hM : 0 ≤ M) (hh : 0 < h) (hB : ‖B‖⁻¹ ≤ h^2) :
    (16*K^2*M/h) / ‖B‖^2 ≤ 16*K^2*M*h^3 := by
  rw [div_eq_mul_inv,← inv_pow]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB 2)
    (by positivity : 0 ≤ 16*K^2*M/h)).trans_eq
  field_simp

theorem zero_remainder (ha : 0 < a) (hk : b ≤ K)
    (hM : 0 ≤ M) (hK : 2 ≤ K) (hh : 0 < h)
    (hl : a ≤ 1-h) (hr : 1+h ≤ b)
    (hB : B ≠ 0) (hb : ‖B‖⁻¹ ≤ h^2)
    (e : Phase (rate 1 1) E B a b) (hF : F.Regular a b)
    (hf : ∀ x ∈ Icc a b, Vanishes F M x) :
    ‖corrected F.f weight.f E B a b‖ ≤ (32*K^2+2+2*K)*M*h^3 := by
  have hmid : 1-h ≤ 1+h := by linarith
  have h1 := hmid.trans hr
  have h2 := hl.trans hmid
  have left (x : ℝ) (hx : x ∈ Icc a (1-h)) : h ≤ |x-1| :=
    le_trans (by linarith [hx.2]) (neg_le_abs _)
  have right (x : ℝ) (hx : x ∈ Icc (1+h) b) : h ≤ |x-1| :=
    le_trans (by linarith [hx.1]) (le_abs_self _)
  have lhs := (wing hl ha (h1.trans hk) hK hM hh left hB (e.mono le_rfl h1)
    (hF.mono le_rfl h1) (fun x hx => hf x (Icc_subset_Icc le_rfl h1 hx))).trans
      (to_width hM hh hb)
  have rhs := (wing hr (ha.trans_le h2) hk hK hM hh right hB (e.mono h2 le_rfl)
    (hF.mono h2 le_rfl) (fun x hx => hf x (Icc_subset_Icc h2 le_rfl hx))).trans
      (to_width hM hh hb)
  have center := inner hh (ha.trans_le hl) (hr.trans hk) hM hK hb (e.mono hl hr)
    (fun x hx => hf x (Icc_subset_Icc hl hr hx))
  rw [← corrected_add h2 hr hF.cf e.continuous,
    ← corrected_add hl hmid (hF.mono le_rfl hr).cf (e.mono le_rfl hr).continuous]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add lhs center)) rhs).trans_eq
  ring

end StrictPCE.Curved.Saddle
end
end

-- PrimeError.CurvedVanishing
section
noncomputable section

open Set Real

open StrictPCE.Oscillatory

namespace StrictPCE.Curved.Saddle

variable {F : Jet} {a b M : ℝ}

lemma first_bound (hF : F.Regular a b) (h1 : 1 ∈ Icc a b) (hd : F.d 1 = 0)
    (h : ∀ x ∈ Icc a b, |F.dd x| ≤ M) (x : ℝ) (hx : x ∈ Icc a b) :
    |F.d x| ≤ M * |x-1| := by
  have hm := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F.d) (f' := F.dd) (C := M)
    (fun y hy => (hF.second y hy).hasDerivWithinAt)
    (fun y hy => by rw [Real.norm_eq_abs]; exact h y hy) h1 hx
  simpa only [hd,sub_zero,Real.norm_eq_abs] using hm

theorem vanishes (hF : F.Regular a b) (h1 : 1 ∈ Icc a b)
    (hf : F.f 1 = 0) (hd : F.d 1 = 0) (hM : 0 ≤ M)
    (h : ∀ x ∈ Icc a b, |F.dd x| ≤ M) (x : ℝ) (hx : x ∈ Icc a b) :
    Vanishes F M x := by
  have hl := first_bound hF h1 hd h
  refine ⟨?_,hl _ hx,h _ hx⟩
  have hs := uIcc_subset_Icc h1 hx
  have hc : Convex ℝ (uIcc 1 x) := convex_Icc _ _
  have he := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F.f) (f' := F.d) (C := M * |x-1|)
    (fun y hy => (hF.first y (hs hy)).hasDerivWithinAt)
    (fun y hy => by
      rw [Real.norm_eq_abs]
      exact (hl _ (hs hy)).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hy) hM))
    left_mem_uIcc right_mem_uIcc
  simpa only [hf,sub_zero,Real.norm_eq_abs,sq,mul_assoc] using he

end StrictPCE.Curved.Saddle
end
end

-- PrimeError.OscillatoryFamily
section
noncomputable section

open Set Filter

namespace StrictPCE.Oscillatory.Jet

def prod (F G : Jet) : Jet := ⟨F.f * G.f, F.step G, F.stepD G⟩

def remove (F G : Jet) (c : ℝ) : Jet where
  f x := F.f x - c * G.f x
  d x := F.d x - c * G.d x
  dd x := F.dd x - c * G.dd x

def dilate (g : ℝ → ℝ) (r : ℝ) : Jet where
  f x := g (r*x)
  d x := deriv g (r*x) * r
  dd x := deriv (deriv g) (r*x) * r * r

variable {a b : ℝ} {F G : Jet}

lemma Regular.prod (hF : F.Regular a b) (hG : G.Regular a b) :
    (F.prod G).Regular a b :=
  ⟨step_first hF hG,step_second hF hG,((hF.cont.mul hG.cf).add (hF.cd.mul hG.cd)).add
    ((hF.cd.mul hG.cd).add (hF.cf.mul hG.cont))⟩

lemma Regular.remove (hF : F.Regular a b) (hG : G.Regular a b) (c : ℝ) :
    (F.remove G c).Regular a b :=
  ⟨fun x hx => (hF.first x hx).sub ((hG.first x hx).const_mul c),
    fun x hx => (hF.second x hx).sub ((hG.second x hx).const_mul c),
    hF.cont.sub (continuous_const.continuousOn.mul hG.cont)⟩

structure Family (F : ℝ → Jet) (S : Set ℝ) (a b : ℝ) : Prop where
  reg : ∀ r ∈ S, (F r).Regular a b
  cf : ContinuousOn (fun z : ℝ × ℝ => (F z.1).f z.2) (S ×ˢ Icc a b)
  cd : ContinuousOn (fun z : ℝ × ℝ => (F z.1).d z.2) (S ×ˢ Icc a b)
  cdd : ContinuousOn (fun z : ℝ × ℝ => (F z.1).dd z.2) (S ×ˢ Icc a b)

namespace Family

variable {S : Set ℝ} {U V : ℝ → Jet}

lemma prod (hu : Family U S a b) (hv : Family V S a b) :
    Family (fun r => (U r).prod (V r)) S a b :=
  ⟨fun r hr => (hu.reg r hr).prod (hv.reg r hr),hu.cf.mul hv.cf,
    (hu.cd.mul hv.cf).add (hu.cf.mul hv.cd),((hu.cdd.mul hv.cf).add (hu.cd.mul hv.cd)).add
      ((hu.cd.mul hv.cd).add (hu.cf.mul hv.cdd))⟩

lemma fixed (hf : F.Regular a b) : Family (fun _ => F) S a b :=
  ⟨fun _ _ => hf,
    hf.cf.comp continuous_snd.continuousOn (fun _ hx => hx.2),
    hf.cd.comp continuous_snd.continuousOn (fun _ hx => hx.2),
    hf.cont.comp continuous_snd.continuousOn (fun _ hx => hx.2)⟩

lemma remove (hu : Family U S a b) (hv : Family V S a b)
    {c : ℝ → ℝ} (hc : ContinuousOn c S) :
    Family (fun r => (U r).remove (V r) (c r)) S a b := by
  have h : ContinuousOn (fun z : ℝ × ℝ => c z.1) (S ×ˢ Icc a b) :=
    hc.comp continuous_fst.continuousOn (fun _ hx => hx.1)
  exact ⟨fun r hr => (hu.reg r hr).remove (hv.reg r hr) _,
    hu.cf.sub (h.mul hv.cf),hu.cd.sub (h.mul hv.cd),hu.cdd.sub (h.mul hv.cdd)⟩

lemma eval_d (hu : Family U S a b) {x : ℝ} (hx : x ∈ Icc a b) :
    ContinuousOn (fun r => (U r).d x) S :=
  hu.cd.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr,hx⟩)

lemma of_dilate {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    Family (dilate g) S a b := by
  have hg' : ContDiff ℝ 1 (deriv g) := ContDiff.deriv' (n := 1) hg
  have hm : Continuous (fun z : ℝ × ℝ => z.1*z.2) := continuous_fst.mul continuous_snd
  refine ⟨?_,(hg.continuous.comp hm).continuousOn,
    ((hg'.continuous.comp hm).mul continuous_fst).continuousOn,
    (((hg'.continuous_deriv_one.comp hm).mul continuous_fst).mul continuous_fst).continuousOn⟩
  intro r _
  have hd (x : ℝ) : HasDerivAt (fun y => r*y) r x := by
    simpa using (hasDerivAt_id' x).const_mul r
  refine ⟨fun x _ => ?_,fun x _ => ?_,?_⟩
  · exact ((hg.differentiable (by norm_num)) (r*x)).hasDerivAt.comp x (hd x)
  · exact (((hg.differentiable_deriv_two (r*x)).hasDerivAt.comp x (hd x))).mul_const r
  · exact (((hg'.continuous_deriv_one.comp (continuous_const.mul continuous_id)).mul
      continuous_const).mul continuous_const).continuousOn

theorem bound (hu : Family U S a b) (hS : IsCompact S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ S, ∀ x ∈ Icc a b, |(U r).dd x| ≤ M := by
  obtain ⟨M,hM⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn hu.cdd
  refine ⟨|M|,abs_nonneg _,fun r hr x hx => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hM (r,x) ⟨hr,hx⟩).trans (le_abs_self _)

end Family

end StrictPCE.Oscillatory.Jet
end
end

-- PrimeError.CurvedStationary
section
noncomputable section

open Real Filter Set

open scoped Topology

open StrictPCE.Oscillatory StrictPCE.Coefficient.Rectangle

namespace StrictPCE.Curved.Saddle

variable {a b : ℝ} {S : Set ℝ} {U : ℝ → Jet}

lemma regular_rate (ha : 0 < a) : (Jet.ofFun (rate 1 1)).Regular a b := by
  refine Jet.regular_of_contDiff fun x hx => ?_
  exact contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id (ha.trans_le hx.1).ne')

lemma regular_coord (ha : 0 < a) : (Jet.ofFun (deriv coord)).Regular a b :=
  Jet.regular_of_contDiff (fun _ hx => coord_C1 (ha.trans_le hx.1))

def centered (F : Jet) := F.remove (Jet.ofFun (deriv coord)) (F.f 1)

def remainder (F : Jet) := (centered F).remove (Jet.ofFun (rate 1 1)) ((centered F).d 1)

lemma f_one (F : Jet) : (remainder F).f 1 = 0 := by
  simp [remainder,centered,Jet.remove,Jet.ofFun,coord_deriv,rate]

lemma d_one (F : Jet) : (remainder F).d 1 = 0 := by
  simp [remainder,Jet.remove,Jet.ofFun,(rate_deriv one_pos).deriv]

lemma centered_family (ha : 0 < a) (h1 : 1 ∈ Icc a b) (hu : Jet.Family U S a b) :
    Jet.Family (fun r => centered (U r)) S a b :=
  hu.remove (Jet.Family.fixed (regular_coord ha))
    (hu.cf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr,h1⟩))

lemma residual_family (ha : 0 < a) (h1 : 1 ∈ Icc a b) (hu : Jet.Family U S a b) :
    Jet.Family (fun r => remainder (U r)) S a b :=
  (centered_family ha h1 hu).remove (Jet.Family.fixed (regular_rate ha))
    ((centered_family ha h1 hu).eval_d h1)

lemma local_remove (t : ℝ) (ha : 0 < a) (hab : a ≤ b)
    {F G : Jet} (hf : F.Regular a b) (hg : G.Regular a b) (c : ℝ) :
    localModel t a b (F.remove G c).f =
      localModel t a b F.f - (c:ℂ)*localModel t a b G.f := by
  have e := damp_phase (b := b) ha t
  have hF := Oscillatory.integrable hab hf.cf e.continuous
  have hG := (Oscillatory.integrable hab hg.cf e.continuous).const_mul (c:ℂ)
  have hw : integral (F.remove G c).f (wave t) a b =
      integral F.f (wave t) a b - (c:ℂ) * integral G.f (wave t) a b := by
    simp only [integral,Jet.remove,Complex.ofReal_sub,Complex.ofReal_mul,sub_mul,mul_assoc,
      intervalIntegral.integral_sub hF hG,intervalIntegral.integral_const_mul]
  rw [localModel,corrected,hw]
  simp only [localModel,corrected,edge,Pi.mul_apply,Jet.remove,
    Complex.ofReal_sub,Complex.ofReal_mul]
  ring

lemma local_decomposition (t : ℝ) (ha : 0 < a) (hl : a < 1) (hr : 1 < b)
    {F : Jet} (hf : F.Regular a b) (hfa : F.f a = 0) (hfb : F.f b = 0) :
    localModel t a b (remainder F).f =
      integral F.f (wave t) a b - (F.f 1:ℂ) * part t (coord a) (coord b) := by
  have hab := (hl.trans hr).le
  have he : localModel t a b F.f = integral F.f (wave t) a b := by
    simp [localModel,corrected,edge,hfa,hfb]
  rw [remainder,centered,local_remove t ha hab (hf.remove (regular_coord ha) (F.f 1))
    (regular_rate ha),local_remove t ha hab hf (regular_coord ha),he]
  simp only [Jet.ofFun,model_eq t ha hl hr,rate_zero t ha hl hr,mul_zero,sub_zero]

lemma small_width (hl : a < 1) (hr : 1 < b) :
    ∀ᶠ t : ℝ in atTop, a ≤ 1-(√t)⁻¹ ∧ 1+(√t)⁻¹ ≤ b := by
  have hh : Tendsto (fun t : ℝ => (√t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  filter_upwards [hh.eventually (gt_mem_nhds (sub_pos.mpr hl)),
    hh.eventually (gt_mem_nhds (sub_pos.mpr hr))] with t hu hv
  change (√t)⁻¹ < 1-a at hu
  change (√t)⁻¹ < b-1 at hv
  constructor <;> linarith

def residualCost (b M : ℝ) := (32*b^2+2+2*b)*M

lemma local_residual {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (ha : 0 < a)
    (hl : a ≤ 1-(√t)⁻¹) (hr : 1+(√t)⁻¹ ≤ b) (hb : 2 ≤ b)
    {F : Jet} (hf : F.Regular a b) (hf1 : F.f 1 = 0) (hd1 : F.d 1 = 0)
    (hm : ∀ x ∈ Icc a b, |F.dd x| ≤ M) :
    ‖↑(scale t) * localModel t a b F.f‖ ≤ residualCost b M / t := by
  have hp := Real.sqrt_pos.mpr ht
  have hn : ‖damp t‖⁻¹ ≤ (√t)⁻¹^2 := by
    rw [inv_pow,Real.sq_sqrt ht.le]
    exact inv_anti₀ ht (damp_norm ht)
  have h1 : (1:ℝ) ∈ Icc a b := ⟨by linarith [inv_pos.mpr hp],by linarith [inv_pos.mpr hp]⟩
  have hh := zero_remainder ha (le_refl b) hM hb (inv_pos.mpr hp)
    hl hr (damp_ne t) hn (damp_phase ha t) hf (vanishes hf h1 hf1 hd1 hM hm)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (scale_nonneg _)]
  apply (mul_le_mul (scale_le ht) hh (norm_nonneg _) hp.le).trans_eq
  unfold residualCost
  field_simp
  rw [sq_sqrt ht.le,mul_comm M]

theorem uniform_stationary (ha : 0 < a) (hl : a < 1) (hb : 2 ≤ b)
    (hs : IsCompact S) (hu : Jet.Family U S a b)
    (hlf : ∀ r ∈ S, (U r).f a = 0) (hrf : ∀ r ∈ S, (U r).f b = 0)
    (hone : ∀ r ∈ S, |(U r).f 1| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ r ∈ S,
      ‖↑(scale t) * integral (U r).f (wave t) a b -
        ((U r).f 1:ℂ)*cis (π/4)‖ ≤ C/t := by
  have hr : 1 < b := by linarith
  have hV := residual_family ha ⟨hl.le,hr.le⟩ hu
  obtain ⟨M,hM,hbound⟩ := hV.bound hs
  have hca := coord_neg ha hl
  have hca0 := neg_pos.mpr hca
  have hcb := coord_pos hr
  have hb' := one_pos.trans hr
  refine ⟨residualCost b M + modelError (coord a) (coord b),?_,?_⟩
  · unfold residualCost modelError
    positivity
  filter_upwards [small_width hl hr,eventually_ge_atTop (1:ℝ)] with t hwidth ht
  intro r hR
  have hq := local_residual (zero_lt_one.trans_le ht) hM ha hwidth.1 hwidth.2 hb
    (hV.reg r hR) (f_one _) (d_one _) (hbound r hR)
  rw [local_decomposition t ha hl hr (hu.reg r hR) (hlf r hR) (hrf r hR)] at hq
  have he := part_estimate hca hcb ht
  have hm : ‖((U r).f 1:ℂ) * (↑(scale t) * part t (coord a) (coord b) -
      cis (π/4))‖ ≤ modelError (coord a) (coord b)/t := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hone r hR)).trans he
  have hc := (norm_add_le _ _).trans (add_le_add hq hm)
  rw [add_div]
  convert hc using 2
  ring

end StrictPCE.Curved.Saddle
end
end

-- PrimeError.CurvedLocal
section
noncomputable section

open Set Real Filter

open MeasureTheory (volume)

open scoped Topology

open StrictPCE.Oscillatory StrictPCE.Coefficient.Rectangle StrictPCE.Mellin

namespace StrictPCE.Curved

namespace Saddle

def multiplier (z : ℝ) := exp (phi z) / √z

lemma regular_multiplier {a b : ℝ} (ha : 0 < a) :
    (Jet.ofFun multiplier).Regular a b := by
  refine Jet.regular_of_contDiff fun x hx => ?_
  have hp := ha.trans_le hx.1
  exact ((analytic_phi hp).contDiffAt.exp).div (contDiffAt_id.sqrt hp.ne') (sqrt_pos.mpr hp).ne'

lemma multiplier_one : multiplier 1 = 1 := by simp [multiplier,phi_one]

lemma cancel (t x : ℝ) : (↑(exp (phi x)):ℂ) * wave t x = cis (t*phi x) := by
  rw [wave,Complex.ofReal_exp,← Complex.exp_add,cis,damp,Complex.ofReal_mul]
  congr 1
  ring

end Saddle

namespace Window

variable (w : Window)

def ampl (r : ℝ) := (Jet.dilate w.g r).prod (Jet.ofFun Saddle.multiplier)

def params := Icc (w.a/2) 2

def lower := w.a/2

def upper := 2/w.a

lemma lower_pos : 0 < w.lower := half_pos w.pos

lemma lower_lt : w.lower < 1 := by unfold lower; linarith [w.small]

lemma upper_ge : 2 ≤ w.upper := by
  rw [upper, le_div_iff₀ w.pos]
  linarith [w.small]

lemma regular_ampl : Jet.Family w.ampl w.params w.lower w.upper :=
  (Jet.Family.of_dilate w.smooth).prod (Jet.Family.fixed
    (Saddle.regular_multiplier w.lower_pos))

lemma interval {r : ℝ} (hr : r ∈ w.params) :
    0 < r ∧ r*w.lower ≤ w.a ∧ 1 ≤ r*w.upper := by
  have ha := w.pos
  refine ⟨w.lower_pos.trans_le hr.1,?_,?_⟩
  · unfold lower
    nlinarith [hr.2]
  · rw [upper,← mul_div_assoc,le_div_iff₀ ha]
    linarith [hr.1]

lemma ampl_one (r : ℝ) : (w.ampl r).f 1 = w.g r := by
  simp [ampl,Jet.prod,Jet.dilate,Jet.ofFun,Saddle.multiplier_one]

lemma ampl_zero {r x : ℝ} (hx : r*x ∉ Ioo w.a 1) : (w.ampl r).f x = 0 := by
  simp [ampl,Jet.prod,Jet.dilate,(w.vanishes hx).eq_of_nhds]

theorem local_stationary :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ r ∈ w.params,
      ‖↑(Saddle.scale t) * integral (w.ampl r).f (Saddle.wave t) w.lower w.upper -
        (w.g r:ℂ) * cis (π/4)‖ ≤ C/t := by
  simp_rw [← w.ampl_one]
  apply Saddle.uniform_stationary w.lower_pos w.lower_lt w.upper_ge
    isCompact_Icc w.regular_ampl
  · exact fun _ hr => w.ampl_zero (fun hx => (not_lt_of_ge (w.interval hr).2.1) hx.1)
  · exact fun _ hr => w.ampl_zero (fun hx => (not_lt_of_ge (w.interval hr).2.2) hx.2)
  · intro r _
    rw [w.ampl_one,abs_of_nonneg (w.bounds r).1]
    exact (w.bounds r).2

lemma wave_zero (T t : ℝ) {y : ℝ} (hy : y ∉ Ioo w.a 1) :
    w.wave T t y = 0 := by
  simp [wave,base,(w.vanishes hy).eq_of_nhds]

lemma extended_integral (T t : ℝ) {r : ℝ} (hr : r ∈ w.params) :
    (∫ y in w.a..1, w.wave T t y) = ∫ y in r*w.lower..r*w.upper, w.wave T t y := by
  obtain ⟨_,hl,hu⟩ := w.interval hr
  have h₁ : ContinuousOn (w.wave T t) (Icc (r*w.lower) w.a) :=
    continuousOn_const.congr fun _ hx => w.wave_zero T t (fun h => (not_lt_of_ge hx.2) h.1)
  have h₂ : ContinuousOn (w.wave T t) (Icc 1 (r*w.upper)) :=
    continuousOn_const.congr fun _ hx => w.wave_zero T t (fun h => (not_lt_of_ge hx.1) h.2)
  have h₃ := (w.cont_wave T t).intervalIntegrable_of_Icc (μ := volume) w.small.le
  have h₄ := h₁.intervalIntegrable_of_Icc (μ := volume) hl
  have h₅ := h₂.intervalIntegrable_of_Icc (μ := volume) hu
  have hf : (∫ y in r*w.lower..w.a, w.wave T t y) = 0 := by
    have he : EqOn (w.wave T t) (fun _ => 0) (uIcc (r*w.lower) w.a) := by
      rw [uIcc_of_le hl]
      exact fun _ hx => w.wave_zero T t (fun h => (not_lt_of_ge hx.2) h.1)
    rw [intervalIntegral.integral_congr he]
    simp
  have hg : (∫ y in (1:ℝ)..r*w.upper, w.wave T t y) = 0 := by
    have he : EqOn (w.wave T t) (fun _ => 0) (uIcc 1 (r*w.upper)) := by
      rw [uIcc_of_le hu]
      exact fun _ hx => w.wave_zero T t (fun h => (not_lt_of_ge hx.1) h.2)
    rw [intervalIntegral.integral_congr he]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (h₄.trans h₃) h₅,
    ← intervalIntegral.integral_add_adjacent_intervals h₄ h₃,hf,hg,zero_add,add_zero]

lemma scale_base {T t r z : ℝ} (hT : 0 < T) (hr : 0 < r)
    (he : T*r = t) :
    Saddle.scale T * (r * w.base (r*z)) =
      Saddle.scale t * (w.g (r*z) / √z) := by
  have hs : Saddle.scale t = Saddle.scale T * √r := by
    rw [Saddle.scale,Saddle.scale,← Real.sqrt_mul (by positivity),← he,div_mul_eq_mul_div]
  rw [hs,base,sqrt_mul hr.le]
  have h : r / √r = √r := by
    rw [div_eq_iff (sqrt_pos.mpr hr).ne',← sq,sq_sqrt hr.le]
  rw [show r*(w.g (r*z)/(√r*√z)) = (r/√r)*(w.g (r*z)/√z) by ring,h]
  ring

lemma rotated_wave {T t r : ℝ} (hT : 0 < T) (hr : 0 < r) (he : T*r = t)
    {z : ℝ} (hz : 0 < z) :
    (Saddle.scale T:ℂ) * ((r:ℂ) * w.wave T t (r*z)) =
      cis (t - t*log r) *
        (↑(Saddle.scale t) * (↑((w.ampl r).f z) * Saddle.wave t z)) := by
  have hc : carrier T t (r*z) = t - t*log r + t*Saddle.phi z := by
    rw [carrier,← mul_assoc,he,log_mul hr.ne' hz.ne',Saddle.phi]
    ring
  rw [wave,hc,cis_add]
  have hv : (w.ampl r).f z =
      w.g (r*z) / √z * exp (Saddle.phi z) := by
    change w.g (r*z) * (exp (Saddle.phi z) / √z) = _
    ring
  rw [hv,Complex.ofReal_mul, mul_assoc _ _ (Saddle.wave t z), Saddle.cancel]
  have hs : (Saddle.scale T:ℂ) * ((r:ℂ) * ↑(w.base (r*z))) =
      ↑(Saddle.scale t) * (↑(w.g (r*z) / √z) : ℂ) := by
    exact_mod_cast w.scale_base (z := z) hT hr he
  linear_combination (cis (t - t*log r) * cis (t*Saddle.phi z)) * hs

theorem packet_eq {T t : ℝ} (hT : 0 < T) (hr : t/T ∈ w.params) :
    w.packet T t = cis (t - t*log (t/T)) * (↑(Saddle.scale t) *
      integral (w.ampl (t/T)).f (Saddle.wave t) w.lower w.upper) := by
  have hp := (w.interval hr).1
  have he := intervalIntegral.smul_integral_comp_mul_left (a := w.lower) (b := w.upper)
    (w.wave T t) (t/T)
  rw [packet,w.extended_integral T t hr,← he,Complex.real_smul,integral]
  simp only [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [uIcc_of_le (w.lower_lt.le.trans (by linarith [w.upper_ge]))] at hz
  exact w.rotated_wave hT hp (mul_div_cancel₀ t hT.ne') (w.lower_pos.trans_le hz.1)

end Window

end StrictPCE.Curved
end
end

-- PrimeError.CurvedUniform
section
noncomputable section

open Set Real Filter MeasureTheory

open StrictPCE.Oscillatory StrictPCE.Coefficient.Rectangle StrictPCE.Mellin

namespace StrictPCE.Curved.Window

variable (w : Window)

lemma inside :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ T : ℝ, 0 < T → t/T ∈ w.params →
      ‖w.packet T t - w.lead T t‖ ≤ C/t := by
  obtain ⟨C,hC,h⟩ := w.local_stationary
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with t ht
  intro T hT hm
  rw [w.packet_eq hT hm,lead,saddle,cis_add,mul_left_comm (w.g _ : ℂ),
    ← mul_sub,norm_mul,norm_cis,one_mul]
  exact ht _ hm

lemma compare {T t : ℝ} (hT : 0 < T) (hm : t/T ∈ w.params) :
    1/t ≤ (10/w.a) * poisson T t := by
  have h₁ : w.a/2*T ≤ t := (le_div_iff₀ hT).mp hm.1
  have h₂ : t ≤ 2*T := (div_le_iff₀ hT).mp hm.2
  have ha := w.pos
  have ht := lt_of_lt_of_le (by positivity : 0 < w.a/2*T) h₁
  have h₃ : T^2+t^2 ≤ 5*T^2 := by nlinarith
  rw [poisson,div_mul_div_comm,div_le_div_iff₀ ht (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right h₁ hT.le, mul_le_mul_of_nonneg_left h₃ ha.le]

theorem packet_estimate : w.PacketEstimate := by
  obtain ⟨C,hC,h⟩ := w.inside
  obtain ⟨D,hD,hd⟩ := w.far
  obtain ⟨t₀,ht₀⟩ := eventually_atTop.1 h
  have ha := w.pos
  refine ⟨max D (C*(10/w.a)),le_max_of_le_left hD,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (t₀/(w.a/2))] with T hT h₀
  intro t
  have hp := zero_lt_one.trans_le hT
  have hn : 0 ≤ poisson T t := by unfold poisson; positivity
  by_cases he : outer w.a T t
  · exact (hd T hT t he).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  have hl : w.a/2*T ≤ t := by
    have hh : w.a*T/2 < t := lt_of_not_ge (fun h => he (Or.inl h))
    linarith
  have hr : t ≤ 2*T := le_of_not_ge (fun h => he (Or.inr h))
  have hm : t/T ∈ w.params := ⟨(le_div_iff₀ hp).mpr hl,(div_le_iff₀ hp).mpr hr⟩
  have ht : t₀ ≤ t := by
    rw [div_le_iff₀ (by positivity),mul_comm T] at h₀
    exact h₀.trans hl
  apply (ht₀ t ht T hp hm).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)
  rw [mul_assoc,← mul_one_div]
  exact mul_le_mul_of_nonneg_left (w.compare hp hm) hC

end StrictPCE.Curved.Window
end
end

-- PrimeError.ReflectedSize
section
noncomputable section

open Filter Real

open StrictPCE.Coefficient.Rectangle StrictPCE.SmoothLift

namespace StrictPCE.Curved

variable {T Y δ S : ℝ}

lemma ratio_lower (hT : 1 < T) {i : Pair} (hi : i ∈ support T) :
    1 / √T ≤ ratio i := by
  have ht := zero_lt_one.trans hT
  obtain ⟨hd,hk,hd',_⟩ := support_coordinates hT hi
  have ha : (i.1:ℝ) ≤ √T :=
    hd'.trans ((rpow_le_rpow_of_exponent_le hT.le (by norm_num : (29/60:ℝ) ≤ 1/2)).trans_eq
      (sqrt_eq_rpow T).symm)
  have hb : (1:ℝ) ≤ i.2 := by exact_mod_cast (show 1 ≤ i.2 from hk)
  unfold ratio
  exact (div_le_div_of_nonneg_right hb (sqrt_nonneg _)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ha)

lemma translated_height (hT : 1 < T) (hδ : δ ∈ Set.Icc (0:ℝ) (1/6))
    {i : Pair} (hi : i ∈ support T) :
    T * √T ≤ T^(2+δ) * ratio i ∧ T^(2+δ) * ratio i ≤ T^2 * √T := by
  have ht := zero_lt_one.trans hT
  have h₁ : T ^ (2:ℕ) ≤ T^(2+δ) := by
    rw [← Real.rpow_natCast T 2]
    exact rpow_le_rpow_of_exponent_le hT.le (by push_cast; linarith [hδ.1])
  have h₂ : T^(2+δ) ≤ T^2 * √T := by
    rw [sqrt_eq_rpow,← Real.rpow_natCast T 2,← Real.rpow_add ht]
    exact rpow_le_rpow_of_exponent_le hT.le (by push_cast; linarith [hδ.2])
  refine ⟨?_,(mul_le_of_le_one_right (by positivity) (ratio_length hT hi).2.1).trans h₂⟩
  have he : T * √T = T^2*(1/√T) := by
    field_simp
    rw [sq_sqrt ht.le]
  rw [he]
  exact mul_le_mul h₁ (ratio_lower hT hi) (by positivity) (by positivity)

lemma reciprocal_height (hT : 4 ≤ T) (hY : T * √T ≤ Y)
    (hs : S = reciprocalScale T Y) :
    0 < Y ∧ 2 ≤ S ∧ T ≤ S^2 := by
  have ht : 0 < T := by linarith
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hl : √T ≤ S := by
    rw [hs,reciprocalScale, le_div_iff₀ ht,mul_comm (√T)]
    exact hY.trans (le_mul_of_one_le_left hy.le (by linarith [Real.pi_gt_three]))
  have h₂ : (2:ℝ) ≤ √T := Real.le_sqrt_of_sq_le (by norm_num; exact hT)
  exact ⟨hy,h₂.trans hl,
    (Real.sqrt_le_iff.mp hl).2⟩

lemma reciprocal_size (hT : 0 < T) (hY : Y ≤ T^2 * √T) :
    √Y / T ≤ T^(1/4:ℝ) := by
  rw [div_le_iff₀ hT]
  apply (sqrt_le_sqrt hY).trans
  rw [sqrt_mul (sq_nonneg _),sqrt_sq hT.le,sqrt_eq_rpow,sqrt_eq_rpow,
    ← rpow_mul hT.le,show (1/2:ℝ)*(1/2) = 1/4 by norm_num,mul_comm]

lemma of_rotated {z : ℂ} {B : ℝ} (h : ∀ q : ℝ, |(z * cis q).re| ≤ B) :
    ‖z‖ ≤ 2*B := by
  have hr := h 0
  have hi := h (-π/2)
  simp [cis] at hr
  simp [cis,Complex.exp_neg_pi_div_two_mul_I] at hi
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)

end StrictPCE.Curved
end
end

-- integration.ReflectedSample
section
noncomputable section

open Filter Real

open StrictPCE.Mellin StrictPCE.Coefficient.Rectangle

namespace StrictPCE.Curved.Window

variable (w : Window)

theorem reciprocal_twist (hRH : RiemannHypothesis) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ Y : ℝ, T * √T ≤ Y → Y ≤ T^2 * √T →
      ‖twisted xiOrdinate (xiCount T) (cutoff w.g xiOrdinate T) (log Y) +
        ↑(√Y) * shiftedPrime w.g T Y‖ ≤ B * T^(1/4:ℝ) := by
  obtain ⟨C,hC,h⟩ := w.packet_estimate
  have ha := w.pos
  have hv := w.variation_nonneg
  refine ⟨2*(16*C+(w.variation+2/w.a)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),h,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T ht he hl
  intro Y h₁ h₂
  have hp : 0 < T := by linarith
  obtain ⟨hy,hs,hs'⟩ := reciprocal_height ht h₁ rfl
  have hlog : log T ≤ 4 * T^(1/4:ℝ) :=
    (log_le_rpow_div hp.le (by norm_num : (0:ℝ) < 1/4)).trans_eq (by ring)
  have hbound := of_rotated (fun q => w.rotated_twist hRH q (by linarith) hl hy hs rfl hs' hC he)
  apply hbound.trans
  rw [mul_assoc 2 (16*C+(w.variation+2/w.a)),add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
  · linarith only [mul_le_mul_of_nonneg_left hlog hC]
  · rw [mul_comm (√Y / T)]
    exact mul_le_mul_of_nonneg_left (reciprocal_size hp h₂) (by positivity)

end StrictPCE.Curved.Window
end
end

-- integration.CurvedRational
section
noncomputable section

open Real Filter Finset

open StrictPCE.Coefficient.Rectangle StrictPCE.Mellin StrictPCE.SmoothLift

namespace StrictPCE.Curved.Window

variable (w : Window)

lemma kernel_formula (hRH : RiemannHypothesis) {T : ℝ} (hT : 1 < T)
    {i : Pair} (hi : i ∈ support T) (ha : 2 ≤ w.a * primeScale T i) :
    Summable (fun j => w.kernel T (length T (ratio i)) (xiOrdinate j)) ∧
    |√(ratio i) * primeTwist w.g i (primeScale T i) +
        ∑' j, w.kernel T (length T (ratio i)) (xiOrdinate j)| ≤
      (w.slope/(2*π))/√(ratio i) + 1/w.a := by
  obtain ⟨hX,hx,hr,_⟩ := ratio_length hT hi
  let R := primeScale T i
  have hr' : R = length T (ratio i) := hr
  have hp : 0 < R := by rw [hr']; exact length_pos (zero_lt_one.trans hT) hX
  have h : 1 < w.a * R := lt_of_lt_of_le (by norm_num) ha
  let s := w.test (ratio i) hp h
  obtain ⟨hc,_,he⟩ := sampled_formula s hRH (w.real_test (ratio i) hp h)
  have hh (t : ℝ) : 2 * s.cosine t = w.kernel T (length T (ratio i)) t := by
    rw [w.cosine_eq hX hp hr h t,hr']
  have hk := (hc.mul_left 2).congr (fun j => hh (xiOrdinate j))
  refine ⟨hk,?_⟩
  have hpr : primeSum s = √(ratio i) * primeTwist w.g i R :=
    w.sum_eq hp h i
  have hq : 2 * samples s xiOrdinate = ∑' j, w.kernel T (length T (ratio i)) (xiOrdinate j) := by
    rw [samples,← tsum_mul_left]
    exact tsum_congr fun _ => hh _
  have hm : |mainTerm s| ≤ (w.slope/(2*π))/√(ratio i) := w.main_bound hX hp
  have hz : |residue s| ≤ 1/w.a := by
    refine (residue_bound s (M := √(ratio i)) ha ?_).trans (w.simple_trivial hx hp ha)
    intro x hx'
    change ‖(w.amplitude (ratio i) R x:ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact w.norm_le _ _ _
  rw [← hq,← hpr,he]
  exact (abs_sub _ _).trans (add_le_add hm hz)

theorem single_twist (hRH : RiemannHypothesis) (hw : w.PacketEstimate) :
    SingleTwist w.g xiOrdinate xiCount := by
  obtain ⟨C,hC,h⟩ := hw
  have ha := w.pos
  have hs := w.slope_nonneg
  refine ⟨16*C + w.slope/(2*π) + 1/w.a,by positivity,?_⟩
  filter_upwards [h,w.support_length,eventually_ge_atTop 3,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T he hR ht hl
  intro i hi
  have hT : 1 < T := by linarith
  have hp := zero_lt_one.trans hT
  obtain ⟨hX,_,_,hx⟩ := ratio_length hT hi
  obtain ⟨hsum,hbound⟩ := w.kernel_formula hRH hT hi (hR i hi)
  have herr := summed_error hRH ht hl (by positivity : 0 ≤ 2*C) hsum
    (w.projection T (ratio i)) (w.projection_cut hp _) (w.error_of_packet hp hX he)
  apply le_trans _ (w.envelope hC hT hx)
  rw [stationaryGap,w.projection_sum]
  change |(∑ j ∈ range (xiCount T), w.projection T (ratio i) (xiOrdinate j)) +
    √(ratio i) * primeTwist w.g i (primeScale T i)| ≤ _
  have hu := (abs_add_le _ _).trans (add_le_add herr hbound)
  rw [show ∀ a b c : ℝ, a - b + (c + b) = a + c by intros; ring] at hu
  simpa only [add_assoc] using hu

theorem window_stationary (hRH : RiemannHypothesis)
    (hg : ∀ n : ℕ, (ofWidth (width_pos n) (width_le n)).PacketEstimate) :
    WindowStationary xiOrdinate xiCount :=
  fun n => (ofWidth (width_pos n) (width_le n)).single_twist hRH (hg n)

end StrictPCE.Curved.Window
end
end

-- PrimeError.SignedPoisson
section
noncomputable section

open ArithmeticFunction StrictPCE.Mellin

namespace StrictPCE.Poisson

theorem real_transform_signed {T a x C P J Z V S : ℝ}
    (hT : 0 < T) (ha : T ≤ a) (hx : 1 < x) (hC : |C| ≤ 2/a)
    (hJ : |J| ≤ 2*x/a + 1/a) (hZ : |Z - Real.sqrt x*S| ≤ 1/a)
    (hV : |V| ≤ 3/a * (1/Real.log x) + 1/a * trivialTotal)
    (he : P + C = J - Z - V) :
    |S + P / Real.sqrt x| ≤
      (errorConstant - 1)/T * (1 + Real.sqrt x + 1/Real.log x) := by
  have hs := Real.sqrt_pos_of_pos (zero_lt_one.trans hx)
  have hz : |Z + P - Real.sqrt x * (S + P / Real.sqrt x)| ≤ 1/a := by
    rw [mul_add,mul_div_cancel₀ _ hs.ne',add_sub_add_right_eq_sub]
    exact hZ
  have hb := real_transform_bound hT ha hx hC (le_refl 0) hJ hz hV (by linarith)
  simpa only [zero_div,zero_add] using hb

theorem primeWeight_lower {u v : ℕ} {a T : ℝ} (hv : 1 ≤ v) (hu : v < u) (ha : 2 ≤ a) :
    (∑ n ∈ Finset.Icc 1 ⌊T⌋₊, if u = n*v then Λ n / Real.sqrt (n:ℝ) else 0) ≤
    (∑' n, primeWeight ((u:ℝ)/v) a n) / Real.sqrt ((u:ℝ)/v) := by
  have hv' : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v from hv)
  have hx : 1 ≤ (u:ℝ)/v := (one_le_div hv').mpr (by exact_mod_cast hu.le)
  have hs := summable_primeWeight hx ha
  have hn := primeWeight_nonneg (zero_le_one.trans hx) a
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (hs.sum_le_tsum (Finset.Icc 1 ⌊T⌋₊) (fun n _ => hn n)) (Real.sqrt_nonneg _))
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun n h => ?_
  split
  next he =>
    have hn' : 0 < (n:ℝ) := by
      exact_mod_cast (show 0 < n from (Finset.mem_Icc.mp h).1)
    have hm : (u:ℝ)/v = n := (div_eq_iff hv'.ne').mpr (by exact_mod_cast he)
    rw [hm,primeWeight,ite_eq_right (lt_irrefl _),div_self hn'.ne',Real.one_rpow,mul_one]
  next => exact div_nonneg (hn n) (Real.sqrt_nonneg _)

theorem rational_signed_bound {T x P S M : ℝ} (hT : 0 < T) (hx : 1 < x)
    (hlo : M ≤ P / Real.sqrt x) (hhi : P / Real.sqrt x ≤ M + T⁻¹)
    (hs : |S + P / Real.sqrt x| ≤
      (errorConstant - 1)/T * (1 + Real.sqrt x + 1/Real.log x)) :
    |S + M| ≤ errorConstant/T * (1 + Real.sqrt x + 1/Real.log x) := by
  have h₀ : |S + M| ≤ T⁻¹ + (errorConstant - 1)/T * (1 + Real.sqrt x + 1/Real.log x) := by
    rcases abs_le.mp hs with ⟨hl,hr⟩
    have ht : 0 < T⁻¹ := by positivity
    exact abs_le.mpr ⟨by linarith only [hl,hhi],by linarith only [hr,hlo,ht]⟩
  have hlog := Real.log_pos hx
  have h₁ := le_mul_of_one_le_right (inv_nonneg.mpr hT.le)
    (show 1 ≤ 1 + Real.sqrt x + 1/Real.log x by
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (by positivity))
  exact h₀.trans (by simp only [div_eq_mul_inv] at h₁ ⊢; linarith only [h₁])

end StrictPCE.Poisson
end
end

-- PrimeError.FullWeightsArithmetic
section
noncomputable section

open Finset ArithmeticFunction

namespace StrictPCE.FullWeights

def h (d : ℕ) : ℝ := (moebius d : ℝ) * d / (d.totient : ℝ)

def P (V : ℕ) : ℝ := ∑ q ∈ Ioc 1 V with q.Prime, Real.log q / ((q : ℝ) - 1)

def powerAt (q b : ℕ) : ℝ :=
  if b.minFac = q ∧ IsPrimePow b then 1 / (b : ℝ) else 0

def L (q U : ℕ) : ℝ := ∑ b ∈ Ioc 1 U, powerAt q b

def B (q U : ℕ) : ℝ := 1 / ((q : ℝ) - 1) - L q U

def growth (d U : ℕ) : ℝ :=
  ∑ b ∈ Ioc 1 U, vonMangoldt b / (b : ℝ) * h (strip d b.minFac)

def denomGrowth (d V : ℕ) : ℝ := ∑ b ∈ Ioc 1 V, vonMangoldt b / (b : ℝ) * h (d*b)

lemma powerAt_criterion {q b : ℕ} (hq : q.Prime) :
    b.minFac = q ∧ IsPrimePow b ↔ ∃ s : ℕ, 0 < s ∧ b = q^s := by
  constructor
  · rintro ⟨he, hb⟩
    obtain ⟨p,s,hp,hs,rfl⟩ := (isPrimePow_nat_iff b).mp hb
    rw [Nat.pow_minFac hs.ne', hp.minFac_eq] at he
    exact ⟨s, hs, by rw [he]⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(Nat.pow_minFac hs.ne').trans hq.minFac_eq, (isPrimePow_nat_iff _).mpr
      ⟨q,s,hq,hs,rfl⟩⟩

lemma h_coprime {a b : ℕ} (hab : a.Coprime b) : h (a*b) = h a * h b := by
  rw [h, h, h, Nat.totient_mul hab, isMultiplicative_moebius.map_mul_of_coprime hab]
  push_cast
  ring

lemma h_prime {q : ℕ} (hq : q.Prime) : h q = -(q : ℝ) / ((q : ℝ) - 1) := by
  rw [h, moebius_apply_prime hq, Nat.totient_prime hq, Nat.cast_sub hq.one_lt.le]
  push_cast
  ring

lemma h_zero {d : ℕ} (hn : ¬Squarefree d) : h d = 0 := by
  simp [h, moebius_eq_zero_of_not_squarefree hn]

lemma h_zero_of_square {q d : ℕ} (hq : q.Prime) (hqd : q*q ∣ d) : h d = 0 :=
  h_zero fun hs => Nat.squarefree_iff_prime_squarefree.mp hs q hq hqd

lemma h_strip_of_squarefree {d q : ℕ} (hd : Squarefree d) (hq : q.Prime) (hqd : q ∣ d) :
    h (strip d q) = h d * (-(1 - 1/(q : ℝ))) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hcop : q.Coprime (strip d q) := Nat.coprime_ordCompl hq hd.ne_zero
  have he : q * strip d q = d := by
    rw [strip, Nat.factorization_eq_one_of_squarefree hd hq hqd, pow_one, Nat.mul_div_cancel' hqd]
  have hh : h d = h q * h (strip d q) := by
    exact (congrArg h he).symm.trans (h_coprime hcop)
  rw [hh, h_prime hq]
  have hx : (q : ℝ) - 1 ≠ 0 := by linarith
  field_simp

lemma h_strip_of_not_dvd {d q : ℕ} (hq : q.Prime) (hqd : ¬q ∣ d) :
    h (strip d q) = h d :=
  congrArg h ((Nat.ordCompl_eq_self_iff_zero_or_not_dvd d hq).mpr (Or.inr hqd))

private lemma growth_correction {d b : ℕ} (hs : Squarefree d) (hb : 1 < b) :
    vonMangoldt b / (b : ℝ) * h (strip d b.minFac) =
      h d * (vonMangoldt b / (b : ℝ) -
        ∑ q ∈ d.primeFactors, Real.log q * (2 - 1/(q : ℝ)) * powerAt q b) := by
  by_cases hp : IsPrimePow b
  · have hq := Nat.minFac_prime hb.ne'
    have he : (∑ q ∈ d.primeFactors, Real.log q * (2 - 1/(q : ℝ)) * powerAt q b) =
        if b.minFac ∈ d.primeFactors then
          Real.log b.minFac * (2 - 1/(b.minFac : ℝ)) * (1 / (b : ℝ)) else 0 := by
      simp only [powerAt, hp, and_true, mul_ite, mul_zero]
      rw [sum_ite_eq]
    rw [he, vonMangoldt_apply, ite_eq_left hp]
    by_cases hdiv : b.minFac ∣ d
    · rw [ite_eq_left (Nat.mem_primeFactors.mpr ⟨hq,hdiv,hs.ne_zero⟩),
        h_strip_of_squarefree hs hq hdiv]
      ring
    · rw [ite_eq_right (fun h => hdiv (Nat.mem_primeFactors.mp h).2.1),
        h_strip_of_not_dvd hq hdiv]
      ring
  · simp [powerAt, hp, vonMangoldt_eq_zero_iff.mpr hp]

theorem growth_squarefree {d : ℕ} (hs : Squarefree d) (U : ℕ) :
    growth d U =
      h d * (M U - ∑ q ∈ d.primeFactors, Real.log q * (2 - 1/(q : ℝ)) * L q U) := by
  unfold growth M L
  simp_rw [mul_sum]
  rw [sum_comm (s := d.primeFactors), ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun b hb => growth_correction hs (mem_Ioc.mp hb).1

theorem denomGrowth_formula (d V : ℕ) :
    denomGrowth d V = h d * (-P V +
      ∑ q ∈ d.primeFactors, if q ≤ V then Real.log q / ((q : ℝ) - 1) else 0) := by
  have correction : (∑ q ∈ d.primeFactors,
      if q ≤ V then Real.log q / ((q : ℝ) - 1) else 0) =
      ∑ b ∈ Ioc 1 V, if b ∈ d.primeFactors then Real.log b / ((b : ℝ) - 1) else 0 := by
    rw [← sum_filter, ← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext q
    simp only [mem_filter, mem_Ioc]
    exact ⟨fun h => ⟨⟨(Nat.mem_primeFactors.mp h.1).1.one_lt,h.2⟩,h.1⟩,
      fun h => ⟨h.2,h.1.2⟩⟩
  by_cases hd : d = 0
  · subst d
    simp [denomGrowth, h]
  rw [correction, P, sum_filter, ← sum_neg_distrib, ← sum_add_distrib, mul_sum, denomGrowth]
  refine sum_congr rfl fun b _ => ?_
  by_cases hp : b.Prime
  · rw [ite_eq_left hp, vonMangoldt_apply_prime hp]
    by_cases hbd : b ∣ d
    · rw [ite_eq_left (Nat.mem_primeFactors.mpr ⟨hp,hbd,hd⟩),
        h_zero_of_square hp (mul_dvd_mul hbd (dvd_refl b))]
      ring
    · have hcop := (hp.coprime_iff_not_dvd.mpr hbd).symm
      have hb : (0 : ℝ) < b := by exact_mod_cast hp.pos
      rw [ite_eq_right (fun h => hbd (Nat.mem_primeFactors.mp h).2.1),
        h_coprime hcop, h_prime hp]
      field_simp
      ring
  · rw [ite_eq_right hp, ite_eq_right (fun h => hp (Nat.mem_primeFactors.mp h).1)]
    by_cases hpow : IsPrimePow b
    · have hz : h (d*b) = 0 := h_zero fun hdb =>
        hp (Nat.squarefree_and_prime_pow_iff_prime.mp
          ⟨hdb.squarefree_of_dvd (dvd_mul_left _ _),hpow⟩)
      rw [hz]
      ring
    · rw [vonMangoldt_eq_zero_iff.mpr hpow]
      ring

end StrictPCE.FullWeights
end
end

-- PrimeError.FullWeightsEuler
section
noncomputable section

open Finset ArithmeticFunction

namespace StrictPCE.FullWeights.Euler

def primes (S : Finset ℕ) : Prop := ∀ q ∈ S, Nat.Prime q

end StrictPCE.FullWeights.Euler
end
end

-- PrimeError.FullWeightsEulerBounds
section
noncomputable section

open Finset

namespace StrictPCE.FullWeights.Euler

def tailTerm (q : ℕ) : ℝ := 1 / ((q:ℝ) * Real.sqrt q)

lemma tailTerm_nonneg (q : ℕ) : 0 ≤ tailTerm q := by
  unfold tailTerm
  positivity

lemma tailTerm_le {q : ℕ} (hq : 1 < q) :
    tailTerm q ≤ 2 * ((Real.sqrt ↑(q-1))⁻¹ - (Real.sqrt q)⁻¹) := by
  have h₁ : (1:ℝ) < q := by exact_mod_cast hq
  have hq' : 0 < (q:ℝ) := by linarith
  have ht : 0 < (q:ℝ)-1 := by linarith
  have ha := Real.sqrt_pos_of_pos ht
  have hb := Real.sqrt_pos_of_pos hq'
  have hc := Real.sqrt_le_sqrt (sub_le_self (q:ℝ) zero_le_one)
  have hd := Real.sq_sqrt ht.le
  have he := Real.sq_sqrt hq'.le
  unfold tailTerm
  rw [Nat.cast_sub hq.le,Nat.cast_one]
  field_simp
  apply (mul_le_mul_iff_left₀ (add_pos hb ha)).mp
  nlinarith only [hd,he,mul_le_mul_of_nonneg_right hc hb.le,
    mul_nonneg hq'.le (sub_nonneg.mpr hc),
    congrArg (fun t : ℝ => (q:ℝ)*t) hd, congrArg (fun t : ℝ => (q:ℝ)*t) he]

lemma tailTerm_sum (m : ℕ) : ∑ q ∈ Ioc 1 m, tailTerm q ≤ 2 := by
  have h : ∀ n : ℕ, 1 ≤ n →
      ∑ q ∈ Ioc 1 n, tailTerm q ≤ 2 * (1 - (Real.sqrt n)⁻¹) := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ioc_succ_top hn]
      have ht := tailTerm_le (by omega : 1 < n+1)
      rw [Nat.add_sub_cancel] at ht
      linarith
  by_cases hm : 1 ≤ m
  · linarith [h m hm, show 0 ≤ (Real.sqrt m)⁻¹ by positivity]
  · have : m = 0 := by omega
    simp [this]

lemma tailTerm_primes {S : Finset ℕ} (hS : primes S) : ∑ q ∈ S, tailTerm q ≤ 2 := by
  refine le_trans ?_ (tailTerm_sum (S.sup id))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => tailTerm_nonneg q)
  exact fun q hq => mem_Ioc.mpr ⟨(hS q hq).one_lt, le_sup (f := id) hq⟩

lemma tailTerm_log {q : ℕ} (hq : 1 < q) :
    (1 + 2 * Real.log q) / (q:ℝ)^2 ≤ 4 * tailTerm q := by
  have hq0 : 0 < (q:ℝ) := by positivity
  have hs := Real.sqrt_pos_of_pos hq0
  have hl := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hq0.le] at hl
  have h₁ : 1 + 2 * Real.log q ≤ 4 * Real.sqrt q := by linarith
  apply (div_le_div_of_nonneg_right h₁ (sq_nonneg (q:ℝ))).trans_eq
  unfold tailTerm
  field_simp
  nlinarith [Real.sq_sqrt hq0.le]

end StrictPCE.FullWeights.Euler
end
end

-- PrimeError.FullWeightsPrimeSums
section
noncomputable section

open Finset ArithmeticFunction

namespace StrictPCE.FullWeights

private lemma geometric_sum {q : ℕ} (hq : q.Prime) (n : ℕ) :
    (∑ s ∈ Ioc 0 n, 1 / (q:ℝ)^s) = (1 - 1/(q:ℝ)^n) / ((q:ℝ)-1) := by
  have h1 : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have hp : 0 < (q:ℝ)-1 := by linarith
  have hn : 0 < (q:ℝ) := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n),ih,pow_succ]
    field_simp
    ring

lemma L_nonneg (q U : ℕ) : 0 ≤ L q U := by
  refine sum_nonneg fun b _ => ?_
  unfold powerAt
  split <;> positivity

lemma L_le {q : ℕ} (hq : q.Prime) (U : ℕ) :
    L q U ≤ 1 / ((q:ℝ)-1) := by
  have h1 : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have hp : 0 < (q:ℝ)-1 := by linarith
  let S := (Ioc 1 U).filter (fun b => b.minFac = q ∧ IsPrimePow b)
  have hs : S ⊆ (Ioc 0 U).image (fun s => q^s) := by
    intro b hb
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    obtain ⟨t,ht,rfl⟩ := (powerAt_criterion hq).mp hb'
    exact mem_image.mpr ⟨t,mem_Ioc.mpr ⟨ht,(Nat.lt_pow_self hq.one_lt).le.trans
      (mem_Ioc.mp hb).2⟩,rfl⟩
  have hinj : Set.InjOn (fun s : ℕ => q^s) (↑(Ioc 0 U) : Set ℕ) :=
    (pow_right_strictMono₀ hq.one_lt).injective.injOn
  unfold L powerAt
  rw [← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity).trans ?_
  rw [sum_image hinj]
  simp only [Nat.cast_pow]
  rw [geometric_sum hq]
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hp.le

lemma L_ge {q U : ℕ} (hq : q.Prime) (hu : q ≤ U) : 1 / (q:ℝ) ≤ L q U := by
  have he : powerAt q q = 1 / (q:ℝ) := by
    rw [powerAt,ite_eq_left ((powerAt_criterion hq).mpr ⟨1,one_pos,pow_one _ |>.symm⟩)]
  rw [← he]
  exact single_le_sum (f := powerAt q) (fun b _ => by unfold powerAt; split <;> positivity)
    (mem_Ioc.mpr ⟨hq.one_lt,hu⟩)

lemma B_range {q : ℕ} (hq : q.Prime) (U : ℕ) :
    0 ≤ B q U ∧ B q U ≤ 1 / ((q:ℝ)-1) :=
  ⟨sub_nonneg.mpr (L_le hq U),sub_le_self _ (L_nonneg q U)⟩

lemma M_reindex (U : ℕ) :
    M U = ∑ q ∈ Ioc 1 U with q.Prime, Real.log q * L q U := by
  unfold L
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  by_cases hp : IsPrimePow b
  · have hq := Nat.minFac_prime (mem_Ioc.mp hb).1.ne'
    have hl := (Nat.minFac_le (lt_trans Nat.zero_lt_one (mem_Ioc.mp hb).1)).trans (mem_Ioc.mp hb).2
    have hm : b.minFac ∈ (Ioc 1 U).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.one_lt,hl⟩,hq⟩
    simp only [powerAt,hp,and_true,mul_ite,mul_zero]
    rw [sum_ite_eq,ite_eq_left hm,vonMangoldt_apply,ite_eq_left hp]
    ring
  · simp [powerAt,hp,vonMangoldt_eq_zero_iff.mpr hp]

lemma log_sq_sum {S : Finset ℕ} (hS : Euler.primes S) :
    (∑ q ∈ S, Real.log q / ((q:ℝ)-1)^2) ≤ 16 := by
  have ht : (∑ q ∈ S, 8 * Euler.tailTerm q) ≤ 16 := by
    rw [← mul_sum]
    linarith only [Euler.tailTerm_primes hS]
  refine (sum_le_sum fun q hq => ?_).trans ht
  have hp : (2:ℝ) ≤ q := by exact_mod_cast (hS q hq).two_le
  have hq0 : 0 < (q:ℝ) := by linarith
  have h₁ : 0 < (q:ℝ)-1 := by linarith
  have hl := Real.log_nonneg (by linarith : 1 ≤ (q:ℝ))
  have h₂ : Real.log q / ((q:ℝ)-1)^2 ≤ 4*Real.log q/(q:ℝ)^2 := by
    rw [div_le_div_iff₀ (pow_pos h₁ 2) (pow_pos hq0 2)]
    have hs : (q:ℝ)^2 ≤ 4*((q:ℝ)-1)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hs hl]
  refine h₂.trans ?_
  have hh : 4 * Real.log q / (q:ℝ)^2 ≤ 2 * ((1 + 2*Real.log q)/(q:ℝ)^2) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith only [hh,Euler.tailTerm_log (hS q hq).one_lt]

theorem P_M_gap (U : ℕ) : 0 ≤ P U - M U ∧ P U - M U ≤ 16 := by
  have he : P U - M U = ∑ q ∈ Ioc 1 U with q.Prime, Real.log q * B q U := by
    rw [P,M_reindex,← sum_sub_distrib]
    exact sum_congr rfl fun q _ => by unfold B; ring
  rw [he]
  constructor
  · refine sum_nonneg fun q hq => ?_
    have hp := (mem_filter.mp hq).2
    exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) (B_range hp U).1
  have hs : Euler.primes ((Ioc 1 U).filter Nat.Prime) := fun _ h => (mem_filter.mp h).2
  refine (sum_le_sum fun q hq => ?_).trans (log_sq_sum hs)
  have hp := hs q hq
  have hq0 : (1:ℝ) < q := by exact_mod_cast hp.one_lt
  have hq1 : 0 < (q:ℝ)-1 := by linarith
  have hq2 : 0 < (q:ℝ) := by linarith
  have hu := L_ge hp (mem_Ioc.mp (mem_filter.mp hq).1).2
  have hb : B q U ≤ 1 / ((q:ℝ)-1)^2 := by
    apply (sub_le_sub_left hu _).trans
    field_simp
    linarith
  simpa only [← mul_div_assoc,mul_one] using
    mul_le_mul_of_nonneg_left hb (Real.log_nonneg hq0.le)

theorem M_P_uniform {U : ℕ} (hu : 0 < U) :
    |M U - Real.log U| ≤ 8 ∧ |P U - Real.log U| ≤ 24 := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have ht := M_upper hu
  unfold rowConstant at ht
  obtain ⟨h₁,h₂⟩ := P_M_gap U
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith only [M_lower hu,hh,ht,h₁,h₂]

lemma sum_log_prime_divisors (d : ℕ) :
    ∑ q ∈ d.primeFactors, Real.log q ≤ Real.log d := by
  have he : ∑ q ∈ d.primeFactors, Real.log q =
      ∑ q ∈ d.primeFactors, vonMangoldt q :=
    sum_congr rfl fun q hq => (vonMangoldt_apply_prime (Nat.mem_primeFactors.mp hq).1).symm
  rw [he,← vonMangoldt_sum]
  exact sum_le_sum_of_subset_of_nonneg
    (fun q h => Nat.mem_divisors.mpr (Nat.mem_primeFactors.mp h).2)
    (fun q _ _ => vonMangoldt_nonneg)

lemma prime_divisor_sum {a v : ℝ} (hv : 0 < v) {d : ℕ} (hd : Real.log d ≤ a*v) :
    ∑ q ∈ d.primeFactors, Real.log q / ((q:ℝ)-1) ≤ (a + 16)*Real.sqrt v / 2 := by
  have hp := Real.sqrt_pos_of_pos hv
  apply (mul_le_mul_iff_right₀ (show 0 < 2*Real.sqrt v by positivity)).mp
  rw [mul_sum]
  have hS : Euler.primes d.primeFactors := fun _ h => (Nat.mem_primeFactors.mp h).1
  have hb (q : ℕ) (hq : q ∈ d.primeFactors) :
      2*Real.sqrt v * (Real.log q / ((q:ℝ)-1)) ≤
        Real.log q + v * (Real.log q / ((q:ℝ)-1)^2) := by
    have h1 : (1:ℝ) < q := by exact_mod_cast (hS q hq).one_lt
    have h2 : 0 < (q:ℝ)-1 := by linarith
    have hh := mul_nonneg (Real.log_nonneg h1.le)
      (sq_nonneg ((q:ℝ) - 1 - Real.sqrt v))
    field_simp
    linarith only [hh, congrArg (fun z : ℝ => Real.log q*z) (Real.sq_sqrt hv.le)]
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib,← mul_sum]
  have hh := mul_le_mul_of_nonneg_left (log_sq_sum hS) hv.le
  have ht := (sum_log_prime_divisors d).trans hd
  linarith only [hh,ht,congrArg (fun t : ℝ => (a+16)*t) (Real.sq_sqrt hv.le)]

end StrictPCE.FullWeights
end
end

-- PrimeError.RectangleSigned
section
noncomputable section

open Filter Finset ArithmeticFunction StrictPCE.FullWeights

open StrictPCE.SmoothLift (Pair arithWeight)

open scoped Topology

namespace StrictPCE.Coefficient.Rectangle

def topD (T : ℝ) := ⌈Real.exp (29/60*Real.log T)⌉₊ - 1

def topK (T : ℝ) := ⌈Real.exp (1/10*Real.log T)⌉₊ - 1

lemma le_top_iff {m : ℕ} (hm : 0 < m) (b : ℝ) :
    m ≤ ⌈Real.exp b⌉₊ - 1 ↔ Real.log m < b := by
  have hq : 0 < ⌈Real.exp b⌉₊ := Nat.ceil_pos.mpr (Real.exp_pos b)
  rw [Nat.le_sub_one_iff_lt hq,Nat.lt_ceil,Real.log_lt_iff_lt_exp (by positivity)]

lemma support_box_upper {T : ℝ} (hT : 1 < T) :
    support T ⊆ box (topD T) (topK T) := by
  intro i hi
  obtain ⟨hm,_,hc,_,hd,_,hk⟩ := Finset.mem_filter.mp hi
  have hd' : 0 < i.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hm).1).1
  have hk' : 0 < i.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hm).2).1
  exact mem_box.mpr ⟨⟨hd',hk',hc⟩,(le_top_iff hd' _).mpr ((div_lt_iff₀ (Real.log_pos hT)).mp hd),
    (le_top_iff hk' _).mpr ((div_lt_iff₀ (Real.log_pos hT)).mp hk)⟩

lemma support_grow {T : ℝ} (hT : 1 < T) {d k b : ℕ} (hi : (d,k) ∈ support T)
    (hb : b ∈ Ioc 1 (topK T/k)) (hc : d.Coprime b) : (d,k*b) ∈ support T := by
  have ht := Real.log_pos hT
  obtain ⟨hm,hs,hdk,ha,hd,he,_⟩ := Finset.mem_filter.mp hi
  have hk : 0 < k := (Finset.mem_Icc.mp (Finset.mem_product.mp hm).2).1
  have hb' := (mem_Ioc.mp hb).1
  have hk' : 0 < k*b := by positivity
  have hm' : k*b ≤ topK T := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hk).mp (mem_Ioc.mp hb).2
  have hl : Real.log k ≤ Real.log ((k*b:ℕ):ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (lt_mul_of_one_lt_right hk hb').le)
  exact support_of_inside hT ⟨⟨hs,hdk.mul_right hc,hk'⟩,(lt_div_iff₀ ht).mp ha,
    (div_lt_iff₀ ht).mp hd,((lt_div_iff₀ ht).mp he).trans_le hl,(le_top_iff hk' _).mp hm'⟩

def maskNum (T : ℝ) (k : ℕ) (j : Pair) : ℝ :=
  if j ∈ support T ∧ j.2 ≠ k then h j.1 else 0

def maskDen (T : ℝ) (k : ℕ) (j : Pair) : ℝ :=
  if j.swap ∈ support T ∧ j.1 = k then h j.2 else 0

private theorem num_step {T : ℝ} (hT : 1 < T) {d k b : ℕ} (hi : (d,k) ∈ support T)
    (hb : b ∈ Ioc 1 (topK T/k)) :
    h d * (Λ b / (b:ℝ) * h (strip d b.minFac)) ≤
      h d * (Λ b / (b:ℝ) * maskNum T k (strip d b.minFac,k*b)) := by
  by_cases hp : IsPrimePow b
  · obtain ⟨p,a,hp',ha,rfl⟩ := (isPrimePow_nat_iff b).mp hp
    rw [Nat.pow_minFac ha.ne',hp'.minFac_eq]
    have hk : 0 < k := (mem_box.mp (support_box_upper hT hi)).1.2.1
    by_cases hd : p ∣ d
    · unfold maskNum
      split
      · exact le_rfl
      · rw [h_strip_of_squarefree (Finset.mem_filter.mp hi).2.1 hp' hd,mul_zero,mul_zero]
        have hq : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from hp'.pos)
        have h₁ : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr (div_le_self zero_le_one hq)
        have h₂ := mul_nonneg (mul_nonneg (sq_nonneg (h d))
          (div_nonneg (vonMangoldt_nonneg (n := p^a)) (Nat.cast_nonneg (p^a)))) h₁
        linarith only [h₂]
    · have hs : strip d p = d :=
        (Nat.ordCompl_eq_self_iff_zero_or_not_dvd d hp').mpr (Or.inr hd)
      have hc := (hp'.coprime_iff_not_dvd.mpr hd).symm.pow_right a
      have hk' := (lt_mul_of_one_lt_right hk (mem_Ioc.mp hb).1).ne'
      rw [hs,maskNum,ite_eq_left (And.intro (support_grow hT hi hb hc) hk')]
  · rw [vonMangoldt_eq_zero_iff.mpr hp]
    simp

private theorem den_step (T : ℝ) {d k b : ℕ} :
    h d * (Λ b / (b:ℝ) * h (d*b)) ≤
      h d * (Λ b / (b:ℝ) * maskDen T k (strip k b.minFac,d*b)) := by
  unfold maskDen
  split
  · exact le_rfl
  · rw [mul_zero,mul_zero]
    by_cases hp : IsPrimePow b
    · by_cases hs : Squarefree (d*b)
      · have hb := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs.of_mul_right,hp⟩
        rw [h_coprime (Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul hs)),
          h_prime hb]
        have h₀ : (1:ℝ) < b := by exact_mod_cast hb.one_lt
        have h₁ := div_nonneg (Nat.cast_nonneg b) (sub_nonneg.mpr h₀.le)
        have h₂ := mul_nonneg (mul_nonneg (sq_nonneg (h d))
          (div_nonneg (vonMangoldt_nonneg (n := b)) (Nat.cast_nonneg b))) h₁
        rw [neg_div]
        linarith only [h₂]
      · simp [h_zero hs]
    · simp [vonMangoldt_eq_zero_iff.mpr hp]

private theorem num_row {T : ℝ} (hT : 1 < T) {d k : ℕ} (hi : (d,k) ∈ support T) :
    h d * growth d (topK T/k) ≤ h d * ∑ j ∈ box (topD T) (topK T),
      up (d,k) j * maskNum T k j := by
  rw [up_action (support_box_upper hT hi)]
  have h₀ : (∑ a ∈ d.divisors, Λ a * maskNum T k (d/a,k)) = 0 := by simp [maskNum]
  rw [h₀,zero_add,growth,mul_sum,mul_sum]
  exact sum_le_sum fun _ hb => num_step hT hi hb

private theorem den_row {T : ℝ} (hT : 1 < T) {d k : ℕ} (hi : (d,k) ∈ support T) :
    h d * denomGrowth d (topD T/d) ≤ h d * ∑ j ∈ box (topK T) (topD T),
      up (k,d) j * maskDen T k j := by
  have hs : (k,d) ∈ box (topK T) (topD T) := mem_swap (support_box_upper hT hi)
  have hk : 0 < k := (mem_box.mp hs).1.1
  rw [up_action hs]
  have h₀ : (∑ a ∈ k.divisors, Λ a * maskDen T k (k/a,d)) = 0 := by
    refine sum_eq_zero fun a ha => ?_
    have hpos := Nat.pos_of_mem_divisors ha
    rcases eq_or_ne a 1 with h|h
    · simp [h]
    · have ha' : 1 < a := lt_of_le_of_ne hpos (Ne.symm h)
      simp [maskDen,(Nat.div_lt_self hk ha').ne]
  rw [h₀,zero_add,denomGrowth,mul_sum,mul_sum]
  exact sum_le_sum fun _ _ => den_step T

def toward (i j : Pair) : ℝ := if j.2 = i.2 then up i.swap j.swap else up i j

theorem directed_row {T : ℝ} (hT : 1 < T) {i : Pair} (hi : i ∈ support T) :
    h i.1 * (growth i.1 (topK T/i.2) + denomGrowth i.1 (topD T/i.1)) ≤
      h i.1 * ∑ j ∈ support T, toward i j * h j.1 := by
  obtain ⟨d,k⟩ := i
  have hh := add_le_add (num_row hT hi) (den_row hT hi)
  rw [← mul_add, ← mul_add,
    ← swap_sum (D := topD T) (K := topK T) (fun j => up (k,d) j * maskDen T k j),
    ← sum_add_distrib] at hh
  refine hh.trans_eq (congrArg (h d * ·) ?_)
  rw [← sum_subset (support_box_upper hT) (f := fun j =>
    up (d,k) j * maskNum T k j + up (k,d) j.swap * maskDen T k j.swap)
    (fun j _ hj => by simp [maskNum,maskDen,hj])]
  refine sum_congr rfl fun j hj => ?_
  by_cases hk : j.2 = k <;> simp [maskNum,maskDen,toward,hj,hk]

lemma directed_scale_eq {T : ℝ} (hT : 1 < T) {i j : Pair} (hi : i ∈ support T)
    (hj : j ∈ support T) :
    directedPower T j i * Real.sqrt (mass i) = up i j * Real.sqrt (mass j) := by
  have hi' := (mem_box.mp (support_box_upper hT hi)).1
  have hj' := (mem_box.mp (support_box_upper hT hj)).1
  by_cases hv : j.1 ∣ i.1 ∧ i.2 ∣ j.2
  · let n := (i.1 / j.1) * (j.2 / i.2)
    have hc : Climbs i j n := climbs_of_dvd hv.1 hv.2
    have he : j.2 * i.1 = n * (i.2 * j.1) := hc
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
      rw [h,zero_mul] at he
      exact (Nat.mul_pos hj'.2.1 hi'.1).ne' he
    have hn' : n ∈ Icc 1 ⌊T⌋₊ := by
      have hl : n ≤ j.2*i.1 := Nat.le_of_dvd (Nat.mul_pos hj'.2.1 hi'.1)
        ⟨i.2*j.1,he⟩
      refine mem_Icc.mpr ⟨hn,Nat.le_floor ?_⟩
      apply le_trans (by exact_mod_cast hl : (n:ℝ) ≤ ((j.2*i.1:ℕ):ℝ))
      exact (cross_product_le hT hj hi).trans (by
        simpa using Real.rpow_le_rpow_of_exponent_le hT.le (by norm_num : (7/12:ℝ) ≤ 1))
    have hp : directedPower T j i = Λ n / Real.sqrt n := by
      rw [directedPower,sum_eq_single_of_mem n hn']
      · exact ite_eq_left he
      intro m _ hmn
      exact ite_eq_right fun hm => hmn
        (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hi'.2.1 hj'.1) (hm.symm.trans he))

    have he' : edge i j = up i j := by
      suffices up i.swap j.swap = 0 by rw [edge,this,add_zero]
      by_cases h : j.2 ∣ i.2 ∧ i.1 ∣ j.1
      · have hij : i = j := Prod.ext (Nat.dvd_antisymm h.2 hv.1) (Nat.dvd_antisymm hv.2 h.1)
        exact hij ▸ up_self hi'.swap
      · simp only [up,Prod.fst_swap,Prod.snd_swap,ite_eq_right h]
    have hm := hi'.mass_pos
    have hm' := hj'.mass_pos
    have hn₀ : 0 < (n:ℝ) := by positivity
    rw [hp,← he',edge_of_climbs hi' hj' hc,Real.sqrt_div hm.le,Real.sqrt_mul hn₀.le]
    field_simp
  · have hz : directedPower T j i = 0 := by
      refine sum_eq_zero fun n _ => ite_eq_right fun hn => ?_
      have h := Climbs.parts (show Climbs i j n from hn) hi' hj'
      exact hv ⟨h.1,h.2.1⟩
    rw [hz,up,ite_eq_right hv,zero_mul,zero_mul]

theorem signed_power_identity {T : ℝ} (hT : 1 < T) {i j : Pair}
    (hi : i ∈ support T) (hj : j ∈ support T) :
    coeff i * coeff j * directedPower T j i = h i.1 * (up i j * h j.1) / mass i := by
  have h₁ := (mem_box.mp (support_box_upper hT hi)).1.mass_pos
  have h₂ := (mem_box.mp (support_box_upper hT hj)).1.mass_pos
  have he := directed_scale_eq hT hi hj
  rw [← eq_div_iff (Real.sqrt_pos_of_pos h₁).ne'] at he
  change h i.1 / Real.sqrt (mass i) * (h j.1 / Real.sqrt (mass j)) *
    directedPower T j i = _
  rw [he]
  field_simp
  rw [Real.sq_sqrt h₁.le]
  ring

theorem oriented_identity {T : ℝ} (hT : 1 < T) {i j : Pair}
    (hi : i ∈ support T) (hj : j ∈ support T) :
    (if j.2 = i.2 then coeff j * coeff i * directedPower T i j
    else coeff i * coeff j * directedPower T j i) =
      h i.1 * (toward i j * h j.1) / mass i := by
  rw [signed_power_identity hT hi hj,signed_power_identity hT hj hi,toward]
  split
  · have he := up_weighted_symmetry j i
    calc
      _ = h i.1 * h j.1 * (up j i / mass j) := by ring
      _ = _ := by rw [he]; ring
  · exact rfl

def primeRows (T : ℝ) (i : Pair) : ℝ :=
  h i.1 * (growth i.1 (topK T/i.2) + denomGrowth i.1 (topD T/i.1)) / mass i

private theorem orient_sum (s : Finset Pair) (F : Pair → Pair → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, if j.2 = i.2 then F j i else F i j) =
      ∑ i ∈ s, ∑ j ∈ s, F i j := by
  let G := fun i j : Pair => if j.2 = i.2 then F i j else 0
  have he (i j : Pair) : (if j.2 = i.2 then F j i else F i j) =
      F i j + G j i - G i j := by
    by_cases h : j.2 = i.2
    · simp [G,h]
    · simp [G,h,Ne.symm h]
  simp only [he,sum_sub_distrib,sum_add_distrib]
  rw [sum_comm (f := fun i j => G j i)]
  ring

theorem signed_rows_le {T : ℝ} (hT : 1 < T) :
    (∑ i ∈ support T, primeRows T i) ≤
      ∑ i ∈ support T, ∑ j ∈ support T, coeff i * coeff j * directedPower T j i := by
  rw [← orient_sum (support T) (fun i j => coeff i * coeff j * directedPower T j i)]
  refine sum_le_sum fun i hi => ?_
  have hm := (mem_box.mp (support_box_upper hT hi)).1.mass_pos
  refine (div_le_div_of_nonneg_right (directed_row hT hi) hm.le).trans_eq ?_
  rw [mul_sum,sum_div]
  exact sum_congr rfl fun j hj => (oriented_identity hT hi hj).symm

theorem signed_power_le {T : ℝ} (hT : 1 < T) :
    (∑ i ∈ support T, ∑ j ∈ support T,
      -(coeff i * coeff j) * (directedPower T i j + directedPower T j i)) ≤
      2 * ∑ i ∈ support T, -primeRows T i := by
  have hsym : (∑ i ∈ support T, ∑ j ∈ support T, coeff i * coeff j * directedPower T i j) =
      ∑ i ∈ support T, ∑ j ∈ support T, coeff i * coeff j * directedPower T j i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (coeff j)]
  simp only [neg_mul,mul_add,sum_neg_distrib,sum_add_distrib]
  rw [hsym]
  linarith only [signed_rows_le hT]

private theorem den_upper {T : ℝ} (hT : 1 < T) {i : Pair} (hi : i ∈ support T) :
    P (topD T/i.1) ≤ (29/60)*Real.log T - Real.log i.1 + 24 := by
  obtain ⟨⟨hd,_,_⟩,hD,_⟩ := mem_box.mp (support_box_upper hT hi)
  have hq := Nat.div_pos hD hd
  have hd' : 0 < (i.1:ℝ) := by exact_mod_cast hd
  have he := (le_top_iff (Nat.mul_pos hq hd) (29/60*Real.log T)).mp
    (Nat.div_mul_le_self (topD T) i.1)
  rw [Nat.cast_mul,Real.log_mul (by positivity) hd'.ne'] at he
  exact (sub_le_iff_le_add.mp (abs_le.mp (M_P_uniform hq).2).2).trans (by linarith)

private theorem num_lower {T : ℝ} (hT : 1 < T) {i : Pair} (hi : i ∈ support T) :
    (1/10)*Real.log T - Real.log i.2 - 2 ≤ M (topK T/i.2) := by
  obtain ⟨⟨_,hk,_⟩,_,hK⟩ := mem_box.mp (support_box_upper hT hi)
  have hq := Nat.div_pos hK hk
  have hk' : 0 < (i.2:ℝ) := by exact_mod_cast hk
  have hg : topK T < ((topK T/i.2) + 1)*i.2 := by
    apply lt_of_not_ge
    intro he
    exact (Nat.not_succ_le_self _) ((Nat.le_div_iff_mul_le hk).mpr he)
  have hg' : 2 * (topK T/i.2) * i.2 > topK T := by
    exact hg.trans_le (Nat.mul_le_mul_right i.2 (by omega))
  have he := mt (le_top_iff (Nat.mul_pos (Nat.mul_pos (by norm_num : 0 < 2) hq) hk)
    (1/10 * Real.log T)).mpr hg'.not_ge
  have ht := le_of_not_gt he
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) hk'.ne',
    Real.log_mul (by positivity) (by positivity)] at ht
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith only [ht,hlog,M_lower hq]

private theorem correction_upper {T : ℝ} (hT : 1 < T) {i : Pair} (hi : i ∈ support T) :
    (∑ p ∈ i.1.primeFactors, Real.log p * (2 - 1/(p:ℝ)) * L p (topK T/i.2)) ≤
      17 * Real.sqrt (Real.log T) := by
  have ht := Real.log_pos hT
  have hlog := (support_box ht hi).2.1.2.2
  have hc := prime_divisor_sum (a := 1) ht (d := i.1) (by linarith)
  apply le_trans (b := 2 * ∑ p ∈ i.1.primeFactors, Real.log p / ((p:ℝ)-1))
  · rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hn := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p from hp'.pos) : (1:ℝ) ≤ p)
    calc
      _ ≤ Real.log p * 2 * L p (topK T/i.2) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sub_le_self _ (by positivity)) hn) (L_nonneg _ _)
      _ ≤ Real.log p * 2 * (1/((p:ℝ)-1)) :=
        mul_le_mul_of_nonneg_left (L_le hp' _) (by positivity)
      _ = _ := by ring
  · linarith only [hc]

theorem weight_eq {i : Pair} (hs : Squarefree i.1) :
    arithWeight i = h i.1 ^ 2 / mass i := by
  rw [← coeff_sq hs,coeff,div_pow,Real.sq_sqrt (by positivity)]
  rfl

def nominal (T : ℝ) (i : Pair) : ℝ :=
  29/60 - Real.log i.1 / Real.log T - (1/10 - Real.log i.2 / Real.log T)

theorem primeRows_upper {T : ℝ} (hT : 1 < T) {i : Pair} (hi : i ∈ support T) :
    -primeRows T i ≤ arithWeight i *
      (nominal T i * Real.log T + 26 + 17 * Real.sqrt (Real.log T)) := by
  have hs : Squarefree i.1 := (mem_filter.mp hi).2.1
  have hm := (mem_box.mp (support_box_upper hT hi)).1.mass_pos
  have hpos := Real.log_pos hT
  have hc : 0 ≤ ∑ p ∈ i.1.primeFactors,
      if p ≤ topD T/i.1 then Real.log p / ((p:ℝ)-1) else 0 := by
    refine sum_nonneg fun p hp => ?_
    have hp' : (1:ℝ) ≤ p := by
      exact_mod_cast (show 1 ≤ p from Nat.pos_of_mem_primeFactors hp)
    split
    · exact div_nonneg (Real.log_nonneg hp') (sub_nonneg.mpr hp')
    · exact le_rfl
  rw [primeRows,weight_eq hs,growth_squarefree hs,denomGrowth_formula,← mul_add,
    ← mul_assoc,← sq,← neg_div,← mul_neg,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hm.le
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold nominal
  rw [sub_mul,sub_mul,sub_mul,div_mul_cancel₀ _ hpos.ne',div_mul_cancel₀ _ hpos.ne']
  linarith only [den_upper hT hi,num_lower hT hi,correction_upper hT hi,hc]

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.RectangleAverage
section
noncomputable section

open Filter MeasureTheory Set StrictPCE.SmoothLift

open scoped Topology Interval

namespace StrictPCE.Coefficient.Rectangle

def tailMass (v : ℝ → Pair → ℝ) (T s : ℝ) : ℝ :=
  (∑ i ∈ support T with s ≤ v T i, arithWeight i) / (Real.log T)^2

def linearMoment (v : ℝ → Pair → ℝ) (a T : ℝ) : ℝ :=
  (∑ i ∈ support T, arithWeight i * (v T i - a)) / (Real.log T)^2

variable (v : ℝ → Pair → ℝ)

private theorem tail_eq (T : ℝ) : tailMass v T = fun s =>
    ∑ i ∈ support T, {x | x ≤ v T i}.indicator
      (fun _ => arithWeight i / (Real.log T)^2) s := by
  funext s
  rw [tailMass,Finset.sum_filter,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Set.indicator,ite_div]

private theorem layer_integrable (a b T : ℝ) (i : Pair) :
    IntervalIntegrable ({x | x ≤ v T i}.indicator
      (fun _ => arithWeight i / (Real.log T)^2)) volume a b := by
  rw [intervalIntegrable_iff]
  exact Integrable.indicator (intervalIntegrable_iff.mp intervalIntegrable_const)
    measurableSet_Iic

theorem tail_integral {a b T : ℝ} (h : ∀ i ∈ support T, v T i ∈ Icc a b) :
    (∫ s in a..b, tailMass v T s) = linearMoment v a T := by
  rw [tail_eq,intervalIntegral.integral_finsetSum (fun i _ => layer_integrable v a b T i),
    linearMoment,Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_indicator (h i hi),
    intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem tail_bound (T s : ℝ) : ‖tailMass v T s‖ ≤ diagonal T := by
  have hn (i : Pair) : 0 ≤ arithWeight i := by unfold arithWeight pairWeight; positivity
  have hm : 0 ≤ tailMass v T s := div_nonneg (Finset.sum_nonneg fun i _ => hn i)
    (sq_nonneg _)
  rw [Real.norm_eq_abs,abs_of_nonneg hm]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun i _ _ => hn i)) (sq_nonneg _)

theorem linearMoment_tendsto {a b k : ℝ} (hab : a ≤ b)
    (hv : ∀ᶠ T : ℝ in atTop, ∀ i ∈ support T, v T i ∈ Icc a b)
    (ht : ∀ s ∈ Ioc a b, Tendsto (fun T => tailMass v T s) atTop (𝓝 ((b-s)*k))) :
    Tendsto (linearMoment v a) atTop (𝓝 ((b-a)^2*k/2)) := by
  have hi : (∫ s in a..b, (b-s)*k) = (b-a)^2*k/2 := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (f := fun _ : ℝ => b) (g := fun x : ℝ => x)
        intervalIntegrable_const
        (continuous_id.intervalIntegrable a b),
      intervalIntegral.integral_const,smul_eq_mul,integral_id]
    ring
  rw [← hi]
  have he : (fun T => ∫ s in a..b, tailMass v T s) =ᶠ[atTop] linearMoment v a :=
    hv.mono fun _ hT => tail_integral v hT
  apply (tendsto_congr' he).mp
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := tailMass v) (fun _ => A + 1) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun T => ?_
    rw [tail_eq]
    apply Measurable.aestronglyMeasurable
    exact Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_Iic
  · filter_upwards [diagonal_eventual zero_lt_one] with T hT
    exact Eventually.of_forall fun s _ => (tail_bound v T s).trans hT
  · rw [uIoc_of_le hab]
    exact Eventually.of_forall ht

def dLog (T : ℝ) (i : Pair) : ℝ := Real.log i.1 / Real.log T

def kLog (T : ℝ) (i : Pair) : ℝ := Real.log i.2 / Real.log T

theorem dLog_tendsto :
    Tendsto (linearMoment dLog (3/10)) atTop
      (𝓝 (((29/60-3/10:ℝ)^2)*(1/10-1/60)/2)) := by
  refine linearMoment_tendsto dLog (by norm_num) ?_ ?_
  · refine Eventually.of_forall fun T i hi => ?_
    obtain ⟨_,_,_,h,h',_⟩ := Finset.mem_filter.mp hi
    exact ⟨h.le,h'.le⟩
  intro s hs
  refine tendsto_box (by linarith [hs.1]) hs.2 (by norm_num)
    (by norm_num) (by norm_num)
    (fun T => (support T).filter (fun i => s ≤ dLog T i)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with T hT
    intro i hi
    have ht := Real.log_pos hT
    obtain ⟨hr,h₁,h₂,h₃,h₄⟩ := hi
    exact Finset.mem_filter.mpr ⟨support_of_inside hT ⟨hr,
      (mul_lt_mul_of_pos_right hs.1 ht).trans h₁,h₂,h₃,h₄⟩, le_div_iff₀ ht |>.mpr h₁.le⟩
  · filter_upwards [eventually_gt_atTop 1] with T hT
    intro i hi
    have ht := Real.log_pos hT
    obtain ⟨hi,hl⟩ := Finset.mem_filter.mp hi
    obtain ⟨hr,⟨hd,_,h₁⟩,hk⟩ := support_box ht hi
    exact ⟨hr,⟨hd,(le_div_iff₀ ht).mp hl,h₁⟩,hk⟩

theorem kLog_tendsto :
    Tendsto (linearMoment kLog (1/60)) atTop
      (𝓝 (((1/10-1/60:ℝ)^2)*(29/60-3/10)/2)) := by
  refine linearMoment_tendsto kLog (by norm_num) ?_ ?_
  · refine Eventually.of_forall fun T i hi => ?_
    obtain ⟨_,_,_,_,_,h,h'⟩ := Finset.mem_filter.mp hi
    exact ⟨h.le,h'.le⟩
  intro s hs
  rw [mul_comm]
  refine tendsto_box (by norm_num) (by norm_num) (by norm_num)
    (by linarith [hs.1]) hs.2
    (fun T => (support T).filter (fun i => s ≤ kLog T i)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with T hT
    intro i hi
    have ht := Real.log_pos hT
    obtain ⟨hr,h₁,h₂,h₃,h₄⟩ := hi
    exact Finset.mem_filter.mpr ⟨support_of_inside hT ⟨hr,h₁,h₂,
      (mul_lt_mul_of_pos_right hs.1 ht).trans h₃,h₄⟩,(le_div_iff₀ ht).mpr h₃.le⟩
  · filter_upwards [eventually_gt_atTop 1] with T hT
    intro i hi
    have ht := Real.log_pos hT
    obtain ⟨hi,hl⟩ := Finset.mem_filter.mp hi
    obtain ⟨hr,hd,hk,_,h₁⟩ := support_box ht hi
    exact ⟨hr,hd,⟨hk,(le_div_iff₀ ht).mp hl,h₁⟩⟩

def nominalMean (T : ℝ) :=
  (∑ i ∈ support T, arithWeight i * nominal T i) / (Real.log T)^2

theorem nominalMean_tendsto : Tendsto nominalMean atTop (𝓝 (11/14400)) := by
  have ht := ((diagonal_tendsto.mul_const (1/10)).sub dLog_tendsto).add kLog_tendsto
  norm_num [A_eq] at ht
  apply ht.congr'
  refine Eventually.of_forall fun T => ?_
  dsimp only [diagonal,linearMoment,nominalMean]
  rw [div_mul_eq_mul_div,Finset.sum_mul,← sub_div,← add_div,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold nominal dLog kLog
  ring

def signedPrime (T : ℝ) : ℝ :=
  (∑ i ∈ support T, ∑ j ∈ support T,
    -(coeff i * coeff j) * (directedPower T i j + directedPower T j i)) / (Real.log T)^3

def rowRemainder (T : ℝ) : ℝ := 26 / Real.log T + 17 / Real.sqrt (Real.log T)

theorem signedPrime_bound {T : ℝ} (hT : 1 < T) :
    signedPrime T ≤ 2 * (nominalMean T + diagonal T * rowRemainder T) := by
  have ht := Real.log_pos hT
  have ht' := Real.sqrt_pos_of_pos ht
  have hr : rowRemainder T * Real.log T = 26 + 17 * Real.sqrt (Real.log T) := by
    rw [rowRemainder,add_mul,div_mul_cancel₀ _ ht.ne']
    congr 1
    field_simp
    rw [Real.sq_sqrt ht.le]
  rw [signedPrime]
  apply (div_le_div_of_nonneg_right (signed_power_le hT) (by positivity : 0 ≤ (Real.log T)^3)).trans
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [div_le_iff₀ (by positivity),nominalMean,diagonal,div_mul_eq_mul_div,← add_div,
    show (Real.log T)^3 = (Real.log T)^2 * Real.log T by ring,
    ← mul_assoc,div_mul_cancel₀ _ (by positivity),Finset.sum_mul,← Finset.sum_add_distrib,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  refine (primeRows_upper hT hi).trans_eq ?_
  rw [add_mul, mul_assoc (arithWeight i) (rowRemainder T),hr]
  ring

theorem rowRemainder_tendsto : Tendsto rowRemainder atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (26:ℝ))).div_atTop Real.tendsto_log_atTop
  have k := (tendsto_const_nhds (x := (17:ℝ))).div_atTop
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  unfold rowRemainder
  simpa [Function.comp_def] using h.add k

theorem signedPrime_eventual {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, signedPrime T ≤ 11/7200 + ε := by
  have h := (nominalMean_tendsto.add (diagonal_tendsto.mul rowRemainder_tendsto)).const_mul 2
  norm_num at h
  filter_upwards [eventually_gt_atTop 1,
    h.eventually (gt_mem_nhds (show (11/7200:ℝ) < 11/7200 + ε by linarith))] with T hT ht
  exact (signedPrime_bound hT).trans (le_of_lt ht)

end StrictPCE.Coefficient.Rectangle
end
end

-- PrimeError.RectangleKernel
section
noncomputable section

open Filter Finset ArithmeticFunction StrictPCE.SmoothLift

open scoped Topology

namespace StrictPCE.Coefficient.Rectangle

def primeKernel (T : ℝ) (i j : Pair) := directedPower T i j + directedPower T j i

def SignedKernel (T C : ℝ) (K : ℝ → ℝ) : Prop :=
  ∀ i ∈ support T, ∀ j ∈ support T, i ≠ j →
    |K (freq i - freq j) + primeKernel T i j| ≤
      C/T * (1 + Real.sqrt (T^(7/12:ℝ)) + 1/|freq i - freq j|)

def kernelEnergy (T : ℝ) (K : ℝ → ℝ) :=
  (∑ i ∈ support T, ∑ j ∈ support T, coeff i * coeff j * K (freq i - freq j)) /
    (Real.log T)^3

theorem primeKernel_self {T : ℝ} (hT : 1 < T) {i : Pair} (hi : i ∈ support T) :
    primeKernel T i i = 0 := by
  have hr := (FullWeights.mem_box.mp (support_box_upper hT hi)).1
  have hh := directed_scale_eq hT hi hi
  rw [FullWeights.up_self hr,zero_mul] at hh
  have h := (mul_eq_zero.mp hh).resolve_right (Real.sqrt_pos_of_pos hr.mass_pos).ne'
  rw [primeKernel,h,zero_add]

theorem signed_geometry {T C : ℝ} {K : ℝ → ℝ} (hT : 1 < T) (hC : 0 ≤ C)
    (heven : ∀ t : ℝ, K (-t) = K t)
    (hK : ∀ {u v : ℕ}, 1 ≤ v → v < u → (u : ℝ) ≤ T^(7/12 : ℝ) →
      |K (Real.log ((u : ℝ) / v)) +
        (∑ n ∈ Finset.Icc 1 ⌊T⌋₊, if u = n*v then Λ n / Real.sqrt (n : ℝ) else 0)| ≤
        C/T * (1 + Real.sqrt ((u : ℝ) / v) + 1 / Real.log ((u : ℝ) / v))) :
    SignedKernel T C K := by
  have hpos {i j : Pair} (hi : i ∈ support T) (hj : j ∈ support T) (hlt : freq j < freq i) :
      |K (freq i - freq j) + primeKernel T i j| ≤
        C/T * (1 + Real.sqrt (T^(7/12:ℝ)) + 1/|freq i - freq j|) := by
    let u := i.2 * j.1
    let v := j.2 * i.1
    obtain ⟨hi₁,hi₂,_⟩ := support_coordinates hT hi
    obtain ⟨hj₁,hj₂,_⟩ := support_coordinates hT hj
    have hu : 0 < (u:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hi₂ hj₁)
    have hv : 1 ≤ v := Nat.mul_pos hj₂ hi₁
    have hv' : 0 < (v:ℝ) := Nat.cast_pos.mpr hv
    have he : freq i - freq j = Real.log (u:ℝ) - Real.log (v:ℝ) := freq_sub_eq hT hi hj
    have hvu : v < u := by exact_mod_cast (Real.log_lt_log_iff hv' hu).mp (by linarith)
    have hf : freq i - freq j = Real.log ((u:ℝ) / v) := by
      rw [Real.log_div hu.ne' hv'.ne',he]
    have hut : (u:ℝ) ≤ T^(7/12:ℝ) := cross_product_le hT hi hj
    have hq := (div_le_self hu.le (show 1 ≤ (v:ℝ) by exact_mod_cast hv)).trans hut
    have hz : directedPower T j i = 0 := by
      refine sum_eq_zero fun n hn => ite_eq_right (show v ≠ n*u from ?_)
      exact (hvu.trans_le (Nat.le_mul_of_pos_left u (mem_Icc.mp hn).1)).ne
    have hk := hK hv hvu hut
    rw [← hf] at hk
    rw [primeKernel,hz,add_zero,abs_of_pos (sub_pos.mpr hlt)]
    exact hk.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (Real.sqrt_le_sqrt hq)) le_rfl)
      (div_nonneg hC (by linarith)))
  intro i hi j hj hne
  have hn : freq i ≠ freq j := fun h => hne (freq_injOn hi hj h)
  rcases hn.lt_or_gt with h|h
  · rw [← neg_sub,heven,abs_neg,show primeKernel T i j = primeKernel T j i by
      unfold primeKernel; rw [add_comm]]
    exact hpos hj hi h
  · exact hpos hi hj h

private def envelope (T : ℝ) (i j : Pair) : ℝ :=
  1 + Real.sqrt (T^(7/12:ℝ)) + 1/|freq i - freq j|

private theorem envelope_row {T : ℝ} (hT : 1 < T) {i : Pair} (hi : i ∈ support T) :
    (∑ j ∈ support T, envelope T i j) ≤ 14*T := by
  have ht : 0 < T := by linarith
  have h₁ : T^(7/12:ℝ) ≤ T := Real.rpow_le_self_of_one_le hT.le (by norm_num)
  have h₂ : Real.sqrt (T^(7/12:ℝ)) * T^(7/12:ℝ) ≤ T := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul ht.le,← Real.rpow_add ht]
    exact Real.rpow_le_self_of_one_le hT.le (by norm_num)
  have h₃ : Real.log T * T^(7/12:ℝ) ≤ T/(5/12) := by
    apply (mul_le_mul_of_nonneg_right
      (Real.log_le_rpow_div ht.le (by norm_num : (0:ℝ) < 5/12)) (by positivity)).trans
    rw [div_mul_eq_mul_div,← Real.rpow_add ht]
    norm_num
  have hc := mul_le_mul_of_nonneg_right (support_card_le hT)
    (by positivity : 0 ≤ 1 + Real.sqrt (T^(7/12:ℝ)))
  unfold envelope
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [hc,h₁,h₂,h₃,spacing_row hT hi,ht]

private theorem envelope_sum {T : ℝ} (hT : 1 < T) (f : Pair → ℝ) :
    (∑ i ∈ support T, ∑ j ∈ support T, |f i| * |f j| * envelope T i j) ≤
      14*T * ∑ i ∈ support T, f i ^ 2 := by
  have hsym (i j : Pair) : envelope T i j = envelope T j i := by
    rw [envelope,envelope,abs_sub_comm]
  have h₁ : (∑ i ∈ support T, ∑ j ∈ support T, (f i)^2 * envelope T i j) ≤
      14*T * ∑ i ∈ support T, f i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (envelope_row hT hi) (sq_nonneg _)
  have h₂ : (∑ i ∈ support T, ∑ j ∈ support T, (f j)^2 * envelope T i j) ≤
      14*T * ∑ i ∈ support T, f i ^ 2 := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) h₁
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hsym]
  apply le_trans (b := (∑ i ∈ support T, ∑ j ∈ support T,
    ((f i)^2 * envelope T i j + (f j)^2 * envelope T i j)/2))
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have h : |f i| * |f j| ≤ ((f i)^2+(f j)^2)/2 := by
      nlinarith only [sq_nonneg (|f i| - |f j|),sq_abs (f i),sq_abs (f j)]
    refine (mul_le_mul_of_nonneg_right h (by unfold envelope; positivity)).trans_eq ?_
    ring
  · simp only [← sum_div,sum_add_distrib]
    linarith only [h₁,h₂]

def difference (T : ℝ) (K : ℝ → ℝ) (i j : Pair) : ℝ :=
  K (freq i - freq j) + primeKernel T i j - if i = j then K 0 else 0

theorem kernelEnergy_identity {T : ℝ} (K : ℝ → ℝ) :
    kernelEnergy T K - signedPrime T - diagonal T * (K 0 / Real.log T) =
      (∑ i ∈ support T, ∑ j ∈ support T, coeff i * coeff j * difference T K i j) /
        (Real.log T)^3 := by
  have hd : (∑ i ∈ support T, ∑ j ∈ support T,
      coeff i * coeff j * (if i = j then K 0 else 0)) =
      (∑ i ∈ support T, arithWeight i) * K 0 := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    simp only [mul_ite,mul_zero,sum_ite_eq,ite_eq_left hi,← sq,
      coeff_sq (mem_filter.mp hi).2.1]
  simp only [kernelEnergy, signedPrime, diagonal,difference,primeKernel,
    mul_sub,mul_add,neg_mul,sum_neg_distrib,sum_sub_distrib,sum_add_distrib]
  rw [hd]
  ring

theorem kernelEnergy_bound {T C : ℝ} {K : ℝ → ℝ} (hT : 1 < T) (hC : 0 ≤ C)
    (hk : SignedKernel T C K) :
    |kernelEnergy T K - signedPrime T - diagonal T * (K 0 / Real.log T)| ≤
      14 * C * diagonal T / Real.log T := by
  have ht : 0 < T := by linarith
  have hl := Real.log_pos hT
  have herror (i : Pair) (hi : i ∈ support T) (j : Pair) (hj : j ∈ support T) :
      |difference T K i j| ≤ C/T * envelope T i j := by
    rw [difference]
    by_cases he : i = j
    · subst j
      rw [primeKernel_self hT hi,sub_self,ite_eq_left rfl,add_zero,sub_self,abs_zero]
      unfold envelope
      positivity
    · rw [ite_eq_right he,sub_zero]
      exact hk i hi j hj he
  have hh : (∑ i ∈ support T, coeff i ^ 2) = ∑ i ∈ support T, arithWeight i :=
    sum_congr rfl fun i hi => coeff_sq (mem_filter.mp hi).2.1
  rw [kernelEnergy_identity,abs_div,abs_of_pos (by positivity : 0 < (Real.log T)^3)]
  apply (div_le_iff₀ (by positivity : 0 < (Real.log T)^3)).mpr
  apply le_trans (b := (C/T) * ∑ i ∈ support T, ∑ j ∈ support T,
    |coeff i| * |coeff j| * envelope T i j)
  · apply (abs_sum_le_sum_abs _ _).trans
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    apply (abs_sum_le_sum_abs _ _).trans
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [abs_mul,abs_mul]
    refine (mul_le_mul_of_nonneg_left (herror i hi j hj) (by positivity)).trans_eq ?_
    ring
  · refine (mul_le_mul_of_nonneg_left (envelope_sum hT coeff) (by positivity : 0 ≤ C/T)).trans_eq ?_
    rw [hh,diagonal]
    field_simp

theorem kernelEnergy_tendsto {C : ℝ} {K : ℝ → ℝ → ℝ}
    (hC : 0 ≤ C) (hk : ∀ᶠ T : ℝ in atTop, SignedKernel T C (K T)) :
    Tendsto (fun T => kernelEnergy T (K T) - signedPrime T -
      diagonal T * (K T 0 / Real.log T)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ ((diagonal_tendsto.const_mul (14*C)).div_atTop
    Real.tendsto_log_atTop)
  filter_upwards [eventually_gt_atTop 1,hk] with T hT he
  rw [Real.norm_eq_abs]
  exact kernelEnergy_bound hT hC he

end StrictPCE.Coefficient.Rectangle
end
end
