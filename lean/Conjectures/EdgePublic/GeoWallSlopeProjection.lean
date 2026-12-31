import Mathlib

namespace X478
open MeasureTheory Set Filter Topology
open scoped FourierTransform

lemma half (z c : ℂ) (hz : z.re < 0) :
    IntegrableOn (fun s : ℝ => (1 + c*s) * Complex.exp (z*s)) (Ioi 0) ∧
    (∫ s : ℝ in Ioi 0, (1 + c*s) * Complex.exp (z*s)) = -z⁻¹ + c * z⁻¹^2 := by
  have hne : z ≠ 0 := by intro h; simp [h] at hz
  have hi := integrableOn_exp_mul_complex_Ioi hz 0
  have hj : IntegrableOn (fun s : ℝ => (s:ℂ) * Complex.exp (z*s)) (Ioi 0) := by
    have hb := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (p:=1) (b:=-z.re)
      (by norm_num) (by norm_num) (by linarith)
    apply (integrable_norm_iff (Continuous.aestronglyMeasurable (by fun_prop))).mp
    refine hb.congr_fun ?_ measurableSet_Ioi
    intro s hs
    simp [Complex.norm_exp, abs_of_pos (mem_Ioi.mp hs)]
  have ht : Tendsto (fun s : ℝ => (s:ℂ) * Complex.exp (z*s)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-z.re) (by linarith)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    simp [Complex.norm_exp, abs_of_pos hs]
  have hj' := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => ?_) (hi.add (Integrable.const_mul hj z)) ht
  · simp only [Pi.add_apply, integral_add hi (Integrable.const_mul hj z), integral_const_mul,
      integral_exp_mul_complex_Ioi hz, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      zero_mul, sub_zero] at hj'
    simp only [add_mul, one_mul, mul_assoc]
    constructor
    · exact hi.add (Integrable.const_mul hj c)
    rw [integral_add hi (Integrable.const_mul hj c), integral_const_mul,
      integral_exp_mul_complex_Ioi hz, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have H : (∫ s : ℝ in Ioi 0, (s:ℂ) * Complex.exp (z*s)) = z⁻¹^2 := by
      field_simp at hj' ⊢
      linear_combination hj'
    rw [H]
    ring
  · have dd : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 s := by
      simpa using (hasDerivAt_id' s).ofReal_comp
    convert dd.mul (dd.const_mul z).cexp using 1
    simp only [Pi.add_apply]
    ring

noncomputable def ker (a s : ℝ) : ℂ :=
  ((1+a*|2*Real.pi*s|)*Real.exp (-|2*Real.pi*s|) : ℝ)
noncomputable def integr (a t s : ℝ) : ℂ :=
  Complex.exp ((↑(-2*Real.pi*s*t) : ℂ)*Complex.I) * ker a s
noncomputable def arg (t : ℝ) : ℂ := -(2*(Real.pi:ℂ)*(1+t*Complex.I))
noncomputable def coeff (a : ℝ) : ℂ := a * (2*(Real.pi:ℂ))

lemma halfInt (a t : ℝ) : IntegrableOn (integr a t) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), integr a t s) = -(arg t)⁻¹ + coeff a * (arg t)⁻¹^2 := by
  have hn : (arg t).re < 0 := by
    simp [arg, Complex.mul_re, Complex.mul_im]
    linarith [Real.pi_pos]
  have he : EqOn (integr a t)
      (fun s : ℝ => (1+coeff a*s) * Complex.exp (arg t*s)) (Ioi 0) := by
    intro s hs
    have hs' := mem_Ioi.mp hs
    simp only [integr, ker, coeff, arg, abs_of_pos (show 0 < 2*Real.pi*s by positivity),
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_ofNat]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2 <;> ring
  rw [integrableOn_congr_fun he measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi he]
  exact half _ _ hn

lemma integrNeg (a t s : ℝ) : integr a t (-s) = integr a (-t) s := by
  simp only [integr, ker, mul_neg, neg_mul, abs_neg]

lemma intAll (a t : ℝ) : Integrable (integr a t) := by
  have h : IntegrableOn (integr a t) (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have he : IntegrableOn (integr a (-t)) (Ioi (-0)) := by simpa using (halfInt a (-t)).1
    have ho : IntegrableOn (fun x => integr a (-t) (-x)) (Iio 0) := he.comp_neg_Iio
    simp only [integrNeg, neg_neg] at ho
    exact ho
  simpa [Ioi_union_Iic] using ((halfInt a t).1.union h)

lemma argInv (t : ℝ) : (arg t)⁻¹ = -(1 - t*Complex.I) / (2*(Real.pi:ℂ)*(1+(t:ℂ)^2)) := by
  have h1 : 1+(t:ℂ)^2 ≠ 0 := by exact_mod_cast (show (1+t^2:ℝ) ≠ 0 by positivity)
  have h2 : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h3 : (1+(t:ℂ)*Complex.I) ≠ 0 := by
    intro h
    have hy := congrArg Complex.re h
    simp at hy
  unfold arg
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

noncomputable def rho (a t : ℝ) : ℝ :=
  (1+a+(1-a)*t^2)/(Real.pi*(1+t^2)^2)

lemma ft (a : ℝ) : 𝓕 (ker a) = fun t => (rho a t : ℂ) := by
  funext t
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ s, integr a t s) = _
  rw [← integral_add_compl measurableSet_Ioi (intAll a t) (s:=Ioi 0), compl_Ioi]
  have hneg : (∫ s in Iic (0:ℝ), integr a t s) = ∫ s in Ioi (0:ℝ), integr a (-t) s := by
    simpa only [neg_zero, integrNeg] using (integral_comp_neg_Ioi 0 (integr a t)).symm
  rw [hneg, (halfInt a t).2, (halfInt a (-t)).2, argInv, argInv]
  unfold rho coeff
  push_cast
  have h1 : 1+(t:ℂ)^2 ≠ 0 := by exact_mod_cast (show (1+t^2:ℝ) ≠ 0 by positivity)
  have h2 : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [neg_sq]
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

lemma intRho (a : ℝ) : Integrable (rho a) := by
  have hc : Continuous (rho a) := by unfold rho; fun_prop (disch := intro x; positivity)
  refine (integrable_inv_one_add_sq.const_mul ((|1+a|+|1-a|)/Real.pi)).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, rho, abs_div, abs_of_pos (show 0<Real.pi*(1+t^2)^2 by positivity)]
  have hp := Real.pi_pos
  field_simp
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
  nlinarith [mul_nonneg (abs_nonneg (1+a)) (sq_nonneg t), abs_nonneg (1-a)]

lemma cInt (a x : ℝ) :
    (∫ t : ℝ, Complex.exp ((t*x:ℝ) * Complex.I) * (rho a t : ℂ)) =
      (↑((1+a*|x|)*Real.exp (-|x|)) : ℂ) := by
  have hk : Integrable (ker a) := by
    rw [show ker a = integr a 0 from funext fun s => by simp [integr]]
    exact intAll a 0
  have hc : Continuous (ker a) := by unfold ker; fun_prop
  have hh : Integrable (𝓕 (ker a)) := by
    rw [ft]
    exact (intRho a).ofReal
  have he := congrFun (hc.fourierInv_fourier_eq hk hh) (x/(2*Real.pi))
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul, ft] at he
  have hp := Real.pi_pos
  simp only [smul_eq_mul, ker, mul_div_cancel₀ _ (show (2:ℝ)*Real.pi ≠ 0 by positivity)] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with t
  rw [show -2*Real.pi*t*-(x/(2*Real.pi)) = t*x by field_simp]

theorem four (a : ℝ) :
    let ρ := fun t : ℝ => (1+a+(1-a)*t^2)/(Real.pi*(1+t^2)^2)
    Integrable ρ ∧ ∀ x y : ℝ, (∫ t : ℝ, Real.cos (y+t*x)*ρ t) =
      (1+a*|x|)*Real.exp (-|x|)*Real.cos y := by
  refine ⟨intRho a, ?_⟩
  intro x y
  have hi : Integrable (fun t : ℝ => Complex.exp (↑(y+t*x) * Complex.I) * (rho a t : ℂ)) := by
    have hi : Integrable (fun t : ℝ => (rho a t : ℂ)) := (intRho a).ofReal
    refine hi.mono ?_ ?_
    · exact Continuous.aestronglyMeasurable (by unfold rho; fun_prop (disch := intro t; positivity))
    · filter_upwards with t
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  have he := integral_re hi
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re] at he
  refine he.trans ?_
  conv_lhs => simp only [Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]
  rw [integral_const_mul, cInt]
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]

end X478

namespace X478

theorem series (q a y : ℝ) (hq : 0 < q) (hq' : q < 1) :
    HasSum (fun j : ℕ => q^(j+1) / ((j:ℝ)+1) *
      ((1+a*((j:ℝ)+1))*Real.cos (((j:ℝ)+1)*y)))
      (-Real.log (Real.sqrt (1-2*q*Real.cos y+q^2)) +
        a * ((q*Real.cos y-q^2)/(1-2*q*Real.cos y+q^2))) := by
  let z : ℂ := q * Complex.exp (y * Complex.I)
  have hn : ‖z‖ = q := by
    simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_pos hq]
  have hz : ‖z‖ < 1 := hn.trans_lt hq'
  have hr : z.re = q * Real.cos y := by
    simp [z, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  have hp (n : ℕ) : (z ^ n).re = q ^ n * Real.cos (n * y) := by
    have he : (n : ℂ) * ((y : ℂ) * Complex.I) = ((n * y : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    unfold z
    rw [mul_pow, ← Complex.exp_nat_mul, he, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have hs : Complex.normSq (1-z) = 1 - 2*q*Real.cos y + q^2 := by
    rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq z, hn, one_mul,
      Complex.conj_re, hr, Complex.normSq_one]
    ring
  have hl : (-Complex.log (1-z)).re =
      -Real.log (Real.sqrt (1-2*q*Real.cos y+q^2)) := by
    rw [Complex.neg_re, Complex.log_re, ← hs, Complex.normSq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have hg : (z * (1-z)⁻¹).re = (q*Real.cos y-q^2)/(1-2*q*Real.cos y+q^2) := by
    rw [← div_eq_mul_inv, Complex.div_re, hs, ← add_div, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    congr 1
    have him := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, hn] at him
    linarith
  have h1 := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' hz)
  have h2 := Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one hz).mul_left z)
  rw [hl] at h1
  rw [hg] at h2
  convert h1.add (h2.mul_left a) using 1
  funext j
  rw [← pow_succ', hp, ← Complex.ofReal_natCast j, ← Complex.ofReal_one,
    ← Complex.ofReal_add, Complex.div_ofReal_re, hp]
  push_cast
  field_simp

end X478

open MeasureTheory Filter Topology

namespace X478

theorem monoLimit (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (L : ℝ)
    (hi : ∀ n, Integrable (F n)) (hm : ∀ x, Monotone fun n => F n x)
    (ht : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hl : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 L)) :
    Integrable f ∧ L = ∫ x, f x := by
  let G := fun n => F n - F 0
  have hg (n : ℕ) : Integrable (G n) := (hi n).sub (hi 0)
  have he (n : ℕ) : (∫⁻ x, ‖G n x‖ₑ) =
      ENNReal.ofReal ((∫ x, F n x) - (∫ x, F 0 x)) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hg n), ← integral_sub (hi n) (hi 0)]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [G,Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hm x (Nat.zero_le n)))]
  have hfin : Integrable (f - F 0) := by
    apply integrable_of_tendsto (G := G) _ (fun n => (hg n).aestronglyMeasurable)
    · simp_rw [he]
      have hc := (ENNReal.continuous_ofReal.tendsto (L - ∫ x, F 0 x)).comp
        (hl.sub (tendsto_const_nhds (x := ∫ x, F 0 x)))
      exact hc.liminf_eq ▸ ENNReal.ofReal_ne_top
    · filter_upwards [ht] with x hx
      exact hx.sub tendsto_const_nhds
  have hf : Integrable f := by simpa using hfin.add (hi 0)
  exact ⟨hf, tendsto_nhds_unique hl
    (integral_tendsto_of_tendsto_of_monotone hi hf (Eventually.of_forall hm) ht)⟩

theorem limit (x y : ℝ) (h : x ≠ 0 ∨ Real.cos y ≠ 1)
    (ρ : ℝ → ℝ) (hp : ∀ t, 0 ≤ ρ t) (hi : Integrable ρ)
    (hint : ∀ q : ℝ, 0 < q → q < 1 →
      Integrable (fun t : ℝ => -Real.log (Real.sqrt (1-2*q*Real.cos (y+t*x)+q^2))*ρ t))
    (L : ℝ) (hl : Tendsto (fun q : ℝ =>
      ∫ t : ℝ, -Real.log (Real.sqrt (1-2*q*Real.cos (y+t*x)+q^2))*ρ t) (𝓝[<] 1) (𝓝 L)) :
    Integrable (fun t : ℝ => -Real.log (Real.sqrt (2-2*Real.cos (y+t*x)))*ρ t) ∧
      L = ∫ t : ℝ, -Real.log (Real.sqrt (2-2*Real.cos (y+t*x)))*ρ t := by
  obtain ⟨q,hq,hqI,hqt⟩ := exists_seq_strictMono_tendsto' (show (0:ℝ) < 1 by norm_num)
  have hqL : Tendsto q atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hqt, Eventually.of_forall fun n => (hqI n).2⟩
  let D := fun (n : ℕ) (t : ℝ) => 1-2*q n*Real.cos (y+t*x)+(q n)^2
  let F := fun (n : ℕ) (t : ℝ) => -Real.log (Real.sqrt (D n t))*ρ t + (Real.log (q n)/2)*ρ t
  let f := fun t : ℝ => -Real.log (Real.sqrt (2-2*Real.cos (y+t*x)))*ρ t
  have hiF (n : ℕ) : Integrable (F n) :=
    (hint (q n) (hqI n).1 (hqI n).2).add (hi.const_mul _)
  have hd (n : ℕ) (t : ℝ) : 0 < D n t := by
    unfold D
    have hp' := mul_nonneg (hqI n).1.le (sub_nonneg.mpr (Real.cos_le_one (y+t*x)))
    nlinarith [sq_pos_of_pos (sub_pos.mpr (hqI n).2)]
  have hm (t : ℝ) : Monotone fun n => F n t := by
    intro n m hnm
    have h1 := (hqI n).1
    have h2 := (hqI m).1
    have hprod : q n * q m ≤ 1 :=
      (mul_le_mul_of_nonneg_right (hqI n).2.le h2.le).trans (by simpa using (hqI m).2.le)
    have hr : D m t / q m ≤ D n t / q n := by
      apply (div_le_div_iff₀ h2 h1).mpr
      unfold D
      nlinarith [mul_nonneg (sub_nonneg.mpr (hq.monotone hnm)) (sub_nonneg.mpr hprod)]
    have hg := Real.log_le_log (div_pos (hd m t) h2) hr
    rw [Real.log_div (hd m t).ne' h2.ne', Real.log_div (hd n t).ne' h1.ne'] at hg
    dsimp only [F]
    rw [Real.log_sqrt (hd n t).le,Real.log_sqrt (hd m t).le,← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (hp t)
  have hae : ∀ᵐ t : ℝ, Real.cos (y+t*x) ≠ 1 := by
    by_cases hx : x = 0
    · exact Eventually.of_forall fun t => by simpa [hx] using h.resolve_left (not_not.mpr hx)
    rw [ae_iff]
    apply Set.Countable.measure_zero
    apply (Set.countable_range (fun k : ℤ => ((k : ℝ) * (2*Real.pi) - y) / x)).mono
    intro t ht
    obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp (not_not.mp ht)
    exact ⟨k,(div_eq_iff hx).mpr (by linarith)⟩
  have ht : ∀ᵐ t, Tendsto (fun n => F n t) atTop (𝓝 (f t)) := by
    filter_upwards [hae] with t ht
    have hd' : 0 < 2-2*Real.cos (y+t*x) := by
      linarith [(Real.cos_le_one (y+t*x)).lt_of_ne ht]
    have hdt : Tendsto (fun n => D n t) atTop (𝓝 (2-2*Real.cos (y+t*x))) := by
      have hc : Continuous (fun r : ℝ => 1-2*r*Real.cos (y+t*x)+r^2) := by fun_prop
      rw [show 2-2*Real.cos (y+t*x) = 1-2*1*Real.cos (y+t*x)+(1:ℝ)^2 by ring]
      exact (hc.tendsto 1).comp hqt
    have h1 := ((hdt.sqrt.log (Real.sqrt_pos.mpr hd').ne').neg.mul_const (ρ t))
    have h2 := ((hqt.log one_ne_zero).div_const 2).mul_const (ρ t)
    simpa only [F,f,Real.log_one,zero_div,zero_mul,add_zero] using h1.add h2
  have htL : Tendsto (fun n => ∫ t, F n t) atTop (𝓝 L) := by
    have h1 := hl.comp hqL
    have h2 := ((hqt.log one_ne_zero).div_const 2).mul_const (∫ t, ρ t)
    have h3 := h1.add h2
    simp only [Real.log_one,zero_div,zero_mul,add_zero] at h3
    apply h3.congr'
    refine Eventually.of_forall fun n => ?_
    dsimp only [F,D,Function.comp_apply]
    rw [integral_add (hint (q n) (hqI n).1 (hqI n).2) (hi.const_mul _),integral_const_mul]
  exact monoLimit F f L hiF hm ht htL

end X478

namespace X478

open Filter Topology

theorem rhs (a x y : ℝ) (h : x ≠ 0 ∨ Real.cos y ≠ 1) :
    Tendsto (fun q : ℝ =>
      let r := q * Real.exp (-|x|);
      -Real.log (Real.sqrt (1-2*r*Real.cos y+r^2)) +
        a * |x| * ((r*Real.cos y-r^2)/(1-2*r*Real.cos y+r^2)))
      (𝓝[<] 1) (𝓝 ((a*x*Real.sinh x/(Real.cosh x-Real.cos y) -
        Real.log (2*(Real.cosh x-Real.cos y))+(1-a)*|x|)/2)) := by
  have hpos : 0 < Real.cosh x - Real.cos y := by
    apply sub_pos.mpr
    rcases h with h | h
    · exact lt_of_le_of_lt (Real.cos_le_one _) (Real.one_lt_cosh.mpr h)
    · exact lt_of_lt_of_le (lt_of_le_of_ne (Real.cos_le_one _) h) (Real.one_le_cosh _)
  let r := Real.exp (-|x|)
  have hr : 0 < r := Real.exp_pos _
  have hd : 1 - 2*r*Real.cos y + r^2 = r * (2 * (Real.cosh x - Real.cos y)) := by
    rw [← Real.cosh_abs x, Real.cosh_eq]
    have hm : r * Real.exp |x| = 1 := by
      unfold r
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    change 1 - 2 * r * Real.cos y + r^2 = r * (2 * ((Real.exp |x| + r) / 2 - Real.cos y))
    linear_combination -hm
  have hdp : 0 < 1 - 2*r*Real.cos y + r^2 := hd.symm ▸ mul_pos hr (mul_pos two_pos hpos)
  have hs : |x| * Real.sinh |x| = x * Real.sinh x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, Real.sinh_neg, neg_mul_neg]
  have hs' : Real.sinh |x| = Real.cosh x - r := by
    have he := Real.cosh_sub_sinh |x|
    rw [Real.cosh_abs] at he
    unfold r
    linarith
  let F := fun q : ℝ =>
    -Real.log (Real.sqrt (1-2*(q*r)*Real.cos y+(q*r)^2)) +
      a * |x| * (((q*r)*Real.cos y-(q*r)^2)/(1-2*(q*r)*Real.cos y+(q*r)^2))
  have hc : ContinuousAt F 1 := by
    unfold F
    fun_prop (disch := simp only [one_mul]; positivity)
  have hval : F 1 = (a*x*Real.sinh x/(Real.cosh x-Real.cos y) -
      Real.log (2*(Real.cosh x-Real.cos y))+(1-a)*|x|)/2 := by
    dsimp [F]
    rw [one_mul, Real.log_sqrt hdp.le, hd, Real.log_mul hr.ne' (mul_pos two_pos hpos).ne',
      show Real.log r = -|x| from Real.log_exp _, mul_assoc a x, ← hs, hs']
    field_simp
    ring
  rw [← hval]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

end X478

namespace X478

open MeasureTheory Filter Topology

theorem exchange (a x y : ℝ) (ρ : ℝ → ℝ) (hi : Integrable ρ)
    (hf : ∀ v w : ℝ, (∫ t : ℝ, Real.cos (w+t*v)*ρ t) =
      (1+a*|v|)*Real.exp (-|v|)*Real.cos w)
    (q : ℝ) (hq : 0 < q) (h1 : q < 1) :
    let r := q * Real.exp (-|x|)
    let J := fun t : ℝ => -Real.log (Real.sqrt (1-2*q*Real.cos (y+t*x)+q^2))*ρ t
    Integrable J ∧ (∫ t, J t) = -Real.log (Real.sqrt (1-2*r*Real.cos y+r^2)) +
      a*|x| *((r*Real.cos y-r^2)/(1-2*r*Real.cos y+r^2)) := by
  intro r J
  let k := fun j : ℕ => (j:ℝ)+1
  let v := fun (j : ℕ) (t : ℝ) => q^(j+1) / k j * Real.cos (k j * (y+t*x))
  let g := fun (j : ℕ) (t : ℝ) => v j t * ρ t
  have hk (j) : 1 ≤ k j := by unfold k; simp
  have hg (j : ℕ) (t : ℝ) : ‖v j t‖ ≤ q^(j+1) := by
    have hk' := hk j
    have hkp : 0 < k j := by linarith
    unfold v
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity), Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (div_le_self (by positivity) hk')
  have gs (t : ℝ) :
      HasSum (fun j => v j t) (-Real.log (Real.sqrt (1-2*q*Real.cos (y+t*x)+q^2))) := by
    simpa only [v,k,zero_mul,one_mul,add_zero,zero_add] using series q 0 (y+t*x) hq h1
  have sq : Summable fun j : ℕ => q^(j+1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq.le h1)
  have hv (j : ℕ) : Integrable (g j) :=
    hi.bdd_mul (f := v j) (by unfold v; fun_prop) (Eventually.of_forall (hg j))
  have hmaj (j : ℕ) : (∫ t : ℝ, ‖g j t‖) ≤ q^(j+1) * (∫ t, ‖ρ t‖) := by
    rw [← integral_const_mul]
    apply integral_mono (hv j).norm (hi.norm.const_mul _)
    intro t
    dsimp only [g]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hg j t) (norm_nonneg _)
  have summ := Summable.of_nonneg_of_le (fun j => integral_nonneg fun t => norm_nonneg _)
    hmaj (sq.mul_right _)
  have exch := hasSum_integral_of_summable_integral_norm hv summ
  have eq (t : ℝ) : (∑' j, g j t) = J t := ((gs t).mul_right (ρ t)).tsum_eq
  simp_rw [eq] at exch
  constructor
  · unfold J
    refine hi.bdd_mul (c := ∑' j : ℕ, q^(j+1)) (by apply Measurable.aestronglyMeasurable; fun_prop) (Eventually.of_forall ?_)
    intro t
    rw [← (gs t).tsum_eq]
    exact (norm_tsum_le_tsum_norm (gs t).summable.norm).trans
      ((gs t).summable.norm.tsum_le_tsum (fun j => hg j t) sq)
  · have hr : 0 < r := by unfold r; positivity
    have hr' : r < 1 := (mul_le_of_le_one_right hq.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x)))).trans_lt h1
    refine exch.unique ((series r (a*|x|) y hr hr').congr_fun ?_)
    intro j
    have he : g j = fun t => q^(j+1)/k j * (Real.cos ((k j*y)+t*(k j*x))*ρ t) := by
      funext t
      dsimp [g,v]
      rw [mul_assoc, show k j * (y+t*x) = k j*y+t*(k j*x) by ring]
    rw [he,integral_const_mul,hf,abs_mul,abs_of_pos (by unfold k; positivity : 0 < k j),
      show -(k j * |x|) = ((↑(j+1) : ℝ)) * -|x| by unfold k; push_cast; ring, Real.exp_nat_mul]
    unfold r k
    rw [mul_pow]
    ring

end X478


theorem Conjectures.EdgePublic.GeoWallSlopeProjection : (by
  classical
  exact (let W := fun a x y : ℝ => (a*x*Real.sinh x/(Real.cosh x-Real.cos y)-
 Real.log (2*(Real.cosh x-Real.cos y))+(1-a)*|x|)/2

∀ a x y : ℝ, x ≠ 0 ∨ Real.cos y ≠ 1 →
 let F := fun t : ℝ => -Real.log (Real.sqrt (2-2*Real.cos (y+t*x)))*
  (1+a+(1-a)*t^2)/(Real.pi*(1+t^2)^2)
 MeasureTheory.Integrable F ∧ W a x y = ∫ t, F t)) := by
  classical
  intro W a x y h F
  let H := fun (b t : ℝ) => -Real.log (Real.sqrt (2-2*Real.cos (y+t*x))) *
      ((1+b+(1-b)*t^2)/(Real.pi*(1+t^2)^2))
  have part (b : ℝ) (hb : b = 0 ∨ b = 1) :
      MeasureTheory.Integrable (H b) ∧ W b x y = ∫ t, H b t := by
    let ρ := fun t : ℝ => (1+b+(1-b)*t^2)/(Real.pi*(1+t^2)^2)
    have hp (t) : 0 ≤ ρ t := by
      unfold ρ
      rcases hb with rfl|rfl <;> norm_num <;> positivity
    obtain ⟨hi,hf⟩ := X478.four b
    have ex := X478.exchange b x y ρ hi hf
    refine X478.limit x y h ρ hp hi (fun q hq h1 => (ex q hq h1).1) _ ?_
    apply (X478.rhs b x y h).congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with q hq
    exact (ex q hq.1 hq.2).2.symm
  obtain ⟨i0,e0⟩ := part 0 (.inl rfl)
  obtain ⟨i1,e1⟩ := part 1 (.inr rfl)
  have e : F = fun t => (1-a)*H 0 t + a*H 1 t := by
    funext t
    unfold F H
    simp only [div_eq_mul_inv]
    ring
  rw [e]
  have i := i0.const_mul (1-a)
  have j := i1.const_mul a
  refine ⟨i.add j, ?_⟩
  rw [MeasureTheory.integral_add i j, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, ← e0, ← e1]
  unfold W
  ring
