import Mathlib
import Conjectures.EdgePublic.GeoCurvatureOverlapMoments
noncomputable section
open MeasureTheory Filter Topology COV31
namespace X482

def step (e : Bool) (x : ℝ) : ℂ := if e then Complex.I * (x:ℂ) else (x:ℂ)
def coord (e : Bool) (z : ℂ) : ℝ := if e then z.im else z.re
def D (e : Bool) (t : ℝ) (z : ℂ) : ℝ := coord e z / (2*t) * R t z
def DD (e : Bool) (z : ℂ) : ℝ := ∫ t, D e t z ∂μ
def M (a b : ℂ) : ℝ := ∫ z : ℂ, z.im^2*green (z-a)*green (z-b)
def P (a b : ℂ) : ℝ := ∫ z : ℂ, green (z-a)*green (z-b)
def mix (e : Bool) (a b : ℂ) : ℝ :=
  deriv (fun y : ℝ => deriv (fun x : ℝ => M (a+step e x) (b+step e y)) 0) 0
def C (t : ℝ) : ℝ := 4*(1+1/Real.sqrt t)*Real.exp t

end X482
end

noncomputable section
open MeasureTheory Filter Topology COV31
namespace X482

theorem heatDer (e : Bool) (t : ℝ) (ht : 0 < t) (z a : ℂ) (x : ℝ) :
    HasDerivAt (fun r : ℝ => R t (z-(a+step e r))) (D e t (z-(a+step e x))) x := by
  have hs (r : ℝ) : ‖z-(a+step e r)‖^2 =
      ‖z-a‖^2 - 2 * coord e (z-a) * r + r^2 := by
    cases e <;> simp [step, coord, Complex.sq_norm, Complex.normSq_apply] <;> ring
  have hv : coord e (z-(a+step e x)) = coord e (z-a) - x := by
    cases e <;> simp [step, coord] <;> ring
  have hsq : HasDerivAt (fun r : ℝ => ‖z-(a+step e r)‖^2)
      (-2 * coord e (z-(a+step e x))) x := by
    simp_rw [hs]
    rw [hv]
    convert ((hasDerivAt_const x (‖z-a‖^2)).sub
      ((hasDerivAt_id' x).const_mul (2 * coord e (z-a)))).add
        ((hasDerivAt_id' x).pow 2) using 1
    ring
  unfold D R
  convert (((hasDerivAt_const x (-t)).sub (hsq.div_const (4*t))).exp.div_const
    (4*Real.pi*t)) using 1
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem coordBound (e : Bool) (z : ℂ) : |coord e z| ≤ ‖z‖ := by
  cases e
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

theorem heatLe (e : Bool) (t : ℝ) (ht : 0 < t) (z : ℂ) :
    ‖R t z‖ ≤ C t * R (2*t) z ∧ ‖D e t z‖ ≤ C t * R (2*t) z := by
  let u := ‖z‖^2/(8*t)
  have hu : 0 ≤ u := by unfold u; positivity
  have h0 : 0 ≤ R t z := by unfold R; positivity
  have h1 : 0 ≤ R (2*t) z := by unfold R; positivity
  have he : Real.exp u * R t z = 2 * Real.exp t * R (2*t) z := by
    unfold R
    rw [← mul_div_assoc, ← Real.exp_add, ← mul_div_assoc, mul_assoc 2,
      ← Real.exp_add, show u + (-t-‖z‖^2/(4*t)) = t+(-(2*t)-‖z‖^2/(4*(2*t))) by
        unfold u; ring]
    ring
  have ha : 1 ≤ Real.exp u := Real.one_le_exp_iff.mpr hu
  have hb : ‖z‖ / (2*Real.sqrt t) ≤ Real.exp u := by
    have hv : (‖z‖ / (2*Real.sqrt t))^2 = 2*u := by
      rw [div_pow, mul_pow, Real.sq_sqrt ht.le]
      unfold u
      ring
    nlinarith [sq_nonneg (‖z‖ / (2*Real.sqrt t) - 1), Real.add_one_le_exp u]
  have hc : |coord e z| / (2*t) ≤ 1/Real.sqrt t * Real.exp u := by
    calc
      _ ≤ ‖z‖ / (2*t) := div_le_div_of_nonneg_right (coordBound e z) (by positivity)
      _ = 1/Real.sqrt t * (‖z‖/(2*Real.sqrt t)) := by
        have ht' : 0 < Real.sqrt t := by positivity
        field_simp
        rw [Real.sq_sqrt ht.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have hsq : 0 ≤ 1/Real.sqrt t := by positivity
  constructor
  · rw [Real.norm_of_nonneg h0]
    calc
      _ ≤ Real.exp u * R t z := le_mul_of_one_le_left h0 ha
      _ = _ := he
      _ ≤ _ := by
        unfold C
        gcongr; linarith
  · rw [D, norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < 2*t)]
    calc
      _ ≤ 1/Real.sqrt t * Real.exp u * R t z := mul_le_mul_of_nonneg_right hc h0
      _ = (2 * (1/Real.sqrt t) * Real.exp t) * R (2*t) z := by
        rw [mul_assoc, he]; ring
      _ ≤ _ := by
        unfold C
        gcongr <;> linarith

theorem heatAway (e : Bool) {t : ℝ} (ht : 0 < t) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : r ≤ ‖z‖) :
    ‖R t z‖ ≤ Real.exp (-t) / (Real.pi*r^2) ∧
    ‖D e t z‖ ≤ Real.exp (-t) * 4 / (Real.pi*r^3) := by
  have hp := hr.trans_le hz
  let u := ‖z‖^2/(4*t)
  have hu : 0 < u := by unfold u; positivity
  have hR : 0 ≤ R t z := by unfold R; positivity
  have hEq : R t z = Real.exp (-t) / (Real.exp u * (4*Real.pi*t)) := by
    unfold R u
    rw [Real.exp_sub]
    ring
  constructor
  · rw [Real.norm_of_nonneg hR, hEq]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    calc
      _ ≤ Real.pi*‖z‖^2 := by gcongr
      _ = u * (4*Real.pi*t) := by unfold u; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u]) (by positivity)
  · rw [D, norm_mul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2*t),
      Real.norm_of_nonneg hR]
    calc
      _ ≤ ‖z‖/(2*t) * R t z := by gcongr; exact coordBound e z
      _ = (Real.exp (-t) * 4 / (Real.pi*‖z‖^3)) * (u^2/2 / Real.exp u) := by
        rw [hEq]
        unfold u
        field_simp
      _ ≤ Real.exp (-t) * 4 / (Real.pi*‖z‖^3) :=
        mul_le_of_le_one_right (by positivity) ((div_le_one (Real.exp_pos _)).mpr
          (by linarith [Real.quadratic_le_exp_of_nonneg hu.le]))
      _ ≤ _ := by gcongr

theorem derivGreen (e : Bool) (z : ℂ) (hz : z ≠ 0) :
    deriv (fun r : ℝ => green (z+step e r)) 0 = - DD e z := by
  let r := ‖z‖/2
  have h0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hr : 0 < r := half_pos h0
  have hi : Integrable (fun t : ℝ => Real.exp (-t)) μ := integrableOn_exp_neg_Ioi 0
  have he : step e 0 = 0 := by simp [step]
  have hd (x : ℝ) (hx : x ∈ Metric.ball (0:ℝ) r) : r ≤ ‖z-(0+step e x)‖ := by
    have hs : ‖step e x‖ = ‖x‖ := by cases e <;> simp [step]
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [zero_add]
    have ha := norm_sub_norm_le z (step e x)
    unfold r at *
    linarith
  have hpos : ∀ᵐ t : ℝ ∂μ, 0 < t :=
    ae_restrict_mem (μ := volume) measurableSet_Ioi
  have hbase : HasDerivAt (fun x : ℝ => green (z-(0+step e x))) (DD e z) 0 := by
    have hF (x : ℝ) : AEStronglyMeasurable (fun t => R t (z-(0+step e x))) μ := by
      unfold R
      apply Measurable.aestronglyMeasurable
      fun_prop
    have hi0 : Integrable (fun t => R t (z-(0+step e 0))) μ := by
      apply (hi.div_const (Real.pi*r^2)).mono' (hF 0)
      filter_upwards [hpos] with t ht
      exact (heatAway e ht hr (hd 0 (Metric.mem_ball_self hr))).1
    have hD : AEStronglyMeasurable (fun t => D e t (z-(0+step e 0))) μ := by
      unfold D R
      fun_prop
    have hu : ∀ᵐ t : ℝ ∂μ, ∀ x ∈ Metric.ball (0:ℝ) r,
        ‖D e t (z-(0+step e x))‖ ≤ Real.exp (-t) * 4 / (Real.pi*r^3) := by
      filter_upwards [hpos] with t ht x hx
      exact (heatAway e ht hr (hd x hx)).2
    have hw := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x t => R t (z-(0+step e x)))
      (F' := fun x t => D e t (z-(0+step e x)))
      (bound := fun t => Real.exp (-t) * 4 / (Real.pi*r^3))
      (Metric.ball_mem_nhds (0:ℝ) hr) (Eventually.of_forall hF) hi0 hD hu
      ((hi.mul_const 4).div_const _) (by
        filter_upwards [hpos] with t ht x _
        exact heatDer e t ht z 0 x)).2
    simpa only [he, zero_add, sub_zero, green, DD] using hw
  have hneg (x : ℝ) : step e (-x) = -step e x := by cases e <;> simp [step]
  have hx : HasDerivAt (fun x : ℝ => green (z-(0+step e x))) (DD e z) (-(0:ℝ)) :=
    by simpa using hbase
  simpa only [Function.comp_def, zero_add, hneg, sub_neg_eq_add, mul_neg, mul_one] using
    (hx.comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg).deriv

end X482
end

noncomputable section
open MeasureTheory Filter Topology COV31
namespace X482

theorem major (a b : ℂ) (h : a ≠ b) :
    ∃ B : ℝ × ℝ → ℝ, Integrable B (μ.prod μ) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x y : ℂ), ‖x-a‖ < δ → ‖y-b‖ < δ →
    ∀ (t u : ℝ), 0 < t → 0 < u → C t * C u * value true x y (2*t) (2*u) ≤ B (t,u) := by
  let f := fun t : ℝ => Real.exp (-t) * (1 + 1/Real.sqrt t)
  have hf : Integrable f μ := by
    have h0 : Integrable (fun t : ℝ => Real.exp (-t)) μ := by
      simpa [μ, IntegrableOn] using Real.GammaIntegral_convergent (show (0:ℝ)<1 by norm_num)
    have h1 : Integrable (fun t : ℝ => Real.exp (-t)*t^(-(1/2:ℝ))) μ := by
      have hh := Real.GammaIntegral_convergent (show 0 < (1/2:ℝ) by norm_num)
      rw [show (1/2:ℝ) - 1 = -(1/2:ℝ) by norm_num] at hh
      exact hh
    apply (h0.add h1).congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
    simp only [f, Pi.add_apply, Real.sqrt_eq_rpow, Real.rpow_neg ht.le, mul_add, mul_one, one_div]
  let δ := ‖a-b‖/4
  let A := ‖a‖ + ‖b‖ + δ
  let D := δ^2/4
  have hd : 0 < δ := div_pos (norm_sub_pos_iff.mpr h) (by norm_num)
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 < D := by unfold D; positivity
  let K := (16/(4*Real.pi))*(A^2/D+1)
  refine ⟨fun z => K * (f z.1 * f z.2), (hf.mul_prod hf).const_mul K, δ, hd, ?_⟩
  intro x y hx hy t u ht hu
  have hxy : δ ≤ ‖x-y‖ := by
    have h1 := dist_triangle a x b
    have h2 := dist_triangle x y b
    simp only [dist_eq_norm] at h1 h2
    rw [norm_sub_rev a x] at h1
    unfold δ at *
    linarith
  have hx' : |x.im| ≤ A := by
    refine (Complex.abs_im_le_norm x).trans ?_
    unfold A
    linarith [norm_le_norm_sub_add x a, norm_nonneg b]
  have hy' : |y.im| ≤ A := by
    refine (Complex.abs_im_le_norm y).trans ?_
    unfold A
    linarith [norm_le_norm_sub_add y b, norm_nonneg a]
  let s := 2*t + 2*u
  let w := ‖x-y‖^2/(4*s)
  let m := (2*u*x.im + 2*t*y.im)/s
  let M := m^2 + 2*(2*t*(2*u)/s)
  have hs : 0 < s := by unfold s; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  have hm : |m| ≤ A := by
    unfold m
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    apply (abs_add_le _ _).trans
    rw [abs_mul (2*u), abs_mul (2*t), abs_of_pos (show 0 < 2*u by positivity),
      abs_of_pos (show 0 < 2*t by positivity)]
    unfold s
    linarith [mul_le_mul_of_nonneg_left hx' hu.le, mul_le_mul_of_nonneg_left hy' ht.le]
  have hM : M ≤ A^2+s := by
    refine add_le_add (sq_le_sq.mpr (hm.trans (le_abs_self _))) ?_
    rw [← mul_div_assoc, div_le_iff₀ hs]
    unfold s
    nlinarith [sq_nonneg (t-u)]
  have hws : D ≤ Real.exp w * s := by
    calc
      D ≤ ‖x-y‖^2 / 4 := by unfold D; gcongr
      _ = w * s := by unfold w; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp w]) hs.le
  have hdec : Real.exp (-w) / s ≤ 1/D := by
    rw [Real.exp_neg, ← one_div, ← div_mul_eq_div_div]
    exact one_div_le_one_div_of_le hD hws
  have hmain : Real.exp (-w) * M / s ≤ A^2 / D + 1 := by
    calc
      _ ≤ Real.exp (-w) * (A^2+s) / s := by gcongr
      _ = A^2 * (Real.exp (-w)/s) + Real.exp (-w) := by field_simp
      _ ≤ A^2 * (1/D) + 1 := add_le_add (mul_le_mul_of_nonneg_left hdec (sq_nonneg _))
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw))
      _ = _ := by ring
  have he : Real.exp t * Real.exp u * Real.exp (-s-w) =
      Real.exp (-t) * Real.exp (-u) * Real.exp (-w) := by
    simp only [← Real.exp_add]
    unfold s
    congr 1
    ring
  change C t * C u * (Real.exp (-s-w)/(4*Real.pi)/s * M) ≤ K * (f t * f u)
  calc
    _ = (16/(4*Real.pi)) * (Real.exp t * Real.exp u * Real.exp (-s-w)) *
          (1+1/Real.sqrt t) * (1+1/Real.sqrt u) * M / s := by unfold C; ring
    _ = (16/(4*Real.pi)) * (Real.exp (-w) * M / s) * (f t * f u) := by rw [he]; unfold f; ring
    _ ≤ _ := by unfold K f; gcongr

end X482
end

noncomputable section
open MeasureTheory Filter Topology COV31
namespace X482

def ww (d s : ℝ) := Real.exp (-s-d/s)/(4*Real.pi)
def pp (d : ℝ) := ∫ s, ww d s ∂μ
def qq (d : ℝ) := ∫ s, s * ww d s ∂μ
def gg (d : ℝ) := ∫ s, ww d s / s ∂μ

lemma ww_le {d s : ℝ} (hd : 0 < d) (hs : 0 < s) :
    ww d s ≤ Real.exp (-s)/(4*Real.pi) := by
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (sub_le_self _ (by positivity))) (by positivity)

lemma ww_int {d : ℝ} (hd : 0 < d) :
    Integrable (ww d) μ ∧ Integrable (fun s => s * ww d s) μ := by
  have ex : Integrable (fun s : ℝ => Real.exp (-s)) μ := integrableOn_exp_neg_Ioi 0
  have se : Integrable (fun s : ℝ => s * Real.exp (-s)) μ := by
    simpa [μ, IntegrableOn] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 1) (b := 1) (p := 1) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · refine (ex.div_const (4*Real.pi)).mono' (by apply Measurable.aestronglyMeasurable; unfold ww; fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (show 0 ≤ ww d s by unfold ww; positivity)]
    exact ww_le hd hs
  · refine (se.div_const (4*Real.pi)).mono' (by apply Measurable.aestronglyMeasurable; unfold ww; fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    change 0 < s at hs
    rw [Real.norm_of_nonneg (by unfold ww; positivity), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (ww_le hd hs) hs.le

lemma pp_diff {d : ℝ} (hd : 0 < d) :
    Integrable (fun s => ww d s / s) μ ∧ HasDerivAt pp (-gg d) d := by
  have he : Integrable (fun s => Real.exp (-s)/(4*Real.pi)/(d/2)) μ :=
    ((show Integrable (fun s : ℝ => Real.exp (-s)) μ from
      integrableOn_exp_neg_Ioi 0).div_const _).div_const _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=ww) (F':=fun z s => -(ww z s / s)) (μ:=μ)
    (Ioi_mem_nhds (show d/2 < d by linarith))
    (.of_forall fun _ => by apply Measurable.aestronglyMeasurable; unfold ww; fun_prop) (ww_int hd).1
    (by apply Measurable.aestronglyMeasurable; unfold ww; fun_prop) ?_ he ?_
  · refine ⟨by simpa using h.1.neg, ?_⟩
    have hh := h.2
    rw [integral_neg] at hh
    exact hh
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    intro z hz
    change d/2 < z at hz
    change 0 < s at hs
    rw [norm_neg, Real.norm_of_nonneg (by unfold ww; positivity)]
    unfold ww
    have hl : d / 2 / s ≤ Real.exp (z/s) :=
      (div_le_div_of_nonneg_right hz.le hs.le).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    rw [Real.exp_sub]
    have hp := Real.pi_pos
    field_simp at hl ⊢
    linarith
  · filter_upwards with s
    intro z _
    convert! (((hasDerivAt_id' z).div_const s).const_sub (-s)).exp.div_const (4*Real.pi)
      using 1
    unfold ww
    ring

lemma qq_diff {d : ℝ} (hd : 0 < d) : HasDerivAt qq (-pp d) d := by
  have he : Integrable (fun s => Real.exp (-s)/(4*Real.pi)) μ :=
    (show Integrable (fun s : ℝ => Real.exp (-s)) μ from integrableOn_exp_neg_Ioi 0).div_const _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun z s => s * ww z s) (F':=fun z s => -ww z s) (μ:=μ)
    (Ioi_mem_nhds hd)
    (.of_forall fun _ => by apply Measurable.aestronglyMeasurable; unfold ww; fun_prop) (ww_int hd).2
    (by apply Measurable.aestronglyMeasurable; unfold ww; fun_prop) ?_ he ?_
  · have hh := h.2
    rw [integral_neg] at hh
    exact hh
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    intro z hz
    rw [norm_neg, Real.norm_of_nonneg (by unfold ww; positivity)]
    exact ww_le hz hs
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    intro z _
    change 0 < s at hs
    convert! ((((hasDerivAt_id' z).div_const s).const_sub (-s)).exp.div_const
      (4*Real.pi)).const_mul s using 1
    unfold ww
    field_simp

lemma qq_eq {d : ℝ} (hd : 0 < d) : qq d = pp d + d*gg d := by
  have hb (s : ℝ) (hs : 0 ≤ s) : ‖s*ww d s‖ ≤ s*Real.exp (-s)/(4*Real.pi) := by
    obtain rfl | hs' := hs.eq_or_lt
    · simp
    rw [Real.norm_of_nonneg (by unfold ww; positivity), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (ww_le hd hs') hs
  have h0 : ContinuousWithinAt (fun s => s*ww d s) (Set.Ici 0) 0 := by
    show Tendsto _ _ _
    simp only [zero_mul]
    apply squeeze_zero_norm' (a:=fun s => s*Real.exp (-s)/(4*Real.pi))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hb s hs
    · have hc : Continuous (fun s : ℝ => s*Real.exp (-s)/(4*Real.pi)) := by fun_prop
      simpa [ContinuousWithinAt] using hc.continuousWithinAt (x:=0) (s:=Set.Ici 0)
  have hinf : Tendsto (fun s => s*ww d s) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun s => s*Real.exp (-s)/(4*Real.pi))
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
      exact hb s hs
    · simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).div_const (4*Real.pi)
  have hdiff (s : ℝ) (hs : s ∈ Set.Ioi (0:ℝ)) :
      HasDerivAt (fun t => t * ww d t) (ww d s - s*ww d s + d*(ww d s/s)) s := by
    change 0 < s at hs
    have hh := (hasDerivAt_id' s).mul (((hasDerivAt_id' s).neg.sub
      ((hasDerivAt_const s d).div (hasDerivAt_id' s) hs.ne')).exp.div_const (4*Real.pi))
    convert! hh using 1
    simp only [ww, Pi.sub_apply, Pi.neg_apply, Pi.div_apply]
    field_simp
    ring
  obtain ⟨i,j⟩ := ww_int hd
  have g := (pp_diff hd).1
  have he := integral_Ioi_of_hasDerivAt_of_tendsto h0 hdiff ((i.sub j).add (g.const_mul d)) hinf
  change (∫ s, ww d s - s*ww d s + d*(ww d s/s) ∂μ) = 0 - 0*ww d 0 at he
  have ij : Integrable (fun s => ww d s - s*ww d s) μ := i.sub j
  rw [integral_add ij (g.const_mul d), integral_sub i j, integral_const_mul] at he
  unfold qq pp gg
  linarith

lemma gg_diff {d : ℝ} (hd : 0 < d) : HasDerivAt gg (-(pp d / d)) d := by
  have h := ((qq_diff hd).sub (pp_diff hd).2).div (hasDerivAt_id' d) hd.ne'
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.sub_apply, qq_eq hd]
    field_simp
    ring
  · filter_upwards [Ioi_mem_nhds hd] with z hz
    change 0 < z at hz
    change gg z = (qq z-pp z)/z
    rw [qq_eq hz, add_sub_cancel_left, mul_div_cancel_left₀ _ hz.ne']

def rad (x u v : ℝ) := (x^2+(u-v)^2)/4
def sl (u v : ℝ) := (u^2+u*v+v^2)/3
def mm (l d : ℝ) := l * pp d + qq d / 3
def hh (l d : ℝ) := l * gg d + pp d / 3
def kk (l d : ℝ) := l * (pp d / d) + gg d / 3

lemma mm_diff {d l : ℝ → ℝ} {t D L : ℝ} (hd : HasDerivAt d D t)
    (hl : HasDerivAt l L t) (h : 0 < d t) :
    HasDerivAt (fun s => mm (l s) (d s)) (L * pp (d t) - D * hh (l t) (d t)) t := by
  have h1 := hl.mul ((pp_diff h).2.comp t hd)
  have h2 := ((qq_diff h).comp t hd).div_const 3
  exact (h1.add h2).congr_deriv (by simp only [Function.comp_apply, hh]; ring)

lemma hh_diff {d l : ℝ → ℝ} {t D L : ℝ} (hd : HasDerivAt d D t)
    (hl : HasDerivAt l L t) (h : 0 < d t) :
    HasDerivAt (fun s => hh (l s) (d s)) (L * gg (d t) - D * kk (l t) (d t)) t := by
  have h1 := hl.mul ((gg_diff h).comp t hd)
  have h2 := ((pp_diff h).2.comp t hd).div_const 3
  exact (h1.add h2).congr_deriv (by simp only [Function.comp_apply, kk]; ring)

lemma rad_diff {x u v : ℝ → ℝ} {t X U V : ℝ} (hx : HasDerivAt x X t)
    (hu : HasDerivAt u U t) (hv : HasDerivAt v V t) :
    HasDerivAt (fun s => rad (x s) (u s) (v s))
      ((x t*X + (u t-v t)*(U-V))/2) t := by
  exact (((hx.pow 2).add ((hu.sub hv).pow 2)).div_const 4).congr_deriv
    (by simp only [Pi.sub_apply]; norm_num; ring)

lemma sl_diff {u v : ℝ → ℝ} {t U V : ℝ}
    (hu : HasDerivAt u U t) (hv : HasDerivAt v V t) :
    HasDerivAt (fun s => sl (u s) (v s))
      (((2*u t+v t)*U + (u t+2*v t)*V)/3) t := by
  exact ((((hu.pow 2).add (hu.mul hv)).add (hv.pow 2)).div_const 3).congr_deriv
    (by norm_num; ring)

def gx (x u v : ℝ) := -(x/2) * hh (sl u v) (rad x u v)
def gu (x u v : ℝ) := (2*u+v)/3 * pp (rad x u v) -
  (u-v)/2 * hh (sl u v) (rad x u v)
def hxx (x u v : ℝ) := -(hh (sl u v) (rad x u v))/2 +
  x^2/4 * kk (sl u v) (rad x u v)
def huv (x u v : ℝ) := pp (rad x u v)/3 + (u-v)^2/6 * gg (rad x u v) +
  hh (sl u v) (rad x u v)/2 - (u-v)^2/4 * kk (sl u v) (rad x u v)

lemma gx_diff {x : ℝ → ℝ} {t X : ℝ} (u v : ℝ) (hx : HasDerivAt x X t)
    (h : 0 < rad (x t) u v) :
    HasDerivAt (fun s => gx (x s) u v) (X*hxx (x t) u v) t := by
  have hd := rad_diff hx (hasDerivAt_const t u) (hasDerivAt_const t v)
  have he := hh_diff hd (hasDerivAt_const t (sl u v)) h
  exact ((hx.div_const 2).neg.mul he).congr_deriv (by
    simp only [Pi.neg_apply, hxx]
    ring)

lemma gu_diff {v : ℝ → ℝ} {t : ℝ} (x u : ℝ) (hv : HasDerivAt v 1 t)
    (h : 0 < rad x u (v t)) :
    HasDerivAt (fun s => gu x u (v s)) (huv x u (v t)) t := by
  have hd := rad_diff (hasDerivAt_const t x) (hasDerivAt_const t u) hv
  have he := hh_diff hd (sl_diff (hasDerivAt_const t u) hv) h
  have h1 := ((hv.const_add (2*u)).div_const 3).mul ((pp_diff h).2.comp t hd)
  have h2 := ((hv.const_sub u).div_const 2).mul he
  exact (h1.sub h2).congr_deriv (by
    simp only [Function.comp_apply, huv]
    ring)

lemma rad_eq (a b : ℂ) :
    rad (a.re-b.re) a.im b.im = ‖a-b‖^2/4 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  unfold rad
  ring

lemma rad_pos {a b : ℂ} (h : a ≠ b) : 0 < rad (a.re-b.re) a.im b.im := by
  rw [rad_eq]
  have he := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  positivity

lemma data_eq (a b : ℂ) (h : a ≠ b) :
    P a b = pp (rad (a.re-b.re) a.im b.im) ∧
    M a b = mm (sl a.im b.im) (rad (a.re-b.re) a.im b.im) ∧
    green (a-b) = gg (rad (a.re-b.re) a.im b.im) := by
  have h1 : P a b = ∫ s, W a b s ∂μ :=
    (Conjectures.EdgePublic.GeoCurvatureOverlapMoments a b h).1
  have h2 : M a b = sl a.im b.im * P a b + (∫ s, s * W a b s ∂μ)/3 :=
    (Conjectures.EdgePublic.GeoCurvatureOverlapMoments a b h).2
  have hw : W a b = ww (‖a-b‖^2/4) := by
    funext s
    unfold ww W
    rw [div_div]
  rw [rad_eq, h2, h1, hw]
  refine ⟨rfl, rfl, ?_⟩
  unfold green gg
  apply integral_congr_ae
  filter_upwards with s
  unfold ww R
  rw [div_div, div_div]

lemma x_deriv (a b : ℂ) (t : ℝ) (h : a+(t:ℂ) ≠ b) :
    deriv (fun s : ℝ => M (a+(s:ℂ)) b) t = gx (a.re+t-b.re) a.im b.im := by
  have hd := rad_diff (((hasDerivAt_id' t).const_add a.re).sub_const b.re)
    (hasDerivAt_const t a.im) (hasDerivAt_const t b.im)
  have hh : 0 < rad (a.re+t-b.re) a.im b.im := by simpa using rad_pos h
  have hm := mm_diff hd (hasDerivAt_const t (sl a.im b.im)) hh
  refine HasDerivAt.deriv ((hm.congr_deriv ?_).congr_of_eventuallyEq ?_)
  · simp only [gx]
    ring
  · have ht : ContinuousAt (fun s : ℝ => a+(s:ℂ)) t := by fun_prop
    filter_upwards [ht.eventually_ne h] with s hs
    simpa using (data_eq (a+s) b hs).2.1

lemma u_deriv (a b : ℂ) (h : a ≠ b) :
    deriv (fun s : ℝ => M (a+Complex.I*(s:ℂ)) b) 0 = gu (a.re-b.re) a.im b.im := by
  have ha := (hasDerivAt_id' (0:ℝ)).const_add a.im
  have hd := rad_diff (hasDerivAt_const (0:ℝ) (a.re-b.re)) ha (hasDerivAt_const 0 b.im)
  have hh : 0 < rad (a.re-b.re) (a.im+0) b.im := by simpa using rad_pos h
  have hm := mm_diff hd (sl_diff ha (hasDerivAt_const 0 b.im)) hh
  refine HasDerivAt.deriv ((hm.congr_deriv ?_).congr_of_eventuallyEq ?_)
  · simp only [gu, add_zero]
    ring
  · have ht : ContinuousAt (fun s : ℝ => a+Complex.I*(s:ℂ)) 0 := by fun_prop
    filter_upwards [ht.eventually_ne (show a+Complex.I*((0:ℝ):ℂ) ≠ b by simpa)] with s hs
    simpa [Complex.mul_re, Complex.mul_im] using (data_eq (a+Complex.I*s) b hs).2.1

lemma sec_deriv (a b : ℂ) (h : a ≠ b) :
    deriv (deriv (fun t : ℝ => M (a+(t:ℂ)) b)) 0 = hxx (a.re-b.re) a.im b.im := by
  have hx := ((hasDerivAt_id' (0:ℝ)).const_add a.re).sub_const b.re
  have hd : 0 < rad (a.re+0-b.re) a.im b.im := by simpa using rad_pos h
  have he := gx_diff a.im b.im hx hd
  refine HasDerivAt.deriv ((he.congr_deriv ?_).congr_of_eventuallyEq ?_)
  · simp
  · have ht : ContinuousAt (fun s : ℝ => a+(s:ℂ)) 0 := by fun_prop
    filter_upwards [ht.eventually_ne (show a+((0:ℝ):ℂ) ≠ b by simpa)] with s hs
    exact x_deriv a b s hs

lemma mix_x (a b : ℂ) (h : a ≠ b) :
    mix false a b = -hxx (a.re-b.re) a.im b.im := by
  have hx := ((hasDerivAt_id' (0:ℝ)).const_add b.re).const_sub a.re
  have hd : 0 < rad (a.re-(b.re+0)) a.im b.im := by simpa using rad_pos h
  have he := gx_diff a.im b.im hx hd
  change deriv (fun s : ℝ => deriv (fun t : ℝ => M (a+t) (b+s)) 0) 0 = _
  refine HasDerivAt.deriv ((he.congr_deriv ?_).congr_of_eventuallyEq ?_)
  · simp
  · have ht : ContinuousAt (fun s : ℝ => b+(s:ℂ)) 0 := by fun_prop
    filter_upwards [ht.eventually_ne (show b+((0:ℝ):ℂ) ≠ a by simpa using h.symm)] with s hs
    simpa using x_deriv a (b+s) 0 (by simpa using hs.symm)

lemma mix_y (a b : ℂ) (h : a ≠ b) :
    mix true a b = huv (a.re-b.re) a.im b.im := by
  have hv := (hasDerivAt_id' (0:ℝ)).const_add b.im
  have hd : 0 < rad (a.re-b.re) a.im (b.im+0) := by simpa using rad_pos h
  have he := gu_diff (a.re-b.re) a.im hv hd
  change deriv (fun s : ℝ => deriv (fun t : ℝ => M (a+Complex.I*t) (b+Complex.I*s)) 0) 0 = _
  refine HasDerivAt.deriv ((he.congr_deriv ?_).congr_of_eventuallyEq ?_)
  · simp
  · have ht : ContinuousAt (fun s : ℝ => b+Complex.I*(s:ℂ)) 0 := by fun_prop
    filter_upwards [ht.eventually_ne
      (show b+Complex.I*((0:ℝ):ℂ) ≠ a by simpa using h.symm)] with s hs
    simpa [Complex.mul_re, Complex.mul_im] using u_deriv a (b+Complex.I*s) hs.symm

lemma pde_alg (x u v : ℝ) (h : 0 < rad x u v) :
    mm (sl u v) (rad x u v) + huv x u v - (-hxx x u v) =
    pp (rad x u v) + (u^2+v^2)/2 * gg (rad x u v) + 2*hxx x u v := by
  unfold mm huv hxx kk hh
  rw [qq_eq h]
  generalize hd : rad x u v = d at *
  generalize pp d = p
  generalize gg d = g
  field_simp
  subst d
  unfold sl rad
  ring

theorem pde (a b : ℂ) (h : a ≠ b) :
    M a b + mix true a b - mix false a b =
      P a b + (a.im^2+b.im^2)/2*green (a-b) +
        2*deriv (deriv (fun t : ℝ => M (a+(t:ℂ)) b)) 0 := by
  obtain ⟨hp,hm,hg⟩ := data_eq a b h
  rw [hp, hm, hg, mix_y a b h, mix_x a b h, sec_deriv a b h]
  exact pde_alg _ _ _ (rad_pos h)

end X482
end

noncomputable section
open MeasureTheory Filter Topology COV31
namespace X482

def xnKk (e f : Bool) (t : ℝ) (z : ℂ) := if f then D e t z else R t z

def jn (e f g : Bool) (a b : ℂ) (p : ℝ × ℝ) (z : ℂ) :=
  z.im^2 * xnKk e f p.1 (z-a) * xnKk e g p.2 (z-b)

def xnSl (e f g : Bool) (a b : ℂ) (p : ℝ × ℝ) :=
  ∫ z, jn e f g a b p z

def obj (e f g : Bool) (a b : ℂ) (z : ℂ) :=
  z.im^2 * (∫ t, xnKk e f t (z-a) ∂μ) * (∫ t, xnKk e g t (z-b) ∂μ)

def ov (e f g : Bool) (a b : ℂ) := ∫ z, obj e f g a b z

theorem aeTwo : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), 0 < p.1 ∧ 0 < p.2 := by
  unfold μ
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

theorem jn_meas (e f g : Bool) (a b : ℂ) :
    Measurable (Function.uncurry (jn e f g a b)) := by
  change Measurable (fun s : (ℝ × ℝ) × ℂ => jn e f g a b s.1 s.2)
  unfold jn xnKk D coord R
  fun_prop

theorem jn_fixed_meas (e f g : Bool) (a b : ℂ) (p : ℝ × ℝ) :
    Measurable (jn e f g a b p) := by
  unfold jn xnKk D coord R
  fun_prop

theorem xnKk_le (e f : Bool) (t : ℝ) (ht : 0 < t) (z : ℂ) :
    ‖xnKk e f t z‖ ≤ C t * R (2*t) z := by
  obtain ⟨h₁,h₂⟩ := heatLe e t ht z
  cases f
  · exact h₁
  · exact h₂

theorem jn_bound (e f g : Bool) (a b : ℂ) (p : ℝ × ℝ)
    (hp : 0 < p.1 ∧ 0 < p.2) :
    Integrable (jn e f g a b p) ∧
      (∫ z, ‖jn e f g a b p z‖) ≤ C p.1 * C p.2 * value true a b (2*p.1) (2*p.2) := by
  obtain ⟨hi,he⟩ := COV31.conv COV31.moments true a b (2*p.1) (2*p.2)
    (by linarith [hp.1]) (by linarith [hp.2])
  have hb (z : ℂ) : ‖jn e f g a b p z‖ ≤
      C p.1 * C p.2 * joint true a b (2*p.1) (2*p.2) z := by
    rw [jn,norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg z.im)]
    have ha := xnKk_le e f _ hp.1 (z-a)
    have hb := xnKk_le e g _ hp.2 (z-b)
    apply (mul_le_mul (mul_le_mul_of_nonneg_left ha (sq_nonneg z.im)) hb (norm_nonneg _)
      (mul_nonneg (sq_nonneg _) ((norm_nonneg _).trans ha))).trans
    simp only [joint,weight,ite_true]
    exact le_of_eq (by ring)
  have hi' := hi.const_mul (C p.1 * C p.2)
  have hy := hi'.mono' (jn_fixed_meas e f g a b p).aestronglyMeasurable
    (Eventually.of_forall hb)
  refine ⟨hy,(integral_mono hy.norm hi' hb).trans_eq ?_⟩
  rw [integral_const_mul,he]

theorem step_zero (e : Bool) : step e 0 = 0 := by
  cases e <;> simp [step]

theorem step_norm (e : Bool) (x : ℝ) : ‖step e x‖ = ‖x‖ := by
  cases e <;> simp [step]

theorem xnSl_bound (e f g : Bool) (a b : ℂ) (p : ℝ × ℝ)
    (hp : 0 < p.1 ∧ 0 < p.2) :
    ‖xnSl e f g a b p‖ ≤ C p.1 * C p.2 * value true a b (2*p.1) (2*p.2) :=
  (norm_integral_le_integral_norm _).trans (jn_bound e f g a b p hp).2

theorem xnSl_meas (e f g : Bool) (a b : ℂ) : StronglyMeasurable (xnSl e f g a b) :=
  (jn_meas e f g a b).stronglyMeasurable.integral_prod_right'

theorem r_weighted (u : ℝ) (hu : 0 < u) (b : ℂ) :
    Integrable (fun z : ℂ => z.im^2 * R u (z-b)) := by
  have h := (COV31.moments true u hu b).1.const_mul (Real.exp (-u))
  apply h.congr
  filter_upwards with z
  simp only [weight,ite_true,gauss,R,sub_eq_add_neg,Real.exp_add]
  rw [show -(1/(4*u))*‖z + -b‖^2 = -(‖z + -b‖^2/(4*u)) by ring]
  ring

theorem xnSl_diff (e g : Bool) (a b : ℂ) (p : ℝ × ℝ)
    (hp : 0 < p.1 ∧ 0 < p.2) (x : ℝ) :
    HasDerivAt (fun y : ℝ => xnSl e false g (a+step e y) b p)
      (xnSl e true g (a+step e x) b p) x := by
  let t := p.1
  let u := p.2
  have ht : 0 < t := hp.1
  have hu : 0 < u := hp.2
  let B := C t * (Real.exp (-(2*t))/(4*Real.pi*(2*t)))
  let A := fun z : ℂ => (B * C u) * (z.im^2 * R (2*u) (z-b))
  have hi : Integrable A :=
    (r_weighted (2*u) (by positivity) b).const_mul _
  let F := fun (f : Bool) (y : ℝ) (z : ℂ) => jn e f g (a+step e y) b p z
  have hm (f : Bool) (y : ℝ) : AEStronglyMeasurable (F f y) volume :=
    (jn_fixed_meas e f g (a+step e y) b p).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F false) (F' := F true) (s := Set.univ) (x₀ := x) univ_mem
    (Eventually.of_forall (hm false)) (jn_bound e false g _ b _ hp).1 (hm true x) ?_ hi ?_).2
  · filter_upwards with z
    intro y _
    have ha : ‖D e t (z-(a+step e y))‖ ≤ B := by
      refine (heatLe e _ ht _).2.trans ?_
      unfold B
      apply mul_le_mul_of_nonneg_left _ (by unfold C; positivity)
      unfold R
      gcongr
      exact sub_le_self _ (by positivity)
    have hb := xnKk_le e g u hu (z-b)
    change ‖z.im^2 * D e t (z-(a+step e y)) * xnKk e g u (z-b)‖ ≤ A z
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg z.im)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left ha (sq_nonneg z.im)) hb (norm_nonneg _)
      (mul_nonneg (sq_nonneg _) ((norm_nonneg _).trans ha))).trans
    exact le_of_eq (by unfold A; ring)
  · filter_upwards with z
    intro y _
    exact ((heatDer e _ ht z a y).const_mul (z.im^2)).mul_const (xnKk e g u (z-b))

theorem tripleInt (e f g : Bool) (a b : ℂ) (h : a ≠ b) :
    Integrable (Function.uncurry (jn e f g a b)) ((μ.prod μ).prod volume) := by
  obtain ⟨B,hB,δ,hδ,hbound⟩ := major a b h
  have hab := hbound a b (by simpa using hδ) (by simpa using hδ)
  have H := (jn_meas e f g a b).aestronglyMeasurable (μ := (μ.prod μ).prod volume)
  refine (integrable_prod_iff H).mpr ⟨?_, hB.mono' H.norm.integral_prod_right' ?_⟩
  · filter_upwards [aeTwo] with p hp
    exact (jn_bound e f g a b p hp).1
  · filter_upwards [aeTwo] with p hp
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (jn_bound e f g a b p hp).2.trans (hab p.1 p.2 hp.1 hp.2)

theorem evalObj (e f g : Bool) (a b z : ℂ) :
    (∫ p, jn e f g a b p z ∂(μ.prod μ)) = obj e f g a b z := by
  dsimp only [jn,obj]
  rw [integral_prod_mul (fun t => z.im^2 * xnKk e f t (z-a)) (fun u => xnKk e g u (z-b)),
    integral_const_mul]

theorem objInt (e f g : Bool) (a b : ℂ) (h : a ≠ b) :
    Integrable (obj e f g a b) := by
  apply (tripleInt e f g a b h).integral_prod_right.congr
  exact Eventually.of_forall (evalObj e f g a b)

theorem evalOv (e f g : Bool) (a b : ℂ) (h : a ≠ b) :
    ov e f g a b = ∫ p, xnSl e f g a b p ∂(μ.prod μ) := by
  have hi := tripleInt e f g a b h
  have he := integral_prod_symm _ hi
  rw [integral_prod _ hi] at he
  exact (integral_congr_ae (Eventually.of_forall (fun z => (evalObj e f g a b z).symm))).trans he.symm

theorem ov_diff (e g : Bool) (a b : ℂ) (h : a ≠ b) :
    HasDerivAt (fun x : ℝ => ov e false g (a+step e x) b) (ov e true g a b) 0 := by
  obtain ⟨B,hB,δ,hδ,hbound⟩ := major a b h
  let F := fun f x => xnSl e f g (a+step e x) b
  have hz (f : Bool) : F f 0 = xnSl e f g a b := by
    dsimp only [F]
    rw [step_zero, add_zero]
  have hint : Integrable (F false 0) (μ.prod μ) := by
    rw [hz]
    exact (tripleInt e false g a b h).integral_prod_left
  have der : HasDerivAt (fun x => ∫ p, F false x p ∂(μ.prod μ))
      (∫ p, F true 0 p ∂(μ.prod μ)) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F false) (F' := F true) (Metric.ball_mem_nhds (0:ℝ) hδ)
      (Eventually.of_forall fun x => (xnSl_meas _ _ _ _ _).aestronglyMeasurable)
      hint (xnSl_meas _ _ _ _ _).aestronglyMeasurable ?_ hB ?_).2
    · filter_upwards [aeTwo] with p hp
      intro x hx
      apply (xnSl_bound e true g (a+step e x) b p hp).trans
      apply hbound _ _ _ _ _ _ hp.1 hp.2
      · simpa only [add_sub_cancel_left,step_norm] using
          (show ‖x‖ < δ by simpa [Metric.mem_ball] using hx)
      · simpa using hδ
    · filter_upwards [aeTwo] with p hp
      intro x _
      exact xnSl_diff e g a b p hp x
  rw [hz,← evalOv e true g a b h] at der
  apply der.congr_of_eventuallyEq
  have hc : ContinuousAt (fun x => a + step e x) (0:ℝ) := by
    cases e <;> simp only [step,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
  filter_upwards [hc.eventually_ne (y := b) (by simpa [step_zero] using h)] with x hx
  exact evalOv e false g _ b hx

end X482
end

noncomputable section
open MeasureTheory Filter Topology COV31
namespace X482

theorem closeStress
    (hi : ∀ (e f g : Bool) (a b : ℂ), a ≠ b → Integrable (obj e f g a b))
    (hd : ∀ (e g : Bool) (a b : ℂ), a ≠ b →
      HasDerivAt (fun x : ℝ => ov e false g (a+step e x) b) (ov e true g a b) 0)
    (hp : ∀ (a b : ℂ), a ≠ b →
      M a b + mix true a b - mix false a b = P a b + (a.im^2+b.im^2)/2*green (a-b) +
        2*deriv (deriv (fun t : ℝ => M (a+(t:ℂ)) b)) 0) : (by
  classical
  exact (let G := fun z : ℂ => ∫ t in Set.Ioi (0:ℝ), Real.exp (-t-‖z‖^2/(4*t))/(4*Real.pi*t)
let P := fun a b : ℂ => ∫ z : ℂ, G (z-a)*G (z-b)
let I := fun a b : ℂ => ∫ z : ℂ, z.im^2*G (z-a)*G (z-b)

let dx := fun z : ℂ => deriv (fun t : ℝ => G (z+(t:ℂ))) 0
let dy := fun z : ℂ => deriv (fun t : ℝ => G (z+Complex.I*(t:ℂ))) 0
∀ a b : ℂ, a ≠ b →
 let J := fun t : ℝ => I (a+(t:ℂ)) b
 (∫ z : ℂ, z.im^2*(G (z-a)*G (z-b)+dy (z-a)*dy (z-b)-dx (z-a)*dx (z-b))) =
 P a b+(a.im^2+b.im^2)/2*G (a-b)+2*deriv (deriv J) 0)) := by
  intro G P₀ I dx dy a b hab J
  have sym (e f g : Bool) (v w : ℂ) : ov e f g v w = ov e g f w v := by
    unfold ov
    apply integral_congr_ae
    filter_upwards with z
    unfold obj
    ring
  have hm (e : Bool) : mix e a b = ov e true true a b := by
    have hc : ContinuousAt (fun y : ℝ => b + step e y) 0 := by
      cases e <;> simp [step] <;> fun_prop
    have hn : ∀ᶠ y in 𝓝 (0:ℝ), b + step e y ≠ a :=
      hc.eventually_ne (by simpa [step] using hab.symm)
    have he : (fun y : ℝ => deriv (fun x : ℝ => M (a+step e x) (b+step e y)) 0) =ᶠ[𝓝 0]
        (fun y => ov e false true (b+step e y) a) := by
      filter_upwards [hn] with y hy
      exact (hd e false a (b+step e y) hy.symm).deriv.trans (sym e true false a _)
    exact he.deriv_eq.trans ((hd e true b a hab.symm).deriv.trans (sym e true true b a))
  let dg := fun (e : Bool) (z : ℂ) => deriv (fun r : ℝ => green (z+step e r)) 0
  refine Eq.trans ?_ (hp a b hab)
  change (∫ z : ℂ, z.im^2 * (green (z-a)*green (z-b) + dg true (z-a)*dg true (z-b) -
    dg false (z-a)*dg false (z-b))) = M a b + mix true a b - mix false a b
  rw [hm true, hm false]
  change _ = (∫ z, obj false false false a b z) + (∫ z, obj true true true a b z) -
    (∫ z, obj false true true a b z)
  have hadd : Integrable (fun z => obj false false false a b z + obj true true true a b z) :=
    (hi false false false a b hab).add (hi true true true a b hab)
  rw [← integral_add (hi false false false a b hab) (hi true true true a b hab),
    ← integral_sub hadd
      (hi false true true a b hab)]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne volume a, Measure.ae_ne volume b] with z hza hzb
  simp only [dg, derivGreen _ _ (sub_ne_zero.mpr hza), derivGreen _ _ (sub_ne_zero.mpr hzb)]
  change _ = z.im^2 * green (z-a)*green (z-b) + z.im^2 * DD true (z-a)*DD true (z-b) -
    z.im^2 * DD false (z-a)*DD false (z-b)
  ring

end X482
end


theorem Conjectures.EdgePublic.GeoWeightedCrossStress : (by
  classical
  exact (let G := fun z : ℂ => ∫ t in Set.Ioi (0:ℝ), Real.exp (-t-‖z‖^2/(4*t))/(4*Real.pi*t)
let P := fun a b : ℂ => ∫ z : ℂ, G (z-a)*G (z-b)
let I := fun a b : ℂ => ∫ z : ℂ, z.im^2*G (z-a)*G (z-b)

let dx := fun z : ℂ => deriv (fun t : ℝ => G (z+(t:ℂ))) 0
let dy := fun z : ℂ => deriv (fun t : ℝ => G (z+Complex.I*(t:ℂ))) 0
∀ a b : ℂ, a ≠ b →
 let J := fun t : ℝ => I (a+(t:ℂ)) b
 (∫ z : ℂ, z.im^2*(G (z-a)*G (z-b)+dy (z-a)*dy (z-b)-dx (z-a)*dx (z-b))) =
 P a b+(a.im^2+b.im^2)/2*G (a-b)+2*deriv (deriv J) 0)) := by

  exact X482.closeStress X482.objInt X482.ov_diff X482.pde
