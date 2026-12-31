import Mathlib

section
open scoped Classical
noncomputable section
namespace W3A

def X (u : ℂ → ℂ) (z : ℂ) :=
  -Complex.I*deriv (fun t : ℝ => u (z+(t:ℂ))) 0 + (Real.pi*z.im:ℝ)*u z

def Y (u : ℂ → ℂ) (z : ℂ) :=
  -Complex.I*deriv (fun t : ℝ => u (z+Complex.I*(t:ℂ))) 0 - (Real.pi*z.re:ℝ)*u z

def lap (v : ℂ → ℝ) (z : ℂ) :=
  lineDeriv ℝ (fun x => lineDeriv ℝ v x 1) z 1 +
  lineDeriv ℝ (fun x => lineDeriv ℝ v x Complex.I) z Complex.I

def rot (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)

def avg (v : ℂ → ℝ) (z : ℂ) : ℝ :=
  (∫ t in (0:ℝ)..2*Real.pi, v (rot t * z)) / (2*Real.pi)

end W3A
end
end

section
noncomputable section
namespace W3A

lemma norm_rot (t : ℝ) : ‖rot t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma line_mul (v : ℂ → ℝ) (r z a : ℂ) :
    lineDeriv ℝ (fun x => v (r*x)) z a = lineDeriv ℝ v (r*z) (r*a) := by
  simp only [lineDeriv, mul_add, mul_smul_comm]

lemma line_twice (v : ℂ → ℝ) (hv : ContDiff ℝ 2 v) (z a : ℂ) :
    lineDeriv ℝ (fun x => lineDeriv ℝ v x a) z a =
      fderiv ℝ (fderiv ℝ v) z a a := by
  have he (x : ℂ) : lineDeriv ℝ v x a = fderiv ℝ v x a :=
    (hv.differentiable (by norm_num) x).lineDeriv_eq_fderiv
  simp only [he]
  have hs : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have h := ((hs.differentiable one_ne_zero z).hasFDerivAt.clm_apply
    (hasFDerivAt_const a z)).hasLineDerivAt a
  simpa using h.lineDeriv

private lemma two_axes (b : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (r : ℂ) (hr : ‖r‖ = 1) :
    b r r + b (r*Complex.I) (r*Complex.I) = b 1 1 + b Complex.I Complex.I := by
  have e₁ : r = r.re • (1 : ℂ) + r.im • Complex.I := by
    simp [Complex.real_smul,Complex.re_add_im]
  have e₂ : r*Complex.I = (-r.im) • (1 : ℂ) + r.re • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have h : r.re*r.re + r.im*r.im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,hr,one_pow]
  rw [e₂,show b r r = b (r.re • (1 : ℂ) + r.im • Complex.I)
    (r.re • (1 : ℂ) + r.im • Complex.I) by exact congrArg₂ (fun x y => b x y) e₁ e₁]
  simp only [map_add,map_smul,add_apply,
    smul_apply,smul_eq_mul]
  linear_combination (b 1 1 + b Complex.I Complex.I) * h

lemma lap_rot (v : ℂ → ℝ) (hv : ContDiff ℝ 2 v) (t : ℝ) (z : ℂ) :
    lap (fun x => v (rot t * x)) z = lap v (rot t * z) := by
  have chain (a : ℂ) :
      lineDeriv ℝ (fun x => lineDeriv ℝ (fun w => v (rot t*w)) x a) z a =
        fderiv ℝ (fderiv ℝ v) (rot t*z) (rot t*a) (rot t*a) := by
    simp only [line_mul]
    rw [line_mul (fun x => lineDeriv ℝ v x (rot t*a)),line_twice _ hv]
  rw [lap,lap,chain,chain,mul_one,line_twice _ hv,line_twice _ hv]
  exact two_axes _ _ (norm_rot t)

end W3A
end
end

section
open MeasureTheory
noncomputable section
namespace W3A

private lemma circle_c (z : ℂ) : Continuous (fun t : ℝ => rot t*z) := by
  unfold rot
  fun_prop

private lemma circle_d (t : ℝ) (z : ℂ) :
    HasDerivAt (fun s => rot s*z) (Complex.I*(rot t*z)) t := by
  have h := (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp.mul_const z)
  simpa only [rot, Complex.ofReal_one, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm] using h

private lemma lap_c (v : ℂ → ℝ) (hv : ContDiff ℝ 2 v) : Continuous (lap v) := by
  have hs : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have h := hs.continuous_fderiv one_ne_zero
  have ha (a : ℂ) : Continuous (fun z => lineDeriv ℝ (fun x => lineDeriv ℝ v x a) z a) := by
    simp only [line_twice v hv]
    exact (h.clm_apply continuous_const).clm_apply continuous_const
  exact (ha 1).add (ha Complex.I)

def angular (y : ℂ → ℝ) (z : ℂ) := lineDeriv ℝ y z (Complex.I*z)

private lemma angular_c (y : ℂ → ℝ) (hy : ContDiff ℝ 2 y) : Continuous (angular y) := by
  have he (z : ℂ) : angular y z = fderiv ℝ y z (Complex.I*z) :=
    (hy.differentiable (by norm_num) z).lineDeriv_eq_fderiv
  rw [show angular y = fun z => fderiv ℝ y z (Complex.I*z) from funext he]
  exact (hy.continuous_fderiv (by norm_num)).clm_apply (by fun_prop)

lemma int_angular (y : ℂ → ℝ) (hy : ContDiff ℝ 2 y) (z : ℂ) :
    (∫ t in (0:ℝ)..2*Real.pi, angular y (rot t*z)) = 0 := by
  have hd (t : ℝ) : HasDerivAt (fun s => y (rot s*z)) (angular y (rot t*z)) t := by
    have hy' := hy.differentiable (by norm_num) (rot t*z)
    rw [angular,hy'.lineDeriv_eq_fderiv]
    exact hy'.hasFDerivAt.comp_hasDerivAt t (circle_d t z)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (((angular_c y hy).comp (circle_c z)).intervalIntegrable _ _)]
  simp [rot,Complex.exp_two_pi_mul_I]

lemma avg_zero (v : ℂ → ℝ) : avg v 0 = v 0 := by
  simp [avg,intervalIntegral.integral_const,smul_eq_mul]

lemma avg_le {v : ℂ → ℝ} (hv : Continuous v) {M : ℝ} (hm : ∀ z, v z ≤ M) (z : ℂ) :
    avg v z ≤ M := by
  have hn : 0 < 2*Real.pi := by positivity
  have h := intervalIntegral.integral_mono_on (μ := volume) hn.le
    ((hv.comp (circle_c z)).intervalIntegrable _ _)
    (intervalIntegrable_const (c := M)) (fun t _ => hm (rot t*z))
  rw [avg,div_le_iff₀ hn,mul_comm M]
  simpa [intervalIntegral.integral_const,smul_eq_mul,Function.comp_def] using h


lemma avg_differential (v y : ℂ → ℝ) (hv : ContDiff ℝ 2 v) (hy : ContDiff ℝ 2 y)
    (μ c : ℝ) (h : ∀ z, -lap v z + (Real.pi^2 * ‖z‖^2 - 2*Real.pi + μ)*v z ≤
      c + 2*Real.pi * angular y z) (z : ℂ) :
    -avg (lap v) z + (Real.pi^2 * ‖z‖^2 - 2*Real.pi + μ)*avg v z ≤ c := by
  let k : ℝ := Real.pi^2 * ‖z‖^2 - 2*Real.pi + μ
  have hn : 0 < 2*Real.pi := by positivity
  have hl : IntervalIntegrable (fun t => -lap v (rot t*z)) volume 0 (2*Real.pi) :=
    ((lap_c v hv).comp (circle_c z)).neg.intervalIntegrable _ _
  have hr : IntervalIntegrable (fun t => k * v (rot t*z)) volume 0 (2*Real.pi) :=
    (continuous_const.mul (hv.continuous.comp (circle_c z))).intervalIntegrable _ _
  have ha : IntervalIntegrable (fun t => 2*Real.pi * angular y (rot t*z)) volume 0 (2*Real.pi) :=
    (continuous_const.mul ((angular_c y hy).comp (circle_c z))).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun _ => c) volume 0 (2*Real.pi) := intervalIntegrable_const
  have hi := intervalIntegral.integral_mono_on hn.le (hl.add hr) (hc.add ha) (by
    intro t _
    simpa only [k,norm_mul,norm_rot,one_mul] using h (rot t*z))
  rw [intervalIntegral.integral_add hl hr, intervalIntegral.integral_add hc ha,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, int_angular y hy, mul_zero, add_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  rw [avg,avg,← neg_div,← mul_div_assoc,← add_div,div_le_iff₀ hn,mul_comm c]
  exact hi

end W3A
end
end

section
open MeasureTheory
open scoped Topology
noncomputable section
namespace W3A

private def avInt (F : ℂ × ℝ → ℝ) (z : ℂ) : ℝ :=
  (∫ t in (0:ℝ)..2*Real.pi, F (z,t)) / (2*Real.pi)

private def avDir (F : ℂ × ℝ → ℝ) (d : ℂ) (p : ℂ × ℝ) : ℝ :=
  lineDeriv ℝ (fun z => F (z,p.2)) p.1 d

private lemma avFDeriv {F : ℂ × ℝ → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ (n + 1) F) :
    ContDiff ℝ n (fun p : ℂ × ℝ => fderiv ℝ (fun z => F (z,p.2)) p.1) := by
  apply contDiffOn_univ.1
  have h := ContDiffOn.fderiv_left (f := fun z t => F (z,t)) (n := n)
    (s := Set.univ) isOpen_univ hf.contDiffOn
  simpa only [Set.univ_prod_univ] using h

private lemma avDir_eq {F : ℂ × ℝ → ℝ} (hf : ContDiff ℝ 1 F)
    (d : ℂ) (p : ℂ × ℝ) :
    avDir F d p = (fderiv ℝ (fun z => F (z,p.2)) p.1) d := by
  have h : ContDiff ℝ 1 (fun z : ℂ => F (z,p.2)) :=
    hf.comp (contDiff_id.prodMk contDiff_const)
  exact (h.differentiable (by simp) p.1).lineDeriv_eq_fderiv

private lemma avDir_smooth {F : ℂ × ℝ → ℝ} {n : WithTop ℕ∞}
    (hf : ContDiff ℝ (n + 1) F) (d : ℂ) : ContDiff ℝ n (avDir F d) := by
  have h1 : ContDiff ℝ 1 F := hf.of_le (by exact le_add_self)
  rw [show avDir F d = _ from funext (avDir_eq h1 d)]
  exact (avFDeriv hf).clm_apply contDiff_const

private lemma avInt_dir {F : ℂ × ℝ → ℝ} (hf : ContDiff ℝ 1 F) (d : ℂ) :
    (fun z => lineDeriv ℝ (avInt F) z d) = avInt (avDir F d) := by
  funext z
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (f := fun z t => F (z,t)) (x₀ := z) (μ := volume)
    (a := 0) (b := 2*Real.pi) Filter.univ_mem hf.contDiffOn
  have hi : IntervalIntegrable (fun t => fderiv ℝ (fun x => F (x,t)) z)
      volume 0 (2*Real.pi) :=
    ((avFDeriv (n := 0) hf).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have he : avInt F = ((2*Real.pi)⁻¹ : ℝ) •
      (fun x => ∫ t in (0:ℝ)..2*Real.pi, F (x,t)) := by
    funext x
    simp only [avInt, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [he, ((h.const_smul ((2*Real.pi)⁻¹)).hasLineDerivAt d).lineDeriv,
    smul_apply, smul_eq_mul, ContinuousLinearMap.intervalIntegral_apply hi]
  simp only [avInt, avDir_eq hf, div_eq_inv_mul]

private lemma avRot_smooth {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 2 (fun p : ℂ × ℝ => v (rot p.2 * p.1)) := by
  refine hv.comp (f := fun p : ℂ × ℝ => rot p.2 * p.1) ?_
  unfold rot
  have h : ContDiff ℝ 2 (fun p : ℂ × ℝ => (p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact (h.mul (contDiff_const (c := Complex.I))).cexp.mul contDiff_fst

theorem avg_smooth (v : ℂ → ℝ) (hv : ContDiff ℝ 2 v) : ContDiff ℝ 2 (avg v) := by
  exact (ContDiff.parametric_intervalIntegral (n := 2) (μ := volume)
    (a := 0) (b := 2*Real.pi) (avRot_smooth hv)).div_const _

theorem avg_lap (v : ℂ → ℝ) (hv : ContDiff ℝ 2 v) :
    lap (avg v) = avg (lap v) := by
  let F : ℂ × ℝ → ℝ := fun p => v (rot p.2 * p.1)
  have hF : ContDiff ℝ 2 F := avRot_smooth hv
  have h1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hD (d : ℂ) : ContDiff ℝ 1 (avDir F d) := avDir_smooth (n := 1) hF d
  funext z
  have hint (d : ℂ) :
      IntervalIntegrable (fun t => avDir (avDir F d) d (z,t)) volume 0 (2*Real.pi) :=
    ((avDir_smooth (n := 0) (hD d) d).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  change lap (avInt F) z = avg (lap v) z
  unfold lap
  rw [avInt_dir h1 1, avInt_dir h1 Complex.I,
    congrFun (avInt_dir (hD 1) 1) z, congrFun (avInt_dir (hD Complex.I) Complex.I) z]
  unfold avInt avg
  rw [← add_div, ← intervalIntegral.integral_add (hint 1) (hint Complex.I)]
  apply congrArg (fun r : ℝ => r/(2*Real.pi))
  apply intervalIntegral.integral_congr
  intro t _
  exact lap_rot v hv t z

end W3A
end
end

section
namespace W3A

lemma cubic (M : ℝ) (w : ℂ) (h : ‖w‖ ≤ M) :
    (3*M^2/4 - ‖w‖^2)*w.re ≤ M^3/4 := by
  have h₀ : 0 ≤ w.re + M := by
    linarith only [(abs_le.mp ((Complex.abs_re_le_norm w).trans h)).1]
  rcases le_total 0 w.re with hx | hx
  · have h₁ : w.re^2 ≤ ‖w‖^2 :=
      pow_le_pow_left₀ hx (Complex.re_le_norm w) 2
    linarith only [mul_nonneg h₀ (sq_nonneg (w.re - M/2)),
      mul_nonneg (sub_nonneg.mpr h₁) hx]
  · have h₁ : ‖w‖^2 ≤ M^2 := pow_le_pow_left₀ (norm_nonneg w) h 2
    linarith only [mul_nonneg h₀ (sq_nonneg M),
      mul_nonneg (sub_nonneg.mpr h₁) (neg_nonneg.mpr hx)]

lemma small (M ε : ℝ) (hm : 10 < M) (he : 0 < ε)
    (h : ε*(3*M^2/4-1)*M ≤ Real.exp 1 * (ε*M^3/4)) : False := by
  have hm₀ : 0 < M := by linarith
  have hexp : Real.exp 1 < 11/4 := by linarith only [Real.exp_one_lt_d9]
  have h₁ : 0 < M^2 - 16 := by nlinarith
  have h₂ := mul_lt_mul_of_pos_right hexp (show 0 < ε*M^3/4 by positivity)
  linarith only [h, h₂, mul_pos (mul_pos he hm₀) h₁]

end W3A
end

section
open Set Filter Topology
noncomputable section
namespace W3A.Comparison

private lemma second_nonpos (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hm : ∀ t, f t ≤ f 0) : deriv (deriv f) 0 ≤ 0 := by
  have hd : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1+1) f from hf).deriv'
  have hc : Continuous (deriv (deriv f)) := hd.continuous_deriv le_rfl
  have hx : IsLocalMax f 0 := Eventually.of_forall hm
  have h0 := hx.deriv_eq_zero
  by_contra! hp
  have hnh : {t | 0 < deriv (deriv f) t} ∈ 𝓝 (0:ℝ) :=
    (isOpen_lt continuous_const hc).mem_nhds hp
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hnh
  obtain ⟨x,hx,h1⟩ := exists_deriv_eq_slope f hr hf.continuous.continuousOn
    (hf.differentiable (by norm_num)).differentiableOn
  obtain ⟨y,hy,h2⟩ := exists_deriv_eq_slope (deriv f) hx.1 hd.continuous.continuousOn
    (hd.differentiable (by norm_num)).differentiableOn
  have hpos : 0 < deriv (deriv f) y := sub (show y ∈ Metric.ball (0:ℝ) r by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy.1]
    exact hy.2.trans hx.2)
  rw [h2,h0,sub_zero,sub_zero,h1,sub_zero] at hpos
  exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm _)) hr.le) hx.1.le) hpos

lemma touch (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hm : ∀ t, f t ≤ g t) (he : f 0 = g 0) :
    deriv (deriv f) 0 ≤ deriv (deriv g) 0 := by
  have hd : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1+1) f from hf).deriv'
  have hd' : ContDiff ℝ 1 (deriv g) := (show ContDiff ℝ (1+1) g from hg).deriv'
  have dif : deriv (f-g) = deriv f - deriv g := funext fun x =>
    deriv_sub (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)
  have h := second_nonpos (f-g) (hf.sub hg) (fun x => by
    simp only [Pi.sub_apply, he, sub_self]
    exact sub_nonpos.mpr (hm x))
  rw [dif, deriv_sub (hd.differentiable (by norm_num) _)
    (hd'.differentiable (by norm_num) _)] at h
  exact sub_nonpos.mp h

lemma line_second (f : ℂ → ℝ) (z d : ℂ) :
    lineDeriv ℝ (fun x => lineDeriv ℝ f x d) z d =
      deriv (deriv (fun t : ℝ => f (z+t • d))) 0 := by
  have eq : (fun t : ℝ => lineDeriv ℝ f (z+t • d) d) =
      deriv (fun t : ℝ => f (z+t • d)) := by
    ext t
    simpa only [lineDeriv, add_smul, ← add_assoc, add_zero] using
      deriv_comp_const_add (fun t : ℝ => f (z+t • d)) t 0
  exact congrArg (fun h : ℝ → ℝ => deriv h 0) eq

end W3A.Comparison
end
end

section
open Real
noncomputable section
namespace W3A.Comparison

def barrier (μ : ℝ) (z : ℂ) := 2*π*exp (1 - π*‖z‖^2/2) + μ

private def rad (a b t : ℝ) := a + 2*b*t + t^2
private def gau (a b t : ℝ) := exp (1 - π * rad a b t / 2)

private lemma drad (a b t : ℝ) : HasDerivAt (rad a b) (2*(b+t)) t := by
  unfold rad
  convert (((hasDerivAt_id' t).const_mul (2*b)).const_add a).add
    ((hasDerivAt_id' t).pow 2) using 1
  norm_num
  ring

private lemma dgau (a b t : ℝ) : HasDerivAt (gau a b) (-π*(b+t)*gau a b t) t := by
  unfold gau
  convert ((((drad a b t).const_mul π).div_const 2).const_sub 1).exp using 1
  ring

private def traceFn (μ C δ a b t : ℝ) :=
  C*(2*π*gau a b t+μ)+δ*rad a b t

private lemma traceDiff (μ C δ a b : ℝ) : ContDiff ℝ 2 (traceFn μ C δ a b) := by
  unfold traceFn gau rad
  fun_prop

private lemma traceSecond (μ C δ a b : ℝ) :
    deriv (deriv (traceFn μ C δ a b)) 0 =
    C*(2*π)*((π^2*b^2-π)*exp (1-π*a/2)) + 2*δ := by
  have h : deriv (traceFn μ C δ a b) =
      fun t => C * (2*π * (-π*(b+t)*gau a b t)) + δ*(2*(b+t)) := by
    ext t
    exact (((((dgau a b t).const_mul (2*π)).add_const μ).const_mul C).add
      ((drad a b t).const_mul δ)).deriv
  rw [h]
  have hb := (hasDerivAt_id' (0:ℝ)).const_add b
  have ht := ((hb.const_mul (-π)).mul (dgau a b 0)).const_mul (2*π)
  refine ((ht.const_mul C).add ((hb.const_mul 2).const_mul δ)).deriv.trans ?_
  simp only [gau,rad,add_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]
  ring

private lemma line_touch (v : ℂ → ℝ) (hv : ContDiff ℝ 2 v) (z d : ℂ)
    (μ C δ b : ℝ) (he : v z = C*barrier μ z+δ*‖z‖^2)
    (hb : ∀ w, v w ≤ C*barrier μ w + δ*‖w‖^2)
    (hd : ∀ t : ℝ, ‖z+t • d‖^2 = rad (‖z‖^2) b t) :
    lineDeriv ℝ (fun w => lineDeriv ℝ v w d) z d ≤
      C*(2*π)*((π^2*b^2-π)*exp (1-π*‖z‖^2/2)) + 2*δ := by
  rw [line_second, ← traceSecond μ]
  apply touch _ _ (by fun_prop) (traceDiff ..)
  · intro t
    have h := hb (z+t • d)
    unfold barrier at h
    rw [hd] at h
    exact h
  · simpa [traceFn,rad,gau,barrier] using he

lemma lap_at_touch (v : ℂ → ℝ) (hv : ContDiff ℝ 2 v) (z : ℂ)
    (μ C δ : ℝ) (he : v z = C*barrier μ z+δ*‖z‖^2)
    (hb : ∀ w, v w ≤ C*barrier μ w + δ*‖w‖^2) :
    lap v z ≤ C*(2*π)*((π^2*‖z‖^2-2*π)*exp (1-π*‖z‖^2/2)) + 4*δ := by
  have hx := line_touch v hv z 1 μ C δ z.re he hb (fun t => by
    simp [rad,Complex.sq_norm,Complex.normSq_apply]
    ring)
  have hy := line_touch v hv z Complex.I μ C δ z.im he hb (fun t => by
    simp [rad,Complex.sq_norm,Complex.normSq_apply]
    ring)
  unfold lap
  apply (add_le_add hx hy).trans_eq
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

end W3A.Comparison
end
end

section
open Real
noncomputable section
namespace W3A

open Comparison

private lemma touches (v : ℂ → ℝ) (hv : Continuous v) (hz : 0 < v 0)
    (μ δ : ℝ) (hp : 0 < μ) (hd : 0 < δ)
    (hbounded : ∃ M : ℝ, ∀ z, v z ≤ M) :
    ∃ (a : ℝ) (z : ℂ), 0 < a ∧ v z = a*barrier μ z + δ*‖z‖^2 ∧
      ∀ w, v w ≤ a*barrier μ w + δ*‖w‖^2 := by
  obtain ⟨M,hM⟩ := hbounded
  have Mp : 0 < M := hz.trans_le (hM 0)
  let r := Real.sqrt (M/δ)
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have hB (z : ℂ) : 0 < barrier μ z := by unfold barrier; positivity
  let g : ℂ → ℝ := fun z => (v z - δ*‖z‖^2)/barrier μ z
  have gc : Continuous g :=
    (hv.sub (continuous_const.mul (continuous_norm.pow 2))).div
      (show Continuous (barrier μ) by unfold barrier; fun_prop) (fun z => (hB z).ne')
  have zero : 0 < g 0 := by
    simp only [g, norm_zero, zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
    exact div_pos hz (hB 0)
  have mem : (0:ℂ) ∈ Metric.closedBall 0 r := Metric.mem_closedBall_self r0
  obtain ⟨z,_,h⟩ := (isCompact_closedBall (0:ℂ) r).exists_isMaxOn ⟨0,mem⟩ gc.continuousOn
  have ha : 0 < g z := zero.trans_le (h mem)
  refine ⟨g z,z,ha,?_,?_⟩
  · have he : v z - δ*‖z‖^2 = g z * barrier μ z := (div_eq_iff (hB z).ne').mp rfl
    exact sub_eq_iff_eq_add.mp he
  · intro w
    by_cases hm : w ∈ Metric.closedBall (0:ℂ) r
    · exact sub_le_iff_le_add.mp ((div_le_iff₀ (hB w)).mp (h hm))
    · rw [Metric.mem_closedBall,dist_zero_right,not_le] at hm
      have hsq : M/δ ≤ ‖w‖^2 :=
        (Real.sq_sqrt (div_nonneg Mp.le hd.le)).symm.le.trans
          (pow_le_pow_left₀ r0 hm.le 2)
      refine (hM w).trans ?_
      have hδ := (div_le_iff₀ hd).mp hsq
      linarith only [hδ,mul_pos ha (hB w)]

private lemma comparison_algebra (μ a δ s : ℝ) (hp : 0 < μ) (ha : 0 < a)
    (hd : 0 < δ) (hs : 0 ≤ s) :
    μ * a * (2*π+μ) - 5*δ ≤
    -(a*(2*π)*((π^2*s-2*π)*exp (1-π*s/2)) + 4*δ) +
    (π^2*s-2*π+μ)*(a*(2*π*exp (1-π*s/2) + μ) + δ*s) := by
  have hg := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1-π*s/2))
    (show 0 ≤ a*μ*(2*π) by positivity)
  have sq := mul_nonneg hd.le (sq_nonneg (π*s-1))
  have mp := mul_nonneg (mul_nonneg hd.le hp.le) hs
  linarith only [hg,sq,mp]

theorem compare_center (v : ℂ → ℝ) (μ c : ℝ) (hp : 0 < μ) (hc : 0 < c)
    (hv : ContDiff ℝ 2 v) (hbounded : ∃ M : ℝ, ∀ z, v z ≤ M)
    (hineq : ∀ z, -lap v z + (Real.pi^2 * ‖z‖^2 - 2*Real.pi + μ)*v z ≤ c) :
    μ * v 0 ≤ Real.exp 1 * c := by
  by_contra! bad
  have he := Real.exp_pos 1
  have h0 : 0 < v 0 := pos_of_mul_pos_right ((mul_pos he hc).trans bad) hp.le
  let δ := (μ*v 0-exp 1*c)/(10*exp 1)
  have hd : 0 < δ := div_pos (sub_pos.mpr bad) (by positivity)
  obtain ⟨a,z,ha,hz,hw⟩ := touches v hv.continuous h0 μ δ hp hd hbounded
  have ht := lap_at_touch v hv z μ a δ hz hw
  have alg := comparison_algebra μ a δ (‖z‖^2) hp ha hd (sq_nonneg _)
  have ia := hineq z
  rw [hz,barrier] at ia
  have hi : μ*a*(2*π+μ) ≤ c+5*δ := by linarith only [ia,ht,alg]
  have hw0 : barrier μ 0 ≤ exp 1*(2*π+μ) := by
    simp only [barrier,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)) hp.le]
  have hv0 := hw 0
  simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hv0
  have hh : μ*v 0 ≤ exp 1*(c+5*δ) := by
    calc
      _ ≤ μ*(a*(exp 1*(2*π+μ))) :=
        mul_le_mul_of_nonneg_left (hv0.trans (mul_le_mul_of_nonneg_left hw0 ha.le)) hp.le
      _ = exp 1*(μ*a*(2*π+μ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi he.le
  have e : δ*(10*exp 1) = μ*v 0-exp 1*c :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [hh,e,bad]

end W3A
end
end

section
open Complex
noncomputable section
namespace W3A

private def form (d z : ℂ) : ℝ := Real.pi * (d.re*z.im - d.im*z.re)

private def D (d : ℂ) (u : ℂ → ℂ) (z : ℂ) := lineDeriv ℝ u z d

private def cov (d : ℂ) (u : ℂ → ℂ) (z : ℂ) := -I * D d u z + (form d z : ℂ) * u z

private def gauge (a c z : ℂ) := c * Complex.exp ((form z a : ℂ) * I)

private def mag (a c : ℂ) (u : ℂ → ℂ) (z : ℂ) := gauge a c z * u (z+a)

private lemma cov_X : cov 1 = X := by
  funext u z
  simp [cov, form, D, lineDeriv, X, real_smul]

private lemma cov_Y : cov I = Y := by
  funext u z
  simp [cov, form, D, lineDeriv, Y, real_smul, mul_comm I, sub_eq_add_neg]

private lemma line {u : ℂ → ℂ} (hu : Differentiable ℝ u) (d z : ℂ) :
    HasDerivAt (fun t : ℝ => u (z + t • d)) (D d u z) 0 :=
  ((hu z).lineDifferentiableAt (v := d)).hasLineDerivAt

private lemma D_diff {u : ℂ → ℂ} (hu : ContDiff ℝ 2 u) (d : ℂ) :
    Differentiable ℝ (D d u) := by
  have eq : D d u = fun z => fderiv ℝ u z d :=
    funext fun z => (hu.differentiable (by norm_num) z).lineDeriv_eq_fderiv
  rw [eq]
  exact ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero

private lemma cov_diff {u : ℂ → ℂ} (hu : ContDiff ℝ 2 u) (d : ℂ) :
    Differentiable ℝ (cov d u) := by
  have hd := D_diff hu d
  have h := hu.differentiable (by norm_num)
  unfold cov form
  fun_prop

private lemma mag_smooth {u : ℂ → ℂ} (hu : ContDiff ℝ 2 u) (a c : ℂ) :
    ContDiff ℝ 2 (mag a c u) := by
  have hr : ContDiff ℝ 2 Complex.re := reCLM.contDiff
  have hi : ContDiff ℝ 2 Complex.im := imCLM.contDiff
  have ho : ContDiff ℝ 2 Complex.ofReal := ofRealCLM.contDiff
  unfold mag gauge form
  fun_prop

private lemma gauge_line (a c d z : ℂ) :
    HasDerivAt (fun t : ℝ => gauge a c (z+t • d))
      (gauge a c z * ((form d a : ℂ) * I)) 0 := by
  have eq (t : ℝ) : form (z+t • d) a = form z a + t * form d a := by
    simp only [form, add_re, add_im, smul_re, smul_im, smul_eq_mul]
    ring
  have h : HasDerivAt (fun t : ℝ => form z a + t * form d a) (form d a) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (form d a)).const_add (form z a))
  simp only [gauge, eq]
  simpa only [zero_mul, add_zero, mul_assoc] using
    ((h.ofReal_comp.mul_const I).cexp.const_mul c)

private lemma cov_mag {u : ℂ → ℂ} (hu : Differentiable ℝ u) (a c d : ℂ) :
    cov d (mag a c u) = mag a c (cov d u) := by
  funext z
  have ht : HasDerivAt (fun t : ℝ => u (z+t • d+a)) (D d u (z+a)) 0 := by
    simpa only [add_right_comm z a] using line hu d (z+a)
  have h : D d (mag a c u) z =
      gauge a c z * ((form d a : ℂ) * I) * u (z+a) + gauge a c z * D d u (z+a) := by
    simpa only [D, lineDeriv, mag, zero_smul, add_zero] using! ((gauge_line a c d z).mul ht).deriv
  have he : form d (z+a) = form d z + form d a := by
    simp only [form, add_im, add_re]
    ring
  unfold cov
  rw [h]
  simp only [mag, he, ofReal_add]
  ring_nf
  simp [I_sq]

private lemma cov2_re {u : ℂ → ℂ} (hu : ContDiff ℝ 2 u) (d z : ℂ) :
    (cov d (cov d u) z).re =
      -(D d (D d u) z).re + 2 * form d z * (D d u z).im + (form d z)^2 * (u z).re := by
  have eq (t : ℝ) : form d (z + t • d) = form d z := by
    simp only [form, add_re, add_im, smul_re, smul_im, smul_eq_mul]
    ring
  have h : D d (cov d u) z =
      -I * D d (D d u) z + (form d z : ℂ) * D d u z := by
    have h' := ((line (D_diff hu d) d z).const_mul (-I)).add
      ((line (hu.differentiable (by norm_num)) d z).const_mul (form d z : ℂ))
    change deriv (fun t : ℝ => cov d u (z+t • d)) 0 = _
    simp only [cov, eq]
    exact h'.deriv
  rw [cov, h, cov]
  simp only [add_re, mul_re, add_im, mul_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im]
  ring

private lemma re_line {u : ℂ → ℂ} (hu : Differentiable ℝ u) (d z : ℂ) :
    lineDeriv ℝ (fun x => (u x).re) z d = (D d u z).re :=
  (reCLM.hasFDerivAt.comp_hasDerivAt 0 (line hu d z)).deriv

private lemma re_line2 {u : ℂ → ℂ} (hu : ContDiff ℝ 2 u) (d z : ℂ) :
    lineDeriv ℝ (fun x => lineDeriv ℝ (fun t => (u t).re) x d) z d =
      (D d (D d u) z).re := by
  simp_rw [re_line (hu.differentiable (by norm_num)) d]
  exact re_line (D_diff hu d) d z

private lemma im_rot {u : ℂ → ℂ} (hu : Differentiable ℝ u) (z : ℂ) :
    lineDeriv ℝ (fun t => (u t).im) z (I*z) =
      z.re * (D I u z).im - z.im * (D 1 u z).im := by
  have e : lineDeriv ℝ (fun t => (u t).im) z (I*z) = (D (I*z) u z).im :=
    (imCLM.hasFDerivAt.comp_hasDerivAt 0 (line hu (I*z) z)).deriv
  have hi : I*z = z.re • I - z.im • (1:ℂ) := by
    apply Complex.ext <;> simp
  rw [e]
  simp only [D, (hu z).lineDeriv_eq_fderiv]
  rw [hi, map_sub, map_smul, map_smul, sub_im, smul_im, smul_im, smul_eq_mul, smul_eq_mul]

private lemma mag_equation (u : ℂ → ℂ) (ε : ℝ) (hu : ContDiff ℝ 2 u)
    (heq : ∀ z, X (X u) z + Y (Y u) z = ((2*Real.pi+ε-ε*‖u z‖^2:ℝ):ℂ)*u z)
    (a c : ℂ) (hnorm : ∀ z, ‖mag a c u z‖ = ‖u (z+a)‖) (z : ℂ) :
    cov 1 (cov 1 (mag a c u)) z + cov I (cov I (mag a c u)) z =
      ((2*Real.pi+ε-ε*‖mag a c u z‖^2:ℝ):ℂ)*mag a c u z := by
  have h := hu.differentiable (by norm_num)
  rw [cov_mag h, cov_mag (cov_diff hu 1), cov_mag h, cov_mag (cov_diff hu I), hnorm,
    cov_X, cov_Y]
  unfold mag
  rw [← mul_add, heq]
  ring

theorem translate (u : ℂ → ℂ) (ε : ℝ) (hu : ContDiff ℝ 2 u)
    (heq : ∀ z, X (X u) z + Y (Y u) z = ((2*Real.pi+ε-ε*‖u z‖^2:ℝ):ℂ)*u z)
    (a : ℂ) (hn : u a ≠ 0) :
    ∃ w : ℂ → ℂ, ContDiff ℝ 2 w ∧ (w 0).re = ‖u a‖ ∧ (∀ z, ‖w z‖ = ‖u (z+a)‖) ∧
      ∀ z, -lap (fun x => (w x).re) z + (Real.pi^2 * ‖z‖^2 - 2*Real.pi)*(w z).re =
        ε * (1 - ‖w z‖^2)*(w z).re + 2*Real.pi*lineDeriv ℝ (fun x => (w x).im) z (I*z) := by
  let c := (‖u a‖ : ℂ) / u a
  have hc : ‖c‖ = 1 := by
    rw [show c = (‖u a‖ : ℂ) / u a from rfl, norm_div, norm_real, norm_norm,
        div_self (norm_ne_zero_iff.mpr hn)]
  have hnorm (z : ℂ) : ‖mag a c u z‖ = ‖u (z+a)‖ := by
    simp only [mag, gauge, norm_mul, hc, norm_exp_ofReal_mul_I, one_mul]
  have hw := mag_smooth hu a c
  refine ⟨mag a c u, hw, ?_, hnorm, ?_⟩
  · have hz : gauge a c 0 = c := by simp [gauge, form]
    rw [mag, hz, zero_add, show c = (‖u a‖ : ℂ) / u a from rfl, div_mul_cancel₀ _ hn, ofReal_re]
  intro z
  have h := congrArg Complex.re (mag_equation u ε hu heq a c hnorm z)
  rw [add_re, cov2_re hw, cov2_re hw, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at h
  simp only [form, one_re, one_im, I_re, I_im, zero_mul, one_mul, sub_zero, zero_sub] at h
  rw [lap, re_line2 hw, re_line2 hw, im_rot (hw.differentiable (by norm_num)),
    ← normSq_eq_norm_sq z, normSq_apply]
  linear_combination h

end W3A
end
end

section
noncomputable section
namespace W3A

private lemma point_bound (u : ℂ → ℂ) (ε M : ℝ)
    (hu : ContDiff ℝ 2 u) (he : 0 < ε) (hm : 10 < M)
    (hb : ∀ z, ‖u z‖ ≤ M)
    (heq : ∀ z, X (X u) z + Y (Y u) z = ((2*Real.pi+ε-ε*‖u z‖^2:ℝ):ℂ)*u z)
    (a : ℂ) :
    ε*(3*M^2/4-1)*‖u a‖ ≤ Real.exp 1 * (ε*M^3/4) := by
  have hm₀ : 0 < M := by linarith
  let μ := ε*(3*M^2/4-1)
  let c := ε*M^3/4
  have hμ : 0 < μ := mul_pos he (by nlinarith)
  have hc : 0 < c := by unfold c; positivity
  by_cases hz : u a = 0
  · rw [hz,norm_zero,mul_zero]
    exact (mul_pos (Real.exp_pos _) hc).le
  obtain ⟨w,hw,hw₀,hwn,hw'⟩ := translate u ε hu heq a hz
  let v := fun z => (w z).re
  let y := fun z => (w z).im
  have hv : ContDiff ℝ 2 v := Complex.reCLM.contDiff.comp hw
  have hy : ContDiff ℝ 2 y := Complex.imCLM.contDiff.comp hw
  have hwM (z : ℂ) : ‖w z‖ ≤ M := (hwn z).trans_le (hb (z+a))
  have hvM (z : ℂ) : v z ≤ M := (Complex.re_le_norm (w z)).trans (hwM z)
  have hineq (z : ℂ) : -lap v z + (Real.pi^2 * ‖z‖^2 - 2*Real.pi + μ)*v z ≤
      c + 2*Real.pi * angular y z := by
    dsimp only [c,μ,v,angular,y]
    linarith only [hw' z, mul_le_mul_of_nonneg_left (cubic M (w z) (hwM z)) he.le]
  have h := compare_center (avg v) μ c hμ hc (avg_smooth v hv)
    ⟨M,avg_le hv.continuous hvM⟩ (by
      intro z
      rw [avg_lap v hv]
      exact avg_differential v y hv hy μ c hineq z)
  rw [avg_zero,show v 0 = ‖u a‖ from hw₀] at h
  exact h

theorem estimate (u : ℂ → ℂ) (ε : ℝ) (he : 0 < ε)
    (hu : ContDiff ℝ 2 u) (hb : ∃ M : ℝ, ∀ z, ‖u z‖ ≤ M)
    (heq : ∀ z, X (X u) z + Y (Y u) z = ((2*Real.pi+ε-ε*‖u z‖^2:ℝ):ℂ)*u z) :
    ∀ z, ‖u z‖ ≤ 10 := by
  let S := Set.range fun z => ‖u z‖
  let M := sSup S
  obtain ⟨K,hK⟩ := hb
  have hS : BddAbove S := ⟨K,by rintro _ ⟨z,rfl⟩; exact hK z⟩
  have hb' (z : ℂ) : ‖u z‖ ≤ M := le_csSup hS ⟨z,rfl⟩
  suffices h : M ≤ 10 from fun z => (hb' z).trans h
  by_contra! hm
  have hp : 0 < ε*(3*M^2/4-1) := mul_pos he (by nlinarith)
  apply small M ε hm he
  apply (le_div_iff₀' hp).mp
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨z,rfl⟩
  exact (le_div_iff₀' hp).mpr (point_bound u ε M hu he hm hb' heq z)

end W3A
end
end

theorem Conjectures.EdgePublic.GeoUniformLandauAmplitude : (by
  classical
  exact (let X := fun (u : ℂ → ℂ) (z : ℂ) => -Complex.I*deriv (fun t : ℝ => u (z+(t:ℂ))) 0 + (Real.pi*z.im:ℝ)*u z
let Y := fun (u : ℂ → ℂ) (z : ℂ) => -Complex.I*deriv (fun t : ℝ => u (z+Complex.I*(t:ℂ))) 0 - (Real.pi*z.re:ℝ)*u z
∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
 ∀ u : ℂ → ℂ, ContDiff ℝ 2 u → (∃ M : ℝ, ∀ z, ‖u z‖ ≤ M) →
 (∀ z, X (X u) z + Y (Y u) z = ((2*Real.pi+ε-ε*‖u z‖^2:ℝ):ℂ)*u z) →
 ∀ z, ‖u z‖ ≤ C)) := by
  exact ⟨10,by norm_num,fun ε he _ u hu hb heq => W3A.estimate u ε he hu hb heq⟩
