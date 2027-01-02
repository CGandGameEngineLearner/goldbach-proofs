import Mathlib

/-!
The convergence test uses an ordinary integral without an integrability assumption.
We construct a density from the chord metric and establish its cell inequality
by a weak chain rule for finite-valued fields and a cutoff in a rotated square.
A constant sequence then passes the stated convergence test for a singular
measurable function that cannot agree almost everywhere with a unit field.
-/

noncomputable section
namespace GeoCal
open MeasureTheory
def sqn (x:ℂ) := max |x.re| |x.im|
def Q (v:ℂ) := {z:ℂ|sqn (star v*z)<1/2}
def omega (t:ℝ) := if t = 0 then 0 else t*Real.log (Real.exp 1/t)
def angle (x y:ℂ) := Real.arccos ((star x*y).re)/6
end GeoCal
end

noncomputable section
namespace GeoCal
open Real

def bend (s : ℝ) := s * (1 + log 6) - s * log s

lemma bend_cont : Continuous bend :=
  (continuous_id.mul continuous_const).sub continuous_mul_log

@[simp] lemma bend_zero : bend 0 = 0 := by simp [bend]

lemma bend_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 6) :
    bend a ≤ bend b := by
  rcases eq_or_lt_of_le hab with e|e
  · exact le_of_eq (congrArg bend e)
  have bp := ha.trans_lt e
  have hlog := log_le_log bp hb
  have h : a * (log b - log a) ≤ b - a := by
    rcases ha.eq_or_lt with h0|h0
    · rw [←h0]; simp [bp.le]
    have hh := log_le_sub_one_of_pos (div_pos bp h0)
    rw [log_div bp.ne' h0.ne'] at hh
    calc
      _ ≤ a * (b/a - 1) := by gcongr
      _ = b - a := by field_simp
  unfold bend
  nlinarith only [h,mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hlog)]

lemma bend_subadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    bend (a+b) ≤ bend a + bend b := by
  rcases ha.eq_or_lt with h|h
  · simp [←h]
  rcases hb.eq_or_lt with e|e
  · simp [←e]
  have h₁ := log_le_log h (show a ≤ a+b by linarith)
  have h₂ := log_le_log e (show b ≤ a+b by linarith)
  unfold bend
  nlinarith only [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb]

lemma bend_omega {t : ℝ} (ht : 0 ≤ t) : bend (6*t) = 6 * omega t := by
  rcases ht.eq_or_lt with h|h
  · simp [←h,omega]
  rw [omega,ite_eq_right h.ne',bend,log_div (by positivity) h.ne', log_exp,
    log_mul (by norm_num) h.ne']
  ring

lemma chord_bounds {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y ≤ ‖x-y‖ ∧ ‖x-y‖ ≤ 6 * angle x y ∧ 6 * angle x y ≤ 6 := by
  let t := (star x*y).re
  have ht : |t| ≤ 1 := (Complex.abs_re_le_norm _).trans (by rw [norm_mul,norm_star,hx,hy,one_mul])
  let a := arccos t / 2
  have hp : 0 ≤ a := div_nonneg (arccos_nonneg t) (by norm_num)
  have hu : a ≤ π/2 := by unfold a; gcongr; exact arccos_le_pi t
  have sinp := sin_nonneg_of_nonneg_of_le_pi hp (hu.trans (by linarith [pi_pos]))
  have cc : cos (2*a) = t := by
    rw [show 2*a = arccos t by unfold a;ring]
    exact cos_arccos (abs_le.mp ht).1 (abs_le.mp ht).2
  have nsq : ‖x-y‖^2 = 2 - 2*t := by
    rw [norm_sub_rev, ←Complex.normSq_eq_norm_sq,Complex.normSq_sub,
      Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,hx,hy]
    unfold t; rw [Complex.star_def,mul_comm _ y]; ring
  have nd : ‖x-y‖ = 2 * sin a := by
    rw [cos_two_mul'] at cc
    nlinarith only [cc,nsq,sin_sq_add_cos_sq a,norm_nonneg (x-y),sinp]
  have h : a ≤ 2 * sin a := by
    have l := mul_le_sin hp hu
    have r : (1:ℝ)/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
    linarith [mul_le_mul_of_nonneg_right r hp]
  rw [show angle x y = a/3 by unfold a t angle;ring,nd]
  exact ⟨by linarith,by linarith [sin_le hp],by linarith [pi_lt_four]⟩
theorem density_exists : ∃ g:ℂ → ℂ → ℝ,
    Continuous (fun p:ℂ × ℂ => g p.1 p.2) ∧
    (∀ x, ‖x‖=1 → g x x = 0) ∧
    (∀ x y, ‖x‖=1 → ‖y‖=1 → 0 ≤ g x y ∧ g x y = g y x) ∧
    (∀ x y z, ‖x‖=1 → ‖y‖=1 → ‖z‖=1 → g x z ≤ g x y + g y z) ∧
    (∀ x y w, ‖x‖=1 → ‖y‖=1 → ‖w‖=1 → g (w^6*x) (w^6*y)=g x y) ∧
    ∃ c C:ℝ, 0<c ∧ 0<C ∧ ∀ x y, ‖x‖=1 → ‖y‖=1 →
      c*omega (angle x y) ≤ g x y ∧ g x y ≤ C*omega (angle x y) := by
  refine ⟨fun x y => bend ‖x-y‖,bend_cont.comp (by fun_prop),?_,?_,?_,?_,1,6,by norm_num,by norm_num,?_⟩
  · intro x _; simp
  · intro x y hx hy
    have h := chord_bounds hx hy
    exact ⟨bend_zero ▸ bend_mono le_rfl (norm_nonneg (x-y)) (h.2.1.trans h.2.2),
      congrArg bend (norm_sub_rev x y)⟩
  · intro x y z hx hy hz
    apply le_trans _ (bend_subadd (norm_nonneg _) (norm_nonneg _))
    apply bend_mono (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub x y z)
    linarith [norm_sub_le x y,norm_sub_le y z]
  · intro x y w _ _ hw
    dsimp only
    rw [←mul_sub,norm_mul,norm_pow,hw,one_pow,one_mul]
  · intro x y hx hy
    have ht : 0 ≤ angle x y := by unfold angle;exact div_nonneg (arccos_nonneg _) (by norm_num)
    obtain ⟨h1,h2,h3⟩ := chord_bounds hx hy
    refine ⟨?_,(bend_mono (norm_nonneg _) h2 h3).trans_eq (bend_omega ht)⟩
    apply le_trans _ (bend_mono ht h1 (h2.trans h3))
    rw [one_mul]
    rcases ht.eq_or_lt with e|e
    · simp [←e,omega]
    rw [omega,ite_eq_right e.ne',bend,log_div (by positivity) e.ne',log_exp]
    nlinarith only [mul_nonneg ht (log_nonneg (show 1 ≤ (6:ℝ) by norm_num))]
end GeoCal
end

noncomputable section
namespace GeoCal
open MeasureTheory Filter Set Topology

variable (B : ContDiffBump (0 : ℝ))

lemma smoothB : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) B := B.contDiff
lemma bumpDiff : Differentiable ℝ B := (B.contDiff (n:=1)).differentiable (by norm_num)

lemma bump_one {x : ℝ} (hx : |x| ≤ B.rIn) : B x = 1 :=
  B.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,Real.dist_eq] using hx)

lemma bump_zero {x : ℝ} (hx : B.rOut ≤ |x|) : B x = 0 :=
  B.zero_of_le_dist (by simpa [Real.dist_eq] using hx)

lemma deriv_where {x : ℝ} (hd : deriv B x ≠ 0) :
    B.rIn ≤ |x| ∧ |x| ≤ B.rOut := by
  constructor
  · by_contra! h
    have e : ⇑B =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact bump_one B (le_of_lt hy)
    exact hd (by rw [e.deriv_eq,deriv_const])
  · by_contra! h
    have e : ⇑B =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact bump_zero B (le_of_lt hy)
    exact hd (by rw [e.deriv_eq,deriv_const])

lemma half_mass : (∫ x in Ioi (0:ℝ), deriv B x) = -1 := by
  have hd := (B.contDiff (n:=1)).continuous_deriv (by norm_num)
  have hi : Integrable (deriv B) volume :=
    hd.integrable_of_hasCompactSupport B.hasCompactSupport.deriv
  have he : Tendsto B atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop B.rOut] with x hx
    exact (bump_zero B (hx.trans (le_abs_self _))).symm
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => (bumpDiff B x).hasDerivAt)
    hi.integrableOn he,bump_one B (by simpa using B.rIn_pos.le),zero_sub]

lemma mass_lower : 2 * B.rIn ≤ ∫ x, B x := by
  have hi : Integrable B volume := B.continuous.integrable_of_hasCompactSupport B.hasCompactSupport
  have hs (x : ℝ) (hx : x ∈ Icc (-B.rIn) B.rIn) : B x = 1 :=
    bump_one B (abs_le.mpr hx)
  calc
    _ = ∫ _ : ℝ in Icc (-B.rIn) B.rIn, (1:ℝ) := by
      rw [setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith [B.rIn_pos])]
      simp [smul_eq_mul]; ring
    _ = ∫ x in Icc (-B.rIn) B.rIn, B x :=
      setIntegral_congr_fun measurableSet_Icc (fun x hx => (hs x hx).symm)
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall B.nonneg')

lemma integral_rotate (v : ℂ) (hv : ‖v‖ = 1) (g h : ℝ → ℝ) :
    (∫ z : ℂ, g (star v*z).re * h (star v*z).im) = (∫ x, g x) * ∫ y, h y := by
  let c : Circle := ⟨star v,by change star v ∈ Metric.sphere (0 : ℂ) 1; simpa [Metric.mem_sphere] using hv⟩
  let e := rotation c
  have he : ∀ z : ℂ, e z = star v*z := fun _ => rfl
  calc
    _ = ∫ z : ℂ, g z.re * h z.im := by
      exact e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
        (fun z => g z.re * h z.im)
    _ = ∫ p : ℝ × ℝ, g p.1 * h p.2 :=
      Complex.volume_preserving_equiv_real_prod.integral_comp' (fun p => g p.1 * h p.2)
    _ = _ := integral_prod_mul (μ := volume) (ν := volume) g h
end GeoCal
end

noncomputable section
namespace GeoCal
open MeasureTheory Set

variable (B : ContDiffBump (0:ℝ)) (v : ℂ)

def testBox (z : ℂ) := B (star v*z).re * B (star v*z).im

lemma box_diff : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) (testBox B v) := by
  exact ((smoothB B).comp (f:=fun z : ℂ => (star v*z).re) (Complex.reCLM.contDiff.comp (f:=fun z : ℂ => star v*z) (by fun_prop))).mul
    ((smoothB B).comp (f:=fun z : ℂ => (star v*z).im) (Complex.imCLM.contDiff.comp (f:=fun z : ℂ => star v*z) (by fun_prop)))

lemma box_size (z : ℂ) : |testBox B v z| ≤ 1 := by
  rw [testBox,abs_of_nonneg (mul_nonneg B.nonneg B.nonneg)]
  exact (mul_le_mul_of_nonneg_right B.le_one B.nonneg).trans (by rw [one_mul]; exact B.le_one)

lemma box_supp : tsupport (testBox B v) ⊆ {z | sqn (star v*z) ≤ B.rOut} := by
  have c : Continuous fun z : ℂ => sqn (star v*z) := by unfold sqn; fun_prop
  apply closure_minimal _ (isClosed_le c continuous_const)
  intro z hz
  change B (star v*z).re * B (star v*z).im ≠ 0 at hz
  change max |(star v*z).re| |(star v*z).im| ≤ _
  apply max_le
  · by_contra! h
    exact hz (by rw [bump_zero B h.le,zero_mul])
  · by_contra! h
    exact hz (by rw [bump_zero B h.le,mul_zero])

lemma box_compact (hv : ‖v‖ = 1) : HasCompactSupport (testBox B v) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) (2*B.rOut)) ?_
  intro z hz
  have hs := box_supp B v (subset_closure hz)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (show sqn (star v*z) ≤ B.rOut from hs)
  rw [Metric.mem_closedBall,dist_zero_right]
  have h := Complex.norm_le_abs_re_add_abs_im (star v*z)
  rw [norm_mul,norm_star,hv,one_mul] at h
  linarith

lemma box_deriv (hv : ‖v‖ = 1) (z : ℂ) :
    fderiv ℝ (testBox B v) z v = deriv B (star v*z).re * B (star v*z).im := by
  have hd : DifferentiableAt ℝ (testBox B v) z :=
    (box_diff B v).differentiable (by change (↑(⊤:ℕ∞) : WithTop ℕ∞) ≠ 0; simp) _
  let a := fun t : ℝ => z + t • v
  have ha : HasDerivAt a v 0 := by
    simpa [a] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have hv' : star v*v = 1 := by rw [Complex.star_def,Complex.conj_mul',hv]; norm_num
  have eq : testBox B v ∘ a =
      fun t : ℝ => B ((star v*z).re + t) * B (star v*z).im := by
    funext t
    have e : star v * a t = star v*z + (t : ℂ) := by
      unfold a; rw [mul_add,mul_smul_comm,hv'];simp
    simp only [Function.comp_apply,testBox,e,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero]
  have h₁ := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) ha (by simp [a])
  rw [eq] at h₁
  have h₂ := ((bumpDiff B ((star v*z).re + 0)).hasDerivAt.comp (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).const_add (star v*z).re)).mul_const (B (star v*z).im)
  simpa using h₁.unique h₂

lemma box_integrand (hv : ‖v‖ = 1) (ho : B.rOut < 1/2)
    (p : ℂ → ℝ) (d t : ℝ) (ht : t < B.rIn)
    (hrim : ∀ z ∈ Q v, t < sqn (star v*z) → p z = if 0 < (star v*z).re then d else 0)
    (z : ℂ) :
    p z * fderiv ℝ (testBox B v) z v =
    d * ((Ioi (0:ℝ)).indicator (deriv B) (star v*z).re * B (star v*z).im) := by
  rw [box_deriv B v hv]
  by_cases hm : B (star v*z).im = 0
  · simp only [hm,mul_zero]
  by_cases hn : deriv B (star v*z).re = 0
  · simp only [Set.indicator,hn,ite_self,mul_zero,zero_mul]
  obtain ⟨lo,hi⟩ := deriv_where B hn
  have him : |(star v*z).im| < B.rOut := lt_of_not_ge fun e => hm (bump_zero B e)
  have hq : z ∈ Q v := max_lt (hi.trans_lt ho) (him.trans ho)
  rw [hrim z hq (lt_of_lt_of_le (ht.trans_le lo) (le_max_left _ _))]
  by_cases e : 0 < (star v*z).re <;> simp only [Set.indicator,mem_Ioi,e,ite_true,ite_false,mul_zero,zero_mul]

theorem box_calibration (v:ℂ) (hv:‖v‖=1) (p:ℂ → ℝ) (_hp:Measurable p)
    (_hb:∃ C:ℝ,∀ z, |p z| ≤ C) (d:ℝ) (hd:0 ≤ d)
    (t:ℝ) (ht:t < 1/2)
    (hrim:∀ z ∈ Q v, t < sqn (star v*z) → p z = if 0 < (star v*z).re then d else 0)
    (r:ℝ) (hr:0 < r) (hr':r < 1) :
    ∃ f:ℂ → ℝ, ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) f ∧
      HasCompactSupport f ∧ tsupport f ⊆ Q v ∧ (∀ z, |f z| ≤ 1) ∧
      r*d ≤ |∫ z, p z * fderiv ℝ f z v| := by
  obtain ⟨a,ha,ha'⟩ := exists_between (show max t (r/2) < (1:ℝ)/2 from
    max_lt ht (by linarith))
  obtain ⟨b,hb₁,hb₂⟩ := exists_between ha'
  let B : ContDiffBump (0:ℝ) := ⟨a,b,by linarith [(max_lt_iff.mp ha).2],hb₁⟩
  refine ⟨testBox B v,box_diff B v,box_compact B v hv,?_,box_size B v,?_⟩
  · intro z hz
    exact lt_of_le_of_lt (box_supp B v hz) hb₂
  · simp_rw [box_integrand B v hv hb₂ p d t (max_lt_iff.mp ha).1 hrim]
    rw [integral_const_mul,integral_rotate v hv,
      integral_indicator measurableSet_Ioi,half_mass]
    have e : r ≤ ∫ x, B x := by
      apply le_trans _ (mass_lower B)
      change r ≤ 2*a
      linarith [(max_lt_iff.mp ha).2]
    apply le_trans _ (neg_le_abs _)
    nlinarith only [mul_le_mul_of_nonneg_right e hd]
end GeoCal
end


noncomputable section
namespace EdgeJump
open MeasureTheory Measure Filter Set Metric ContinuousLinearMap
open scoped Topology Convolution

def rad (i : ℕ) : ℝ := 1 / ((i:ℝ) + 1)
lemma rad_pos (i : ℕ) : 0 < rad i := by unfold rad; positivity
lemma rad_tendsto : Tendsto rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
lemma rad_tendsto' : Tendsto rad atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨rad_tendsto, Eventually.of_forall rad_pos⟩

def bump (i : ℕ) : ContDiffBump (0:ℂ) :=
  ⟨rad i / 2, rad i, half_pos (rad_pos i), half_lt_self (rad_pos i)⟩
def kernel (i : ℕ) := (bump i).normed volume
lemma kernel_neg (i : ℕ) (x : ℂ) : kernel i (-x) = kernel i x := (bump i).normed_neg x
lemma kernel_pos (i : ℕ) (x : ℂ) : 0 ≤ kernel i x := (bump i).nonneg_normed x
lemma kernel_cont (i : ℕ) : Continuous (kernel i) := (bump i).continuous_normed
lemma kernel_smooth (i : ℕ) : ContDiff ℝ (WithTop.some (⊤:WithTop ℕ)) (kernel i) :=
  (bump i).contDiff_normed
lemma kernel_cpt (i : ℕ) : HasCompactSupport (kernel i) := (bump i).hasCompactSupport_normed
lemma kernel_int (i : ℕ) (z : ℂ) : Integrable (fun w => kernel i (z-w)) :=
  ((bump i).integrable_normed (μ:=volume)).comp_sub_left z
lemma kernel_mass (i : ℕ) (z : ℂ) : (∫ w, kernel i (z-w)) = 1 := by
  rw [integral_sub_left_eq_self]
  exact (bump i).integral_normed
lemma kernel_supp (i : ℕ) (z w : ℂ) (h : w ∉ ball z (rad i)) : kernel i (z-w) = 0 := by
  by_contra hn
  have hmem : z-w ∈ Function.support ((bump i).normed volume) := hn
  rw [(bump i).support_normed_eq, mem_ball, dist_zero_right] at hmem
  exact h (by rw [mem_ball, dist_eq_norm_sub']; exact hmem)
lemma kernel_bound (i : ℕ) (x : ℂ) : kernel i x ≤ (4 / Real.pi) / (rad i)^2 := by
  have h := (bump i).normed_le_div_measure_closedBall_rOut volume 2
    (by change rad i ≤ 2 * (rad i / 2); linarith) x
  rw [Complex.finrank_real_complex, Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (bump i).rOut_pos.le] at h
  change kernel i x ≤ 2 ^ 2 / ((rad i)^2 * Real.pi) at h
  convert h using 1
  ring

def halfSpace (z n : ℂ) := {w : ℂ | (star n * (w-z)).re > 0}
lemma half_meas (z n : ℂ) : MeasurableSet (halfSpace z n) :=
  (isOpen_lt continuous_const (by fun_prop)).measurableSet

lemma cut_ae (z n : ℂ) (hn : ‖n‖ = 1) : ∀ᵐ w : ℂ, (star n * (w-z)).re ≠ 0 := by
  let L : ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun w => (star n * w).re
      map_add' := by intro x y; simp [mul_add]
      map_smul' := by intro c x; simp; ring }
  have hk : LinearMap.ker L ≠ ⊤ := by
    intro ht
    have hm : n ∈ LinearMap.ker L := by rw [ht]; trivial
    have hz : (star n * n).re = 0 := hm
    change (starRingEnd ℂ n * n).re = 0 at hz
    simp [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn] at hz
  have hm := measure_preimage_add_right (μ:=volume) (-z) (LinearMap.ker L : Set ℂ)
  rw [Measure.addHaar_submodule volume _ hk] at hm
  rw [ae_iff]
  simpa only [not_ne_iff, sub_eq_add_neg] using! hm

lemma split_half {g : ℂ → ℝ} (hg : Integrable g) (z n : ℂ) (hn : ‖n‖ = 1) :
    (∫ w in halfSpace z n, g w) + (∫ w in halfSpace z (-n), g w) = ∫ w, g w := by
  rw [← integral_indicator (half_meas z n), ← integral_indicator (half_meas z (-n)),
      ← integral_add (hg.indicator (half_meas z n)) (hg.indicator (half_meas z (-n)))]
  apply integral_congr_ae
  filter_upwards [cut_ae z n hn] with w hw
  rcases hw.lt_or_gt with h | h <;>
    simp only [Set.indicator, halfSpace, mem_ofPred_eq, star_neg, neg_mul, Complex.neg_re, neg_pos, h, not_lt.mpr h.le, ite_true, ite_false, add_zero, zero_add]

lemma kernel_half (i : ℕ) (z n : ℂ) (hn : ‖n‖ = 1) :
    (∫ w in halfSpace z n, kernel i (z-w)) = 1/2 := by
  have hs := split_half (kernel_int i z) z n hn
  rw [kernel_mass] at hs
  have he : (∫ w in halfSpace z n, kernel i (z-w)) =
      ∫ w in halfSpace z (-n), kernel i (z-w) := by
    rw [← integral_indicator (half_meas z n), ← integral_indicator (half_meas z (-n)),
        ← integral_sub_left_eq_self _ volume (z+z)]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by
      simp only [Set.indicator, halfSpace, mem_ofPred_eq, star_neg, neg_mul,
        show z+z-w-z = -(w-z) by ring, show z-(z+z-w) = -(z-w) by ring, mul_neg, kernel_neg]
  linarith

end EdgeJump
end

noncomputable section
namespace EdgeJump
open MeasureTheory Measure Filter Set Metric ContinuousLinearMap
open scoped Topology Convolution

structure Bdd (p : ℂ → ℝ) : Prop where
  meas : Measurable p
  bound : ∃ C : ℝ, ∀ z, ‖p z‖ ≤ C

variable {p q : ℂ → ℝ}

lemma Bdd.cpt (hc : Continuous p) (hf : HasCompactSupport p) : Bdd p :=
  ⟨hc.measurable, hf.exists_bound_of_continuous hc⟩

lemma Bdd.mul (hp : Bdd p) (hq : Bdd q) : Bdd (fun x => p x * q x) := by
  obtain ⟨C,hC⟩ := hp.bound
  obtain ⟨D,hD⟩ := hq.bound
  exact ⟨hp.meas.mul hq.meas, C*D, fun z => by
    rw [norm_mul]
    exact mul_le_mul (hC z) (hD z) (norm_nonneg _) ((norm_nonneg _).trans (hC z))⟩

lemma Bdd.loc (hp : Bdd p) : LocallyIntegrable p := by
  obtain ⟨C,hC⟩ := hp.bound
  apply locallyIntegrable_iff.mpr
  intro k hk
  exact (integrableOn_const (C:=C) hk.measure_lt_top.ne).mono' hp.meas.aestronglyMeasurable
    (Eventually.of_forall hC)

lemma Bdd.times {μ : Measure ℂ} (hp : Bdd p) (hq : Integrable q μ) :
    Integrable (fun z => p z * q z) μ := by
  obtain ⟨C,hC⟩ := hp.bound
  exact hq.bdd_mul hp.meas.aestronglyMeasurable (Eventually.of_forall hC)

lemma Bdd.times' {μ : Measure ℂ} (hp : Bdd p) (hq : Integrable q μ) :
    Integrable (fun z => q z * p z) μ := by
  obtain ⟨C,hC⟩ := hp.bound
  exact hq.mul_bdd hp.meas.aestronglyMeasurable (Eventually.of_forall hC)

def moll (i : ℕ) (p : ℂ → ℝ) : ℂ → ℝ := kernel i ⋆[lsmul ℝ ℝ] p

lemma moll_apply (i : ℕ) (p : ℂ → ℝ) (z : ℂ) :
    moll i p z = ∫ w, kernel i (z-w) * p w := by
  rw [moll, convolution_eq_swap]
  rfl

lemma Bdd.smooth (hp : Bdd p) (i : ℕ) :
    ContDiff ℝ (WithTop.some (⊤:WithTop ℕ)) (moll i p) :=
  (kernel_cpt i).contDiff_convolution_left (lsmul ℝ ℝ) (kernel_smooth i) hp.loc

lemma Bdd.moll_le (hp : Bdd p) {C : ℝ} (hC : ∀ z, ‖p z‖ ≤ C) (i : ℕ) (z : ℂ) :
    ‖moll i p z‖ ≤ C := by
  rw [moll_apply]
  calc
    _ ≤ ∫ w, ‖kernel i (z-w) * p w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w, kernel i (z-w) * C := by
      apply integral_mono (hp.times' (kernel_int i z)).norm ((kernel_int i z).mul_const C)
      intro w
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (kernel_pos _ _)]
      exact mul_le_mul_of_nonneg_left (hC w) (kernel_pos _ _)
    _ = C := by rw [integral_mul_const, kernel_mass, one_mul]

lemma Bdd.moll_ae (hp : Bdd p) : ∀ᵐ z, Tendsto (fun i => moll i p z) atTop (𝓝 (p z)) :=
  ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ:=bump) (K:=2) rad_tendsto
    (Eventually.of_forall fun i => by change rad i ≤ 2 * (rad i / 2); linarith) hp.loc

lemma Bdd.moll_integral {μ : Measure ℂ} {g : ℂ → ℝ} (hp : Bdd p) (hq : Integrable q μ)
    (h : ∀ᵐ z ∂μ, Tendsto (fun i => moll i p z) atTop (𝓝 (g z))) :
    Tendsto (fun i => ∫ z, q z * moll i p z ∂μ) atTop (𝓝 (∫ z, q z * g z ∂μ)) := by
  obtain ⟨C,hC⟩ := hp.bound
  refine tendsto_integral_of_dominated_convergence (fun z => ‖q z‖ * C)
    (fun i => hq.aestronglyMeasurable.mul (hp.smooth i).continuous.aestronglyMeasurable)
    (hq.norm.mul_const C) (fun i => Eventually.of_forall fun z => ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hp.moll_le hC i z) (norm_nonneg _)
  · filter_upwards [h] with z hz using tendsto_const_nhds.mul hz

lemma Bdd.der_moll (hp : Bdd p) (i : ℕ) (z v : ℂ) :
    fderiv ℝ (moll i p) z v = ∫ w, p w * fderiv ℝ (kernel i) (z-w) v := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have hk : ContDiff ℝ 1 (kernel i) := (bump i).contDiff_normed
  have hd := (kernel_cpt i).hasFDerivAt_convolution_left L hk hp.loc z
  have hint := ((kernel_cpt i).fderiv ℝ).convolutionExists_left (L.precompL ℂ)
    (hk.continuous_fderiv one_ne_zero) hp.loc z
  rw [moll, hd.fderiv, convolution_eq_swap, ContinuousLinearMap.integral_apply]
  · simp only [precompL_apply, L, lsmul_apply, smul_eq_mul, mul_comm]
  · have hint2 := convolutionExistsAt_flip.mpr hint
    exact hint2

lemma swap_moll {μ : Measure ℂ} [SFinite μ] (hp : Integrable p) (hq : Integrable q μ)
    (i : ℕ) :
    (∫ z, p z * (∫ w, q w * kernel i (z-w) ∂μ)) = ∫ w, q w * moll i p w ∂μ := by
  obtain ⟨C,hC⟩ := (kernel_cpt i).exists_bound_of_continuous (kernel_cont i)
  have hi : Integrable (Function.uncurry (fun z w => p z * (q w * kernel i (z-w))))
      (volume.prod μ) := by
    simp only [← mul_assoc]
    exact (hp.mul_prod hq).mul_bdd
      ((kernel_cont i).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun x => hC (x.1-x.2))
  simp_rw [← integral_const_mul, integral_integral_swap hi, moll_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => integral_congr_ae (Eventually.of_forall fun z => ?_))
  dsimp only
  rw [← kernel_neg i (w-z), neg_sub]
  ring

end EdgeJump
end

noncomputable section
namespace EdgeJump
open MeasureTheory Measure Filter Set Metric ContinuousLinearMap
open scoped Topology Convolution

structure Simple (u : ℂ → ℂ) : Prop where
  meas : Measurable u
  finite : (range u).Finite
  unit : ∀ z, ‖u z‖ = 1

def Trace (u : ℂ → ℂ) (a z n : ℂ) : Prop :=
  Tendsto (fun r : ℝ => (∫ w in ball z r ∩ halfSpace z n, ‖u w-a‖) / r^2)
    (𝓝[>] 0) (𝓝 0)

variable {u : ℂ → ℂ} {a b z n : ℂ}

lemma Simple.bdd (hu : Simple u) (p : ℂ → ℝ) : Bdd (fun x => p (u x)) := by
  constructor
  · intro s _
    have hm : MeasurableSet (range u ∩ p ⁻¹' s) := (hu.finite.inter_of_left _).measurableSet
    convert hu.meas hm using 1
    ext x
    simp
  · obtain ⟨C,hC⟩ := (hu.finite.image (fun y => ‖p y‖)).exists_le
    exact ⟨C, fun z => hC _ ⟨u z, mem_range_self _, rfl⟩⟩

lemma Simple.lip (hu : Simple u) (p : ℂ → ℝ) (a : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖p (u w) - p a‖ ≤ C * ‖u w - a‖ := by
  obtain ⟨C,hC⟩ := (hu.finite.image (fun y => ‖p y - p a‖ / ‖y - a‖)).exists_le
  refine ⟨max C 0, le_max_right _ _, fun w => ?_⟩
  by_cases h : u w = a
  · simp [h]
  exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))).mp
    ((hC _ ⟨u w, mem_range_self _, rfl⟩).trans (le_max_left _ _))

lemma Simple.tendsto_half (hu : Simple u) (p : ℂ → ℝ) (hn : ‖n‖ = 1) (ha : Trace u a z n) :
    Tendsto (fun i => ∫ w in halfSpace z n, kernel i (z-w) * p (u w)) atTop (𝓝 (p a / 2)) := by
  obtain ⟨C,hC,hp⟩ := hu.lip p a
  have ht : Tendsto (fun i => 4 / Real.pi * C *
        ((∫ w in ball z (rad i) ∩ halfSpace z n, ‖u w-a‖) / (rad i)^2))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using ((ha.comp rad_tendsto').const_mul (4 / Real.pi * C))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) ht
  let f := fun w => kernel i (z-w) * (p (u w) - p a)
  have hi := ((hu.bdd (fun y => p y - p a)).times' (kernel_int i z))
  have e : (∫ w in halfSpace z n, kernel i (z-w) * p (u w)) - p a/2 =
      ∫ w in ball z (rad i) ∩ halfSpace z n, f w := by
    rw [← Measure.restrict_restrict measurableSet_ball,
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun w hw => show f w = 0 by simp [f, kernel_supp i z w hw])]
    simp only [f, mul_sub]
    rw [integral_sub (((hu.bdd p).times' (kernel_int i z)).integrableOn)
      (((kernel_int i z).mul_const (p a)).integrableOn), integral_mul_const, kernel_half i z n hn]
    ring
  rw [e]
  let T := ball z (rad i) ∩ halfSpace z n
  have hh : IntegrableOn (fun w => ‖u w-a‖) T :=
    ((hu.bdd (fun y => ‖y-a‖)).loc.integrableOn_isCompact
      (isCompact_closedBall z (rad i))).mono_set (inter_subset_left.trans ball_subset_closedBall)
  calc
    _ ≤ ∫ w in T, ‖f w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w in T, ((4 / Real.pi) / (rad i)^2 * C) * ‖u w-a‖ := by
      apply integral_mono hi.norm.integrableOn (hh.const_mul _)
      intro w
      dsimp only [f]
      rw [norm_mul, Real.norm_of_nonneg (kernel_pos _ _), mul_assoc]
      exact mul_le_mul (kernel_bound i _) (hp w) (norm_nonneg _) (by positivity)
    _ = _ := by rw [integral_const_mul]; dsimp [T]; ring

lemma Simple.tendsto_avg (hu : Simple u) (p : ℂ → ℝ) (hn : ‖n‖ = 1)
    (ha : Trace u a z n) (hb : Trace u b z (-n)) :
    Tendsto (fun i => moll i (fun x => p (u x)) z) atTop (𝓝 ((p a+p b)/2)) := by
  rw [add_div]
  refine ((hu.tendsto_half p hn ha).add
    (hu.tendsto_half p (by simpa using hn) hb)).congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [moll_apply]
  exact split_half ((hu.bdd p).times' (kernel_int i z)) z n hn

lemma Simple.trace_range (hu : Simple u) (hn : ‖n‖ = 1) (ha : Trace u a z n) : a ∈ range u := by
  classical
  by_contra h
  let p := fun x : ℂ => if x = a then (1:ℝ) else 0
  have hzero : ∀ x, p (u x) = 0 := fun x => ite_eq_right (fun hx => h ⟨x,hx⟩)
  have hh := hu.tendsto_half p hn ha
  simp only [hzero, mul_zero, integral_zero] at hh
  have he := tendsto_nhds_unique hh tendsto_const_nhds
  norm_num [p] at he

end EdgeJump
end

noncomputable section
namespace EdgeJump
open MeasureTheory Measure Filter Set Metric ContinuousLinearMap
open scoped Topology Convolution

lemma Bdd.tendsto_mul {p f : ℂ → ℝ} {z : ℂ} {x : ℝ} (hp : Bdd p)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (h : Tendsto (fun i => moll i p z) atTop (𝓝 x)) :
    Tendsto (fun i => moll i (fun w => p w * f w) z) atTop (𝓝 (x * f z)) := by
  let g := fun w => p w * (f w - f z)
  obtain ⟨C,hC⟩ := hp.bound
  have ht : Tendsto g (𝓝 z) (𝓝 0) := by
    apply squeeze_zero_norm (a := fun w => C * ‖f w - f z‖)
    · intro w
      rw [show g w = _ from rfl, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC w) (norm_nonneg _)
    · simpa only [sub_self, norm_zero, mul_zero] using
        (((hf.tendsto z).sub_const (f z)).norm.const_mul C)
  have hm : Measurable g := hp.meas.mul (hf.measurable.sub_const _)
  have h0 : Tendsto (fun i => moll i g z) atTop (𝓝 0) :=
    ContDiffBump.convolution_tendsto_right (φ:=bump) (g:=fun _ => g) rad_tendsto
      (Eventually.of_forall fun _ => hm.aestronglyMeasurable) (ht.comp tendsto_snd)
      tendsto_const_nhds
  have h1 := h0.add (h.mul_const (f z))
  rw [zero_add] at h1
  refine h1.congr' (Eventually.of_forall fun i => ?_)
  simp only [moll_apply, g, mul_sub, ← mul_assoc]
  rw [integral_sub ((hp.mul (Bdd.cpt hf hfc)).times' (kernel_int i z) |>.congr
    (Eventually.of_forall fun w => (mul_assoc (kernel i (z-w)) (p w) (f w)).symm))
    ((hp.times' (kernel_int i z)).mul_const (f z)), integral_mul_const _ (fun w => kernel i (z-w)*p w),
    sub_add_cancel]

abbrev Smooth (f : ℂ → ℝ) := ContDiff ℝ (WithTop.some (⊤:WithTop ℕ)) f

def Test (O : Set ℂ) (f : ℂ → ℝ) : Prop :=
  Smooth f ∧ HasCompactSupport f ∧ tsupport f ⊆ O

lemma nz : (WithTop.some (⊤:WithTop ℕ) : WithTop (WithTop ℕ)) ≠ 0 := by
  change WithTop.some (⊤:WithTop ℕ) ≠ WithTop.some (0:WithTop ℕ)
  simpa only [ne_eq, WithTop.coe_inj] using (show (⊤:WithTop ℕ) ≠ 0 by simp)

variable {O : Set ℂ} {f g : ℂ → ℝ}

lemma Test.der_int (hf : Test O f) (v : ℂ) : Integrable (fun z => fderiv ℝ f z v) := by
  exact ((hf.1.continuous_fderiv nz).clm_apply continuous_const).integrable_of_hasCompactSupport
    ((hf.2.1.fderiv ℝ).comp_left (g:=fun T : ℂ →L[ℝ] ℝ => T v) rfl)

lemma Test.prod (hf : Test O f) (hg : Smooth g) : Test O (fun x => f x * g x) :=
  ⟨hf.1.mul hg, hf.2.1.mul_right, tsupport_mul_subset_left.trans hf.2.2⟩

lemma shifted (i : ℕ) (z v w : ℂ) : fderiv ℝ (fun y => kernel i (z-y)) w v =
    -fderiv ℝ (kernel i) (z-w) v := by
  have hd := ((kernel_smooth i).differentiable nz (z-w)).hasFDerivAt.comp w
    ((hasFDerivAt_const (𝕜:=ℝ) z w).sub (hasFDerivAt_id w))
  rw [show (fun y => kernel i (z-y)) = kernel i ∘ (fun y => z-y) from rfl, hd.fderiv]
  simp

lemma Test.window (hO : IsOpen O) (hf : Test O f) :
    ∀ᶠ i in atTop, ∀ z, f z ≠ 0 → Test O (fun y => kernel i (z-y)) := by
  obtain ⟨δ,hδ,hsub⟩ := hf.2.1.isCompact.exists_cthickening_subset_open hO hf.2.2
  filter_upwards [rad_tendsto.eventually (gt_mem_nhds hδ)] with i hi z hz
  have hs : tsupport (fun y => kernel i (z-y)) ⊆ closedBall z δ := by
    apply closure_minimal _ isClosed_closedBall
    exact fun w hw => ball_subset_closedBall (ball_subset_ball hi.le
      (by_contra fun hn => hw (kernel_supp i z w hn)))
  exact ⟨(kernel_smooth i).comp (contDiff_const.sub contDiff_id), (isCompact_closedBall z δ).of_isClosed_subset
    (isClosed_tsupport _) hs, hs.trans ((closedBall_subset_cthickening
      (subset_tsupport f hz) δ).trans hsub)⟩

structure Context where
  O : Set ℂ
  op : IsOpen O
  μ : Measure ℂ
  fin : IsFiniteMeasure μ
  u : ℂ → ℂ
  hu : Simple u
  a : ℂ → ℂ
  b : ℂ → ℂ
  ha : Simple a
  hb : Simple b
  d : ℂ → ℝ
  hd : Integrable d μ
  v : ℂ
  trace : ∀ᵐ z ∂μ, ∃ n, ‖n‖ = 1 ∧ Trace u (a z) z n ∧ Trace u (b z) z (-n)

namespace Context
variable (D : Context)

def jump (p : ℂ → ℝ) (z : ℂ) := D.d z * (p (D.a z) - p (D.b z))
def avg (p : ℂ → ℝ) (z : ℂ) := (p (D.a z) + p (D.b z))/2
def Rule (p : ℂ → ℝ) := ∀ f, Test D.O f →
  (∫ z, p (D.u z) * fderiv ℝ f z D.v) = -(∫ z, D.jump p z * f z ∂D.μ)

lemma jump_int (p : ℂ → ℝ) : Integrable (D.jump p) D.μ := by
  unfold jump
  simp only [mul_sub]
  exact ((D.ha.bdd p).times' D.hd).sub ((D.hb.bdd p).times' D.hd)

lemma avg_bdd (p : ℂ → ℝ) : Bdd (D.avg p) := by
  obtain ⟨C,hC⟩ := (D.ha.bdd p).bound
  obtain ⟨E,hE⟩ := (D.hb.bdd p).bound
  refine ⟨((D.ha.bdd p).meas.add (D.hb.bdd p).meas).div_const _, (C+E)/2, fun z => ?_⟩
  rw [avg, norm_div, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (hC z) (hE z))) (by norm_num)

lemma tendsto_avg (p : ℂ → ℝ) :
    ∀ᵐ z ∂D.μ, Tendsto (fun i => moll i (fun w => p (D.u w)) z) atTop (𝓝 (D.avg p z)) := by
  filter_upwards [D.trace] with z hz
  obtain ⟨n,hn,ha,hb⟩ := hz
  exact D.hu.tendsto_avg p hn ha hb

end Context
end EdgeJump
end

noncomputable section
namespace EdgeJump
open MeasureTheory Measure Filter Set Metric ContinuousLinearMap
open scoped Topology Convolution
namespace Context
variable {D : Context} {p q f : ℂ → ℝ}

lemma Rule.moll_der (hq : D.Rule q) (i : ℕ) (z : ℂ)
    (hz : Test D.O (fun y => kernel i (z-y))) :
    fderiv ℝ (moll i (fun x => q (D.u x))) z D.v =
      ∫ w, D.jump q w * kernel i (z-w) ∂D.μ := by
  have hh := hq _ hz
  simp only [shifted, mul_neg, integral_neg, neg_inj] at hh
  rw [(D.hu.bdd q).der_moll]
  exact hh

lemma Rule.test_moll (hp : D.Rule p) (hq : D.Rule q) (hf : Test D.O f) :
    ∀ᶠ i in atTop,
      (∫ z, p (D.u z) * fderiv ℝ f z D.v * moll i (fun x => q (D.u x)) z) +
      (∫ z, D.jump q z * moll i (fun x => p (D.u x) * f x) z ∂D.μ) =
      -(∫ z, D.jump p z * f z * moll i (fun x => q (D.u x)) z ∂D.μ) := by
  let := D.fin
  filter_upwards [hf.window D.op] with i hi
  let G := moll i (fun x => q (D.u x))
  have hG : Smooth G := (D.hu.bdd q).smooth i
  have hF := hp _ (hf.prod hG)
  have he : (fun z => p (D.u z) * fderiv ℝ (fun x => f x * G x) z D.v) =
      fun z => p (D.u z) * fderiv ℝ f z D.v * G z +
        p (D.u z) * f z * fderiv ℝ G z D.v := by
    funext z
    change p (D.u z) * fderiv ℝ (f * G) z D.v = _
    rw [fderiv_mul (hf.1.differentiable nz z) (hG.differentiable nz z)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hGi : Bdd G := by
    obtain ⟨C,hC⟩ := (D.hu.bdd q).bound
    exact ⟨hG.continuous.measurable,C,(D.hu.bdd q).moll_le hC i⟩
  have hfi : Integrable f := hf.1.continuous.integrable_of_hasCompactSupport hf.2.1
  have hder : Integrable (fun z => p (D.u z) * f z * fderiv ℝ G z D.v) := by
    have hcc : Continuous (fun z => f z * fderiv ℝ G z D.v) :=
      hf.1.continuous.mul ((hG.continuous_fderiv nz).clm_apply continuous_const)
    simp only [mul_assoc]
    exact (D.hu.bdd p).times (hcc.integrable_of_hasCompactSupport hf.2.1.mul_right)
  have hm : (∫ z, p (D.u z) * f z * fderiv ℝ G z D.v) =
      ∫ w, D.jump q w * moll i (fun z => p (D.u z) * f z) w ∂D.μ := by
    rw [← swap_moll ((D.hu.bdd p).times hfi) (D.jump_int q)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [G]
    by_cases h : f z = 0
    · simp [h]
    rw [hq.moll_der i z (hi z h)]
  rw [he, integral_add (hGi.times' ((D.hu.bdd p).times (hf.der_int D.v))) hder, hm] at hF
  simpa only [mul_assoc] using! hF

lemma Rule.prod (hp : D.Rule p) (hq : D.Rule q) : D.Rule (fun x => p x * q x) := by
  intro f hf
  have hb := Bdd.cpt hf.1.continuous hf.2.1
  have h1 := (D.hu.bdd q).moll_integral ((D.hu.bdd p).times (hf.der_int D.v)) (D.hu.bdd q).moll_ae
  have h2 := ((D.hu.bdd p).mul hb).moll_integral (g:=fun z => D.avg p z * f z)
    (D.jump_int q) (by
      filter_upwards [D.tendsto_avg p] with z hz
      exact (D.hu.bdd p).tendsto_mul hf.1.continuous hf.2.1 hz)
  have h3 := (D.hu.bdd q).moll_integral (hb.times' (D.jump_int p)) (D.tendsto_avg q)
  have ht := tendsto_nhds_unique ((h1.add h2).congr' (hp.test_moll hq hf)) h3.neg
  have hL : (∫ z, p (D.u z) * q (D.u z) * fderiv ℝ f z D.v) =
      ∫ z, p (D.u z) * fderiv ℝ f z D.v * q (D.u z) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by ring
  have hR : (∫ z, D.jump (fun x => p x * q x) z * f z ∂D.μ) =
      (∫ z, D.jump p z * f z * D.avg q z ∂D.μ) +
      (∫ z, D.jump q z * (D.avg p z * f z) ∂D.μ) := by
    rw [← integral_add ((D.avg_bdd q).times' (hb.times' (D.jump_int p)))
      (((D.avg_bdd p).mul hb).times' (D.jump_int q))]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by simp only [jump, avg]; ring
  rw [hL,hR]
  linarith only [ht]

end Context
end EdgeJump
end

noncomputable section
namespace EdgeJump
open MeasureTheory Measure Filter Set Metric
open scoped Topology
namespace Context
variable {D : Context} {p q : ℂ → ℝ}

lemma Rule.add (hp : D.Rule p) (hq : D.Rule q) : D.Rule (fun x => p x + q x) := by
  intro f hf
  have hb := Bdd.cpt hf.1.continuous hf.2.1
  have h : D.jump (fun x => p x + q x) = fun z => D.jump p z + D.jump q z := by
    funext z
    unfold jump
    ring
  simp only [h, add_mul]
  rw [integral_add ((D.hu.bdd p).times (hf.der_int D.v)) ((D.hu.bdd q).times (hf.der_int D.v)),
      integral_add (hb.times' (D.jump_int p)) (hb.times' (D.jump_int q)), hp f hf, hq f hf]
  ring

lemma Rule.scale (hp : D.Rule p) (c : ℝ) : D.Rule (fun x => c * p x) := by
  intro f hf
  have h : D.jump (fun x => c * p x) = fun z => c * D.jump p z := by
    funext z
    unfold jump
    ring
  simp only [h, mul_assoc, integral_const_mul]
  have : (∫ z, p (D.u z) * fderiv ℝ f z D.v) = -(∫ z, D.jump p z * f z ∂D.μ) := hp f hf
  rw [this]
  ring

lemma Rule.congr (hp : D.Rule p) (h : EqOn p q (range D.u)) : D.Rule q := by
  intro f hf
  have e : ∀ z, q (D.u z) = p (D.u z) := fun z => (h (mem_range_self _)).symm
  simp only [e]
  rw [hp f hf]
  congr 1
  apply integral_congr_ae
  filter_upwards [D.trace] with z hz
  obtain ⟨n,hn,ha,hb⟩ := hz
  simp only [jump, h (D.hu.trace_range hn ha), h (D.hu.trace_range (by simpa using hn) hb)]

lemma const_rule (hr : D.Rule Complex.re) (hi : D.Rule Complex.im) (c : ℝ) :
    D.Rule (fun _ => c) := by
  refine (((hr.prod hr).add (hi.prod hi)).scale c).congr ?_
  rintro _ ⟨z,rfl⟩
  dsimp only
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, D.hu.unit z]
  ring

lemma separate (hr : D.Rule Complex.re) (hi : D.Rule Complex.im) (x y : ℂ) (h : x ≠ y) :
    ∃ r : ℂ → ℝ, D.Rule r ∧ r x = 1 ∧ r y = 0 := by
  obtain ⟨p,hp,hne⟩ : ∃ p : ℂ → ℝ, D.Rule p ∧ p x ≠ p y := by
    by_cases e : x.re = y.re
    · exact ⟨_,hi,fun he => h (Complex.ext e he)⟩
    exact ⟨_,hr,e⟩
  refine ⟨_, (hp.add (const_rule hr hi (-p y))).scale ((p x - p y)⁻¹), ?_, ?_⟩
  · rw [← sub_eq_add_neg, inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
  · simp

lemma delta (hr : D.Rule Complex.re) (hi : D.Rule Complex.im) (x : ℂ) (s : Set ℂ)
    (hs : s.Finite) (hx : x ∉ s) :
    ∃ r : ℂ → ℝ, D.Rule r ∧ r x = 1 ∧ ∀ y ∈ s, r y = 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨_,const_rule hr hi 1,rfl,by simp⟩
  | @insert y s _ _ ih =>
    obtain ⟨r,hr',h1,h0⟩ := ih (fun h => hx (mem_insert_of_mem y h))
    obtain ⟨q,hq,q1,q0⟩ := separate hr hi x y (fun e => hx (e.symm ▸ mem_insert y s))
    refine ⟨_,hr'.prod hq, by simp [h1,q1], ?_⟩
    rintro w (rfl | hw)
    · simp [q0]
    · simp [h0 w hw]

lemma interpolate (hr : D.Rule Complex.re) (hi : D.Rule Complex.im) (s : Set ℂ)
    (hs : s.Finite) (p : ℂ → ℝ) : ∃ q, D.Rule q ∧ EqOn q p s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨_,const_rule hr hi 0, by simp⟩
  | @insert x s hx hs ih =>
    obtain ⟨q,hq,e⟩ := ih
    obtain ⟨r,hr',h1,h0⟩ := delta hr hi x s hs hx
    refine ⟨_,hq.add (hr'.scale (p x - q x)), ?_⟩
    rintro w (rfl | hw)
    · simp [h1]
    · simp [h0 w hw, e hw]

theorem chain_rule (hr : D.Rule Complex.re) (hi : D.Rule Complex.im) (p : ℂ → ℝ) :
    D.Rule p := by
  obtain ⟨q,hq,e⟩ := interpolate hr hi _ D.hu.finite p
  exact hq.congr e

end Context
end EdgeJump
end
noncomputable section
namespace EdgeJump
open MeasureTheory Measure Filter Set Metric
open scoped Topology

def dx (f : ℂ → ℝ) (z : ℂ) := deriv (fun t : ℝ => f (z+(t:ℂ))) 0
def dy (f : ℂ → ℝ) (z : ℂ) := deriv (fun t : ℝ => f (z+Complex.I*(t:ℂ))) 0

lemma fxy {f : ℂ → ℝ} (hf : Smooth f) (z : ℂ) :
    dx f z = fderiv ℝ f z 1 ∧ dy f z = fderiv ℝ f z Complex.I := by
  have ha : HasDerivAt (fun t : ℝ => z+(t:ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))).const_add z
  have hb : HasDerivAt (fun t : ℝ => z+Complex.I*(t:ℂ)) Complex.I 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))).const_mul Complex.I).const_add z
  have hd := hf.differentiable nz
  constructor
  · simpa only [Function.comp_def, Complex.ofReal_zero, add_zero, dx] using!
      ((hd _).hasFDerivAt.comp_hasDerivAt 0 ha).deriv
  · simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero, add_zero, dy] using!
      ((hd _).hasFDerivAt.comp_hasDerivAt 0 hb).deriv

lemma fdir {f : ℂ → ℝ} (hf : Smooth f) (z v : ℂ) :
    fderiv ℝ f z v = dx f z * v.re + dy f z * v.im := by
  rw [(fxy hf z).1, (fxy hf z).2]
  have he : v.re • (1:ℂ) + v.im • Complex.I = v := by
    simp [Complex.real_smul]
  conv => lhs; arg 2; rw [← he]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

lemma Simple.vint {u : ℂ → ℂ} (hu : Simple u) {p : ℂ → ℝ} (hp : Integrable p) :
    Integrable (fun z => u z * (p z:ℂ)) :=
  hp.ofReal.bdd_mul hu.meas.aestronglyMeasurable (Eventually.of_forall fun z => (hu.unit z).le)

def dot (n v : ℂ) := (star n * v).re
lemma dot_bound {n v : ℂ} (hn : ‖n‖ = 1) (hv : ‖v‖ = 1) : |dot n v| ≤ 1 := by
  exact (Complex.abs_re_le_norm _).trans (by simp [hn,hv])

def XY (O : Set ℂ) (μ : Measure ℂ) (u a b n : ℂ → ℂ) :=
  ∀ f, Test O f →
  let vx := fun z => (a z-b z)*(n z).re*(f z:ℂ)
  let vy := fun z => (a z-b z)*(n z).im*(f z:ℂ)
  Integrable vx μ ∧ Integrable vy μ ∧
  (∫ z, u z*(dx f z:ℂ)) = -(∫ z, vx z ∂μ) ∧
  (∫ z, u z*(dy f z:ℂ)) = -(∫ z, vy z ∂μ)

variable {O : Set ℂ} {μ : Measure ℂ} {u a b n : ℂ → ℂ} {f : ℂ → ℝ}
theorem XY.along (h : XY O μ u a b n) (hu : Simple u) (v : ℂ) (hf : Test O f) :
    let r := fun z => (a z-b z)*(dot (n z) v:ℂ)*(f z:ℂ)
    Integrable r μ ∧
      (∫ z, u z * (fderiv ℝ f z v:ℂ)) = -(∫ z, r z ∂μ) := by
  obtain ⟨hix,hiy,hx,hy⟩ := h f hf
  let vx := fun z => (a z-b z)*(n z).re*(f z:ℂ)
  let vy := fun z => (a z-b z)*(n z).im*(f z:ℂ)
  have e : (fun z => (a z-b z)*(dot (n z) v:ℂ)*(f z:ℂ)) =
      fun z => vx z * (v.re:ℂ) + vy z * (v.im:ℂ) := by
    funext z
    simp [dot, vx, vy]
    ring
  have e' : (fun z => u z * (fderiv ℝ f z v:ℂ)) =
      fun z => u z * (dx f z:ℂ) * (v.re:ℂ) + u z * (dy f z:ℂ) * (v.im:ℂ) := by
    funext z
    rw [fdir hf.1]
    push_cast
    ring
  have i1 : Integrable (dx f) := by
    rw [show dx f = fun z => fderiv ℝ f z 1 from funext fun z => (fxy hf.1 z).1]
    exact hf.der_int _
  have i2 : Integrable (dy f) := by
    rw [show dy f = fun z => fderiv ℝ f z Complex.I from funext fun z => (fxy hf.1 z).2]
    exact hf.der_int _
  dsimp only
  rw [e,e']
  refine ⟨(hix.mul_const _).add (hiy.mul_const _), ?_⟩
  rw [integral_add ((hu.vint i1).mul_const _) ((hu.vint i2).mul_const _),
      integral_add (hix.mul_const _) (hiy.mul_const _)]
  simp only [integral_mul_const, hx, hy]
  ring

lemma XY.components (h : XY O μ u a b n) (hu : Simple u) (v : ℂ) (hf : Test O f) :
    (∫ z, (u z).re * fderiv ℝ f z v) =
      -(∫ z, dot (n z) v * ((a z).re-(b z).re) * f z ∂μ) ∧
    (∫ z, (u z).im * fderiv ℝ f z v) =
      -(∫ z, dot (n z) v * ((a z).im-(b z).im) * f z ∂μ) := by
  obtain ⟨hi,he⟩ := h.along hu v hf
  have hl := hu.vint (hf.der_int v)
  constructor
  · have hm := congrArg RCLike.re he
    rw [map_neg, ← integral_re hl, ← integral_re hi] at hm
    simpa only [RCLike.re_to_complex, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, mul_comm, mul_assoc, mul_left_comm]
      using hm
  · have hm := congrArg RCLike.im he
    rw [map_neg, ← integral_im hl, ← integral_im hi] at hm
    simpa only [RCLike.im_to_complex, Complex.mul_im, Complex.mul_re, Complex.sub_im,
      Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_mul, zero_add, add_zero, mul_comm, mul_assoc, mul_left_comm]
      using hm

end EdgeJump
end

noncomputable section
namespace EdgeJump
open MeasureTheory Measure Filter Set Metric GeoCal
open scoped Topology
variable {O J : Set ℂ} {μ : Measure ℂ} {u a b n : ℂ → ℂ} {f : ℂ → ℝ}

lemma Simple.replace (hu : Simple u) (ha : Measurable a) (hJ : MeasurableSet J)
    (h : ∀ z ∈ J, a z ∈ range u) [DecidablePred (· ∈ J)] : Simple (J.piecewise a u) := by
  have hsub : range (J.piecewise a u) ⊆ range u := by
    rintro _ ⟨z,rfl⟩
    by_cases hz : z ∈ J
    · simpa [hz] using h z hz
    simp [hz]
  refine ⟨Measurable.piecewise hJ ha hu.meas, hu.finite.subset hsub, fun z => ?_⟩
  obtain ⟨w,hw⟩ := hsub (mem_range_self z)
  rw [← hw,hu.unit w]

theorem XY.calibrate (h : XY O (μ.restrict J) u a b n) (hu : Simple u) (hO : IsOpen O)
    (hJ : MeasurableSet J) (hfin : μ J < ⊤) (ha : Measurable a) (hb : Measurable b)
    (hn : Measurable n) (ht : ∀ z ∈ J, ‖n z‖=1 ∧ Trace u (a z) z (n z) ∧ Trace u (b z) z (-n z))
    (v : ℂ) (hv : ‖v‖ = 1) (p : ℂ → ℝ) (g : ℂ → ℂ → ℝ)
    (hl : ∀ x y, ‖x‖=1 → ‖y‖=1 → |p x - p y| ≤ g x y)
    (hf : Test O f) (hf' : ∀ z, |f z| ≤ 1) :
    ENNReal.ofReal |∫ z, p (u z) * fderiv ℝ f z v| ≤ ∫⁻ z in J, ENNReal.ofReal (g (a z) (b z)) ∂μ := by
  classical
  let ν := μ.restrict J
  let hν : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hfin.ne
  have hd : Integrable (fun z => dot (n z) v) ν := by
    refine (integrable_const (μ:=ν) (1:ℝ)).mono' ?_ ?_
    · exact ((show Continuous (fun w : ℂ => dot w v) by unfold dot; fun_prop).measurable.comp hn).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ:=μ) hJ] with z hz
      exact dot_bound (ht z hz).1 hv
  have hta := hu.replace ha hJ (fun z hz => hu.trace_range (ht z hz).1 (ht z hz).2.1)
  have htb := hu.replace hb hJ (fun z hz =>
    hu.trace_range (by simpa using (ht z hz).1) (ht z hz).2.2)
  let D : Context := ⟨O,hO,ν,hν,u,hu,_,_,hta,htb,_,hd,v,by
    filter_upwards [ae_restrict_mem (μ:=μ) hJ] with z hz
    exact ⟨n z,by simpa [hz] using ht z hz⟩⟩
  have e (q l : ℂ → ℝ) : (∫ z, D.jump q z * l z ∂D.μ) =
      ∫ z, dot (n z) v * (q (a z)-q (b z)) * l z ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=μ) hJ] with z hz
    simp only [D,Context.jump, piecewise_eq_of_mem _ _ _ hz]
  have hr : D.Rule Complex.re := by
    intro l htest
    rw [e]
    exact (h.components hu v htest).1
  have hi : D.Rule Complex.im := by
    intro l htest
    rw [e]
    exact (h.components hu v htest).2
  have he := Context.chain_rule hr hi p f hf
  change ENNReal.ofReal |∫ z, p (D.u z) * fderiv ℝ f z D.v| ≤ _
  rw [he, abs_neg, ← Real.norm_eq_abs]
  have hni := (Bdd.cpt hf.1.continuous hf.2.1).times' (D.jump_int p)
  apply (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans
  rw [ofReal_integral_eq_lintegral_ofReal hni.norm (Eventually.of_forall fun z => norm_nonneg _)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=μ) hJ] with z hz
  apply ENNReal.ofReal_le_ofReal
  have he' := hl (J.piecewise a u z) (J.piecewise b u z) (hta.unit z) (htb.unit z)
  simp only [D,Context.jump, Real.norm_eq_abs, abs_mul, piecewise_eq_of_mem _ _ _ hz] at he' ⊢
  calc
    _ ≤ 1 * |p (a z) - p (b z)| * 1 := by gcongr; exact dot_bound (ht z hz).1 hv; exact hf' z
    _ ≤ _ := by simpa using he'

lemma q_open (v : ℂ) : IsOpen (Q v) := by
  unfold Q sqn
  exact isOpen_lt (by fun_prop) continuous_const

theorem XY.cell (g : ℂ → ℂ → ℝ)
    (hg0 : ∀ x, ‖x‖=1 → g x x = 0)
    (hgn : ∀ x y, ‖x‖=1 → ‖y‖=1 → 0 ≤ g x y ∧ g x y = g y x)
    (hgt : ∀ x y z, ‖x‖=1 → ‖y‖=1 → ‖z‖=1 → g x z ≤ g x y + g y z)
    (x y v : ℂ) (hx : ‖x‖=1) (hy : ‖y‖=1) (hv : ‖v‖=1)
    (h : XY (Q v) (μ.restrict J) u a b n) (hu : Simple u)
    (hJ : MeasurableSet J) (hfin : μ J < ⊤) (ha : Measurable a) (hb : Measurable b)
    (hn : Measurable n) (ht : ∀ z ∈ J, ‖n z‖=1 ∧ Trace u (a z) z (n z) ∧ Trace u (b z) z (-n z))
    (hrim : ∃ t:ℝ,t<1/2 ∧ ∀ z∈Q v,t<sqn (star v*z) →
      u z = if 0<(star v*z).re then x else y) :
    ENNReal.ofReal (g x y) ≤ ∫⁻ z in J, ENNReal.ofReal (g (a z) (b z)) ∂μ := by
  let p := fun w => g w y
  have hl : ∀ w r, ‖w‖=1 → ‖r‖=1 → |p w-p r| ≤ g w r := by
    intro w r hw hr
    unfold p
    have h1 := hgt w r y hw hr hy
    have h2 := hgt r w y hr hw hy
    rw [(hgn r w hr hw).2] at h2
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨t,ht',hr⟩ := hrim
  have hr' : ∀ z ∈ Q v, t < sqn (star v*z) → p (u z) = if 0 < (star v*z).re then g x y else 0 := by
    intro z hz hm
    rw [hr z hz hm]
    split <;> simp [p,hg0 y hy]
  have hp := hu.bdd p
  have hlim := ENNReal.tendsto_ofReal ((tendsto_id.mono_left
    (nhdsWithin_le_nhds (a:=(1:ℝ)) (s:=Iio 1))).mul_const (g x y))
  simp only [id_eq,one_mul] at hlim
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
    with r hr1 hr0
  obtain ⟨l,hs,hc,hq,hb',hle⟩ := box_calibration v hv _ hp.meas
    (by simpa only [Real.norm_eq_abs] using hp.bound) (g x y) (hgn x y hx hy).1 t ht' hr' r hr0 hr1
  exact (ENNReal.ofReal_le_ofReal hle).trans
    (h.calibrate hu (q_open v) hJ hfin ha hb hn ht v hv p g hl ⟨hs,hc,hq⟩ hb')

end EdgeJump
end
noncomputable section
namespace EdgeJump
open MeasureTheory Measure Filter Set Metric GeoCal
open scoped Topology

def sing (z : ℂ) : ℂ := ((2 + (‖z‖ ^ 3)⁻¹ : ℝ) : ℂ)
lemma sing_meas : Measurable sing := by
  unfold sing
  fun_prop
lemma sing_norm (z : ℂ) : ‖sing z‖ = 2 + (‖z‖^3)⁻¹ := by
  rw [sing, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
lemma sing_gt (z : ℂ) : 1 < ‖sing z‖ := by
  rw [sing_norm]
  have : 0 ≤ (‖z‖^3)⁻¹ := by positivity
  linarith
lemma inQ {r : ℝ} (hr : r ≤ 1/2) : ball (0:ℂ) r ⊆ Q 1 := by
  intro z hz
  rw [mem_ball, dist_zero_right] at hz
  simp only [Q,sqn,mem_ofPred_eq,star_one,one_mul]
  exact (max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)).trans_lt (hz.trans_le hr)
lemma measureQ : 0 < volume (Q 1) :=
  (measure_ball_pos volume (0:ℂ) (by norm_num : (0:ℝ) < 1/2)).trans_le (measure_mono (inQ le_rfl))

lemma sing_zero : (∫ z in Q 1, ‖1 - sing z‖) = 0 := by
  apply integral_undef
  intro hi
  let I := ∫ z in Q 1, ‖1 - sing z‖
  have hI : 0 ≤ I := integral_nonneg (fun z => norm_nonneg _)
  let r := min (1/2) (Real.pi / (I+1))
  have hr : 0 < r := by unfold r; positivity
  have hin : ball (0:ℂ) r ⊆ Q 1 := inQ (min_le_left _ _)
  have hb : (∫ z in ball (0:ℂ) r, (r^3)⁻¹) = Real.pi / r := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Complex.volume_ball, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]
    change r^2 * Real.pi * (r^3)⁻¹ = Real.pi/r
    field_simp
  have hl : Real.pi/r ≤ I := by
    rw [← hb]
    apply le_trans _ (setIntegral_mono_set hi (Eventually.of_forall fun z => norm_nonneg _)
      (Eventually.of_forall hin))
    apply integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) (hi.mono_measure
      (Measure.restrict_mono hin le_rfl))
    have h0 : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae h0] with z hz hz'
    rw [mem_ball, dist_zero_right] at hz
    have hl := norm_sub_norm_le (sing z) 1
    rw [norm_sub_rev, sing_norm, norm_one] at hl
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz'
    have he : (r^3)⁻¹ ≤ (‖z‖^3)⁻¹ := by gcongr
    linarith
  have hu : r ≤ Real.pi/(I+1) := min_le_right _ _
  have ha := (div_le_iff₀ hr).mp hl
  have hb' := (le_div_iff₀ (by positivity : 0 < I+1)).mp hu
  nlinarith

lemma sing_impossible (u : ℂ → ℂ) (hu : ∀ z, ‖u z‖ = 1)
    (he : ∀ᵐ z ∂(volume.restrict (Q 1)), u z = sing z) : False := by
  have hν : (volume.restrict (Q 1)) ≠ 0 := by
    intro hh
    have e := congrArg (fun μ : Measure ℂ => μ univ) hh
    simp [measureQ.ne'] at e
  have : NeZero (volume.restrict (Q 1)) := ⟨hν⟩
  obtain ⟨z,hz⟩ := he.exists
  exact (sing_gt z).ne (by rw [← hz,hu])

lemma test_zero {O : Set ℂ} {f : ℂ → ℝ} (hf : Test O f) (v : ℂ) :
    (∫ z, fderiv ℝ f z v) = 0 := by
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
    (f:=fun _ : ℂ => (1:ℝ)) (g:=f) (v:=v) (by simp)
    (by simpa using hf.der_int v)
    (by simpa using hf.1.continuous.integrable_of_hasCompactSupport (μ:=volume) hf.2.1)
    (fun _ _ => differentiableAt_const _) (fun z _ => hf.1.differentiable nz z)
  simpa using hh

lemma test_xy_zero {O : Set ℂ} {f : ℂ → ℝ} (hf : Test O f) :
    (∫ z, (dx f z:ℂ)) = 0 ∧ (∫ z, (dy f z:ℂ)) = 0 := by
  simp only [fun z => (fxy hf.1 z).1, fun z => (fxy hf.1 z).2, integral_complex_ofReal,
    test_zero hf, Complex.ofReal_zero, and_self]
end EdgeJump
end

open EdgeJump

set_option maxHeartbeats 2000000 in
theorem Conjectures.Cuts.Refutec7f5db1c0a1c5b4c6ca0a64a : ¬ (by
 classical
 exact (let lengthLaw := fun (H : MeasureTheory.Measure ℂ) => ∀ A : Set ℂ,  H A = ⨆ ε : {r : ℝ // 0 < r}, sInf {p : ENNReal | ∃ U : ℕ → Set ℂ, ∃ r : ℕ → ℝ,   A ⊆ (⋃ i, U i) ∧ p = (∑' i, ENNReal.ofReal (r i)) ∧   ∀ i, 0 ≤ r i ∧ r i ≤ ε.val ∧ ∀ x ∈ U i, ∀ y ∈ U i, ‖x-y‖ ≤ r i}
(∃! H, lengthLaw H) ∧ ∀ H₁, lengthLaw H₁ →
let dx := fun (f : ℂ → ℝ) z => deriv (fun t : ℝ => f (z+(t:ℂ))) 0
let dy := fun (f : ℂ → ℝ) z => deriv (fun t : ℝ => f (z+Complex.I*(t:ℂ))) 0
let lam := fun z : ℂ => 2/(1+‖z‖^2)
let ax : ℂ → ℝ := fun z : ℂ => 2*z.im/(1+‖z‖^2)
let ay : ℂ → ℝ := fun z : ℂ => -2*z.re/(1+‖z‖^2)
let tr := fun (u : ℂ → ℂ) (a z n : ℂ) => Filter.Tendsto
 (fun r : ℝ => (∫ w in {w ∈ Metric.ball z r | (star n*(w-z)).re > 0}, ‖u w-a‖)/r^2)
 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
let Fld := (ℂ → ℂ) × Set ℂ × (ℂ → ℂ) × (ℂ → ℂ) × (ℂ → ℂ)
let u := fun F : Fld => F.1
let J := fun F : Fld => F.2.1
let a := fun F : Fld => F.2.2.1
let b := fun F : Fld => F.2.2.2.1
let n := fun F : Fld => F.2.2.2.2
let field := fun (O:Set ℂ) (φ:ℂ → ℝ) (F:Fld) => Measurable (u F) ∧ (∀ z, ‖u F z‖ = 1) ∧ MeasurableSet (J F) ∧
 Measurable (a F) ∧ Measurable (b F) ∧ Measurable (n F) ∧
 J F = {z ∈ O | ∃ A B N : ℂ, ‖A‖ = 1 ∧ ‖B‖ = 1 ∧ ‖N‖ = 1 ∧ A ≠ B ∧ tr (u F) A z N ∧ tr (u F) B z (-N)} ∧
 (∀ z ∈ J F, ‖a F z‖ = 1 ∧ ‖b F z‖ = 1 ∧ ‖n F z‖ = 1 ∧ a F z ≠ b F z ∧
  tr (u F) (a F z) z (n F z) ∧ tr (u F) (b F z) z (-n F z)) ∧
 (∃ q : ℕ → ℝ → ℂ, ∃ C : ℕ → NNReal, (∀ k, LipschitzOnWith (C k) (q k) (Set.Icc (0:ℝ) 1)) ∧
  H₁ (J F \ {z | ∃ k, z ∈ q k '' Set.Icc (0:ℝ) 1}) = 0) ∧
 ∀ f : ℂ → ℝ, ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) f → HasCompactSupport f → tsupport f ⊆ O →
 let vx := fun z => (a F z-b F z)*(n F z).re*(f z:ℂ)
 let vy := fun z => (a F z-b F z)*(n F z).im*(f z:ℂ)
 MeasureTheory.Integrable vx (H₁.restrict (J F)) ∧ MeasureTheory.Integrable vy (H₁.restrict (J F)) ∧
 (∫ z : ℂ, u F z*(dx f z:ℂ)) = (∫ z : ℂ, 6*Complex.I*((-dy φ z):ℂ)*u F z*(f z:ℂ))-(∫ z in J F, vx z ∂H₁) ∧
 (∫ z : ℂ, u F z*(dy f z:ℂ)) = (∫ z : ℂ, 6*Complex.I*(dx φ z:ℂ)*u F z*(f z:ℂ))-(∫ z in J F, vy z ∂H₁)
let loc:=field Set.univ (fun z=>Real.log (lam z))
let theta := fun (F : Fld) z => Real.arccos ((star (a F z)*b F z).re)/6
let omega := fun t : ℝ => if t = 0 then 0 else t*Real.log (Real.exp 1/t)
let inv := fun (v : ℂ → ℂ) w => if w = 0 then 1 else (w/(‖w‖:ℂ))^12*v w⁻¹
let admissible := fun F : Fld => loc F ∧
 MeasureTheory.Integrable (fun z => omega (theta F z)*lam z) (H₁.restrict (J F)) ∧
 ∃ G : Fld, loc G ∧ u G = inv (u F) ∧
 MeasureTheory.Integrable (fun z => omega (theta G z)*lam z) (H₁.restrict (J G))
let length := fun A : Set ℂ => ∫⁻ z in A, ENNReal.ofReal (lam z) ∂H₁
let mass := fun (F : Fld) A => ∫⁻ z in J F ∩ A, ENNReal.ofReal (theta F z*lam z) ∂H₁
let weight := fun (F : Fld) A => ∫⁻ z in J F ∩ A, ENNReal.ofReal (omega (theta F z)*lam z) ∂H₁
let cost := fun F : Fld => (weight F Set.univ).toReal
let minimum := fun F : Fld => admissible F ∧ ∀ G : Fld, admissible G → cost F ≤ cost G
let ell := fun (F : Fld) (V : Set ℂ) t => length {z ∈ J F ∩ V | t < theta F z}
let small := fun (F : Fld) (V : Set ℂ) t => mass F {z ∈ V | theta F z ≤ t}

let unit:=fun x:ℂ => ‖x‖=1
let dens:=fun g:ℂ → ℂ → ℂ → ℝ =>
 Continuous (fun p:ℂ × ℂ × ℂ => g p.1 p.2.1 p.2.2) ∧
 ∃ C:ℝ, 0<C ∧ ∀ x y v, unit x → unit y → unit v →
  0≤g x y v ∧ g x y v≤C*omega (Real.arccos ((star x*y).re)/6) ∧
  g x y v=g y x v ∧ g x y v=g x y (-v)
let charge:=fun (g:ℂ → ℂ → ℂ → ℝ) (F:Fld) =>
 ∫ z in J F, g (a F z) (b F z) (n F z)*lam z ∂H₁

 let angle:=fun x y:ℂ=>Real.arccos ((star x*y).re)/6
 let sqn:=fun x:ℂ=>max |x.re| |x.im|
 let Q:=fun e:ℂ=>{z:ℂ|sqn (star e*z)<1/2}
 let top:Filter ℕ:=Filter.atTop
 ∀ g,dens g →
 (∀ x y v w, unit x → unit y → unit v → unit w →
  g (w^6*x) (w^6*y) (w*v)=g x y v) →
 (∃ c:ℝ,0<c ∧ ∀ x y v,unit x → unit y → unit v → c*omega (angle x y)≤g x y v) →
 let energy:=fun (φ:ℂ → ℝ) (F:Fld)=>∫⁻ z in J F,
   ENNReal.ofReal (g (a F z) (b F z) (n F z)*Real.exp (φ z)) ∂H₁
 let cell:=∀ x y v,unit x → unit y → unit v → ∀ F,field (Q v) 0 F →
  (Set.range (u F)).Finite → H₁ (J F)<⊤ →
  (∃ t:ℝ,t<1/2 ∧ ∀ z∈Q v,t<sqn (star v*z) →
    u F z = if 0<(star v*z).re then x else y) →
  ENNReal.ofReal (g x y v)≤energy 0 F
 let cv:=fun (P:ℕ → Fld) (f:ℂ → ℂ)=>Filter.Tendsto (fun i=>∫ z in Q 1,‖u (P i) z-f z‖) top (nhds 0)
 let lsc:=fun φ:ℂ → ℝ=>∀ P:ℕ → Fld,(∀ i,field (Q 1) φ (P i)) →
   ∀ f:ℂ → ℂ,Measurable f → cv P f → Filter.liminf (fun i=>energy φ (P i)) top<⊤ →
   ∃ F,field (Q 1) φ F ∧ (∀ᵐ z ∂(MeasureTheory.volume.restrict (Q 1)),u F z=f z) ∧
    energy φ F≤Filter.liminf (fun i=>energy φ (P i)) top
 let sm:=fun φ:ℂ → ℝ=>ContDiff ℝ (WithTop.some (⊤:WithTop ℕ)) φ
 ((∃ φ,sm φ ∧ lsc φ) → cell) ∧
 (cell → (∀ φ,sm φ → lsc φ ∧ ∀ P:ℕ → Fld,(∀ i,field (Q 1) φ (P i)) →
   (⨆ i,energy φ (P i))<⊤ → ∃ l:ℕ → ℕ,∃ F,StrictMono l ∧ field (Q 1) φ F ∧ cv (P ∘ l) (u F)) ∧
 let best:=fun F=>admissible F ∧ ∀ G,admissible G → charge g F≤charge g G
 let ratio:=fun (x v:ℂ) (h:ℝ)=>g x (Complex.exp (6*Complex.I*(h:ℂ))*x) v/omega h
 let right:=nhdsWithin (0:ℝ) (Set.Ioi 0)
 let R:=sSup {r:ℝ|∃ x v,unit x ∧ unit v ∧
  r=Filter.limsup (ratio x v) right/Filter.liminf (ratio x v) right}
 (∃ F,best F) ∧ 1≤R ∧
 ∀ d:ℝ,0<d → 2*d*Real.log R<1 →
 (∃ C:ℝ,∀ F,best F → (∫⁻ z in J F,ENNReal.ofReal
   (lam z*omega (theta F z)*Real.exp (d*Real.log (Real.log (Real.exp 1/theta F z))^2)) ∂H₁)≤ENNReal.ofReal C) ∧
 ∀ V:Set ℂ,IsOpen V → V.Nonempty → ∃ c:ℝ,0<c ∧ ∀ᶠ (T:ℝ) in Filter.atTop,∀ F,best F →
   ENNReal.ofReal (c*T*Real.exp (d*Real.log T^2))≤ell F V (Real.exp (-T))))) := by
  classical
  intro H
  obtain ⟨μ,hμ,_⟩ := H.1
  have h := H.2 μ hμ
  clear H
  extract_lets dx dy lam ax ay tr Fld u J a b n field loc theta omega inv admissible
    length mass weight cost minimum ell small unit dens charge angle sqn Q top cv sm right at h
  obtain ⟨g,hgc,hg0,hgn,hgt,hgw,c,C,hc,hC,hbounds⟩ := GeoCal.density_exists
  let G := fun x y (_ : ℂ) => g x y
  have hG : dens G :=
    ⟨hgc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)),
      C,hC,fun x y _ hx hy _ =>
        ⟨(hgn x y hx hy).1,(hbounds x y hx hy).2,(hgn x y hx hy).2,rfl⟩⟩
  have hs := h G hG (fun x y _ w hx hy _ hw => hgw x y w hx hy hw)
    ⟨c,hc,fun x y _ hx hy _ => (hbounds x y hx hy).1⟩
  clear h
  extract_lets energy cell lsc at hs
  have dx0 : ∀ z, dx 0 z = 0 := by simp [dx]
  have dy0 : ∀ z, dy 0 z = 0 := by simp [dy]
  have hc' : cell := by
    intro x y v hx hy hv F hF hfin hlen hrim
    obtain ⟨hu,hunit,hJ,ha,hb,hn,_,ht,_,hw⟩ := hF
    have hxy : XY (Q v) (μ.restrict (J F)) (u F) (a F) (b F) (n F) := by
      intro f hf
      have hh := hw f hf.1 hf.2.1 hf.2.2
      simp only [dx0,dy0,neg_zero,Complex.ofReal_zero,mul_zero,zero_mul,
        MeasureTheory.integral_zero,zero_sub] at hh
      exact hh
    have ht' : ∀ z ∈ J F, ‖n F z‖=1 ∧ Trace (u F) (a F z) z (n F z) ∧
        Trace (u F) (b F z) z (-n F z) := by
      intro z hz
      exact ⟨(ht z hz).2.2.1,(ht z hz).2.2.2.2⟩
    have hcal := XY.cell g hg0 hgn hgt x y v hx hy hv hxy ⟨hu,hfin,hunit⟩
      hJ hlen ha hb hn ht' hrim
    simpa only [energy,G,Pi.zero_apply,Real.exp_zero,mul_one] using! hcal
  have hl : lsc 0 := (hs.2 hc').1 0 contDiff_const |>.1
  let F₀ : Fld := (fun _ => 1, ∅, fun _ => 1, fun _ => 1, fun _ => 1)
  have hF₀ : field (Q 1) 0 F₀ := by
    refine ⟨measurable_const,fun z => norm_one,MeasurableSet.empty,measurable_const,
      measurable_const,measurable_const,?_,?_,?_,?_⟩
    · have h1 : Simple (u F₀) := ⟨measurable_const,Set.finite_range_const,fun _ => norm_one⟩
      ext z
      constructor
      · intro hz
        exact False.elim hz
      · rintro ⟨_,A,B,N,_,_,hN,hne,hA,hB⟩
        obtain ⟨x,hx⟩ := h1.trace_range hN hA
        obtain ⟨y,hy⟩ := h1.trace_range (by simpa using hN) hB
        exact False.elim (hne (hx.symm.trans hy))
    · intro z hz
      exact False.elim hz
    · refine ⟨fun _ _ => 0,fun _ => 0,fun _ => (LipschitzWith.const _).lipschitzOnWith,?_⟩
      simp [F₀,J]
    · intro f hsf hcf hqf
      have hh := test_xy_zero (f:=f) (O:=Q 1) ⟨hsf,hcf,hqf⟩
      change (∫ z, (dx f z:ℂ)) = 0 ∧ (∫ z, (dy f z:ℂ)) = 0 at hh
      simp [F₀,u,J,a,b,n,dx0,dy0,hh]
  have hcv : cv (fun _ => F₀) sing := by
    change Filter.Tendsto (fun _ : ℕ => ∫ z in GeoCal.Q 1, ‖1-sing z‖)
      Filter.atTop (nhds 0)
    simp only [sing_zero]
    exact tendsto_const_nhds
  have he : energy 0 F₀ = 0 := by simp [energy,F₀,J]
  have hb' : Filter.liminf (fun _ : ℕ => energy 0 F₀) top < ⊤ := by
    simp [he,top]
  obtain ⟨F,hF,hae,_⟩ := hl (fun _ => F₀) (fun _ => hF₀) sing sing_meas hcv hb'
  exact sing_impossible (u F) hF.2.1 hae
