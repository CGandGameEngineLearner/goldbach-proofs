import Mathlib
import Conjectures.Oeis.KimberlingDigitApproximation.Profiles

/-! Positivity on the logarithmic period gives the adjoint dilation equation. -/
namespace DigitRank
noncomputable section
open Real
open scoped InnerProductSpace

/-- Translating separate periodic summands preserves their mean. -/
private theorem shift_integral {q : ℝ → ℝ} {T : ℝ} (h : Function.Periodic q T) (a d : ℝ) :
    (∫ x in a..a+T, q (x+d)) = ∫ x in a..a+T, q x := by
  rw [intervalIntegral.integral_comp_add_right,add_right_comm a T d]
  exact h.intervalIntegral_add_eq _ _

theorem zero_flux {T : ℝ} (hT : 0 < T) (p q r : ℝ → ℝ) (hp : Continuous p)
    (hq : Continuous q) (hr : Continuous r)
    (h₁ : Function.Periodic q T) (h₂ : Function.Periodic r T)
    (hz : ∀ t, p t + q t + r t = 0) (b c : ℝ)
    (hn : ∀ t, 0 ≤ p t + q (t+b) + r (t+c)) (a : ℝ) :
    p a + q (a+b) + r (a+c) = 0 := by
  have add (v w : ℝ → ℝ) (hv : Continuous v) (hw : Continuous w) :
      (∫ x in a..a+T, p x + v x + w x) =
      (∫ x in a..a+T, p x) + (∫ x in a..a+T, v x) + ∫ x in a..a+T, w x := by
    rw [intervalIntegral.integral_add ((show Continuous (fun t => p t + v t) from hp.add hv).intervalIntegrable _ _) (hw.intervalIntegrable _ _),
      intervalIntegral.integral_add (hp.intervalIntegrable _ _) (hv.intervalIntegrable _ _)]
  have hv := hq.comp (continuous_id.add (continuous_const (y:=b)))
  have hw := hr.comp (continuous_id.add (continuous_const (y:=c)))
  apply le_antisymm _ (hn a)
  by_contra! hx
  have hab := lt_add_of_pos_right a hT
  have h : 0 < ∫ t in a..a+T, p t + q (t+b) + r (t+c) :=
    intervalIntegral.integral_pos hab ((hp.add hv).add hw).continuousOn
      (fun t _ => hn t) ⟨a,⟨le_rfl,hab.le⟩,hx⟩
  rw [add (fun t => q (t+b)) (fun t => r (t+c)) hv hw,
    shift_integral h₁, shift_integral h₂, ← add q r hq hr] at h
  simp only [hz,intervalIntegral.integral_zero,lt_self_iff_false] at h

def mass (s t : ℝ) : ℝ := exp (s*t)

theorem mass.add (s x y : ℝ) : mass s (x+y) = mass s x * mass s y := by
  rw [mass, mul_add, exp_add]
  rfl

theorem mass.pos (s t : ℝ) : 0 < mass s t := exp_pos _

def flux (s : ℝ) (F U : ℝ → ℂ) (d t : ℝ) : ℝ :=
  mass s t * ⟪F (exp t), U (exp t/d)⟫_ℝ

theorem flux.cont {F U : ℝ → ℂ} (s : ℝ) (hf : Continuous F) (hu : Continuous U)
    (d : ℝ) : Continuous (flux s F U d) := by
  unfold flux mass
  fun_prop

theorem flux.periodic {F U : ℝ → ℂ} {z : ℂ} {s k : ℝ} (hk : 1 < k)
    (hs : mass s (log k) * ‖z‖^2 = 1)
    (hf : ∀ x, F (k*x) = z * F x) (hu : ∀ x, U (k*x) = z * U x) (d : ℝ) :
    Function.Periodic (flux s F U d) (log k) := by
  have rot (u v : ℂ) : ⟪z*u, z*v⟫_ℝ = ‖z‖^2 * ⟪u,v⟫_ℝ := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← mul_add z, norm_mul, norm_mul, norm_mul]
    ring
  intro t
  unfold flux
  rw [mass.add,exp_add,exp_log (zero_lt_one.trans hk),mul_comm (exp t),mul_div_assoc,
    hf,hu,rot,← mul_assoc, mul_assoc (mass s t),hs,mul_one]

theorem flux.forward (F U : ℝ → ℂ) (s t : ℝ) {d : ℝ} (hd : 0 < d) :
    flux s F U d (t+log d) =
      mass s t * ⟪mass s (log d) • F (d * exp t), U (exp t)⟫_ℝ := by
  unfold flux
  rw [mass.add,exp_add,exp_log hd,mul_div_cancel_right₀ _ hd.ne',
    mul_comm (exp t),real_inner_smul_left,mul_assoc]

end
end DigitRank

/-! Passing from a backward equation to its forward equation on a scaling limit. -/
namespace DigitRank
noncomputable section
open Real
open scoped InnerProductSpace

def dual (s : ℝ) (F : ℝ → ℂ) (x : ℝ) :=
  F x + mass s (log 2) • F (2*x) + mass s (log 3) • F (3*x)

variable {F : ℝ → ℂ} {s k : ℝ} {z : ℂ}

theorem Shape.dual_eq (h : Shape F) (s x : ℝ) :
    dual s F x + dual s F (x/2) + dual s F (x/3) = 0 := by
  have h₂ := h.eqn (2*x)
  have h₃ := h.eqn (3*x)
  rw [mul_div_assoc, mul_div_assoc] at h₂ h₃
  have a := congrArg (fun y : ℂ => mass s (log 2) • y) h₂
  have b := congrArg (fun y : ℂ => mass s (log 3) • y) h₃
  simp only [smul_add,smul_zero] at a b
  unfold dual
  linear_combination h.eqn x + a + b

theorem Shape.adjoint (h : Shape F) (hk : 1 < k)
    (hs : mass s (log k) * ‖z‖^2 = 1)
    (hf : ∀ x, F (k*x) = z * F x) {x : ℝ} (hx : 0 < x) : dual s F x = 0 := by
  let U := dual s F
  let p := flux s F U
  have hc : Continuous U := by
    have := h.cont
    unfold U dual
    fun_prop
  have hu (t : ℝ) : U (k*t) = z * U t := by
    simp only [U,dual,mul_left_comm (2:ℝ) k,mul_left_comm (3:ℝ) k,hf,Complex.real_smul]
    ring
  have zero (t : ℝ) : p 1 t + p 2 t + p 3 t = 0 := by
    simp only [p,U,flux,div_one,← mul_add,← inner_add_right,h.dual_eq,inner_zero_right,mul_zero]
  have square (t : ℝ) : p 1 t + p 2 (t+log 2) + p 3 (t+log 3) =
      mass s t * ‖U (exp t)‖^2 := by
    unfold p
    rw [flux.forward F U s t (by norm_num : (0:ℝ) < 2),
      flux.forward F U s t (by norm_num : (0:ℝ) < 3), flux,div_one,← mul_add,← mul_add,
      ← inner_add_left,← inner_add_left,← real_inner_self_eq_norm_sq]
    rfl
  have hn (t : ℝ) : 0 ≤ p 1 t + p 2 (t+log 2) + p 3 (t+log 3) := by
    rw [square]
    exact mul_nonneg (mass.pos _ _).le (sq_nonneg _)
  have hp := flux.cont s h.cont hc
  have hh := flux.periodic hk hs hf hu
  have hz := zero_flux (log_pos hk) _ _ _ (hp 1) (hp 2) (hp 3) (hh 2) (hh 3)
    zero _ _ hn (log x)
  rw [square,exp_log hx] at hz
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (mass.pos _ _).ne'))

theorem Shape.forward (h : Shape F) (hk : 1 < k) (hz : 1 < ‖z‖)
    (hf : ∀ x, F (k*x) = z * F x) :
    ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ ∀ x, 0 < x → F x + a*F (2*x) + b*F (3*x) = 0 := by
  let s := -log (‖z‖^2) / log k
  have hs : mass s (log k) * ‖z‖^2 = 1 := by
    have h₁ : 0 < ‖z‖^2 := pow_pos (zero_lt_one.trans hz) _
    rw [mass,show s * log k = -log (‖z‖^2) from div_mul_cancel₀ _ (log_pos hk).ne',
      exp_neg, exp_log h₁, inv_mul_cancel₀ h₁.ne']
  refine ⟨mass s (log 2),mass s (log 3),Complex.ofReal_ne_zero.mpr (mass.pos _ _).ne',
    Complex.ofReal_ne_zero.mpr (mass.pos _ _).ne',fun x hx => ?_⟩
  simpa only [dual,Complex.real_smul] using h.adjoint hk hs hf hx

end
end DigitRank

/-! Two simultaneous dilation eigenvalues from a single scaling limit. -/
namespace DigitRank
noncomputable section

variable {F : ℝ → ℂ} {k : ℝ} {z a b : ℂ}

private def shiftDiff (F : ℝ → ℂ) (r : ℂ) (x : ℝ) := F (2*x) - r*F x

private theorem shift_shape (h : Shape F) (r : ℂ) : Shape (shiftDiff F r) := by
  constructor
  · have := h.cont
    unfold shiftDiff
    fun_prop
  · have ha : Translates (fun x => F (2*x)) := by
      simpa using h.shifts.dilate 2 (by decide)
    have he : shiftDiff F r = (fun x => F (2*x)) + (-r) • F := by
      ext1
      simp [shiftDiff,sub_eq_add_neg]
    rw [he]
    exact ha.add (h.shifts.smul _)
  · intro x
    have hh := h.eqn (2*x)
    rw [mul_div_assoc,mul_div_assoc] at hh
    unfold shiftDiff
    linear_combination hh - r * h.eqn x

private theorem shift_relation (h : Shape F)
    (fwd : ∀ x, 0 < x → F x + a * F (2*x) + b * F (3*x) = 0) {x : ℝ} (hx : 0 < x) :
    a * F (2*(2*x)) + (1+a-b) * F (2*x) + F x = 0 := by
  have eq := h.eqn (3*(2*x))
  rw [show 3*(2*x)/2 = 3*x by ring, show 3*(2*x)/3 = 2*x by ring] at eq
  linear_combination fwd _ hx + fwd (2*x) (by positivity) - b * eq

def Eigen (F : ℝ → ℂ) (d : ℝ) (w : ℂ) : Prop :=
  ∀ x, 0 < x → F (d*x) = w * F x

private theorem select_two (h : Shape F) (hn : Alive F) (ha : a ≠ 0)
    (hf : ∀ x, 0 < x → F x + a * F (2*x) + b * F (3*x) = 0) :
    ∃ G, Shape G ∧ Alive G ∧
      (∀ x, 0 < x → G x + a * G (2*x) + b * G (3*x) = 0) ∧ ∃ w, Eigen G 2 w := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (discrim a (1+a-b) 1) (by decide : 0 < 2)
  obtain ⟨r,hr⟩ := exists_quadratic_eq_zero ha ⟨v,by rw [←hv,sq]⟩
  by_cases hg : Alive (shiftDiff F r)
  · refine ⟨_,shift_shape h r,hg,?_, -(a*r+(1+a-b))/a,?_⟩
    · intro x hx
      have hv' := hf (2*x) (by positivity)
      rw [mul_left_comm (3:ℝ) 2] at hv'
      unfold shiftDiff
      linear_combination hv' - r * hf _ hx
    · intro x hx
      rw [div_mul_eq_mul_div, eq_div_iff ha]
      unfold shiftDiff
      linear_combination shift_relation h hf hx - F x * hr
  · refine ⟨_,h,hn,hf,r,fun x hx => sub_eq_zero.mp ?_⟩
    by_contra ne
    exact hg ⟨x,hx,ne⟩

theorem Shape.select (h : Shape F) (hn : Alive F) (hk : 1 < k)
    (hz : 1 < ‖z‖) (hf : ∀ x, F (k*x) = z * F x) :
    ∃ G, Shape G ∧ Alive G ∧ (∃ w, Eigen G 2 w) ∧ ∃ v, Eigen G 3 v := by
  obtain ⟨a,b,ha,hb,hg⟩ := h.forward hk hz hf
  obtain ⟨G,hG,hn',h',w,hw⟩ := select_two h hn ha hg
  refine ⟨G,hG,hn',⟨w,hw⟩,-(1+a*w)/b,?_⟩
  intro x hx
  rw [div_mul_eq_mul_div, eq_div_iff hb]
  have e := h' _ hx
  rw [hw _ hx] at e
  linear_combination e

end
end DigitRank

/-! The two dilation factors generate a dense multiplicative subgroup. -/
namespace DigitRank
noncomputable section
open Real

theorem log_ratio : Irrational (log 2 / log 3) := by
  rintro ⟨q,hq⟩
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₃ : 0 < log 3 := log_pos (by norm_num)
  have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, div_eq_div_iff hd.ne' h₃.ne'] at hq
  have hp : (0:ℝ) < q.num := pos_of_mul_pos_left (hq ▸ mul_pos h₂ hd) h₃.le
  let m := q.num.toNat
  have hm : (m:ℝ) = q.num := by
    have ht : (0:ℤ) < q.num := by exact_mod_cast hp
    exact_mod_cast Int.toNat_of_nonneg ht.le
  rw [← hm, mul_comm (log 2)] at hq
  have eq := congrArg exp hq
  rw [exp_nat_mul,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 3),
    exp_log (by norm_num : (0:ℝ) < 2)] at eq
  have he : 3^m = (2:ℕ)^q.den := by exact_mod_cast eq
  have h : 2 ∣ (3:ℕ)^m := he.symm ▸ dvd_pow_self 2 q.den_ne_zero
  exact (by decide : ¬ 2 ∣ (3:ℕ)) (Nat.prime_two.dvd_of_dvd_pow h)

variable {F : ℝ → ℂ} {d : ℝ} {z : ℂ}

theorem Alive.ne_eigen (ha : Alive F) (hd : 0 < d) (h : Eigen F d z) : z ≠ 0 := by
  obtain ⟨x,hx,hn⟩ := ha
  intro h₀
  have eq := h (x/d) (div_pos hx hd)
  rw [mul_div_cancel₀ _ hd.ne',h₀,zero_mul] at eq
  exact hn eq

def spectrum (F : ℝ → ℂ) : AddSubgroup ℝ := by
  refine ⟨⟨⟨{t | ∃ z : ℂ, z ≠ 0 ∧ Eigen F (exp t) z},?_⟩,?_⟩,?_⟩
  · rintro a b ⟨z,hz,h⟩ ⟨w,hw,g⟩
    refine ⟨z*w,mul_ne_zero hz hw,fun x hx => ?_⟩
    rw [exp_add,mul_assoc,h _ (mul_pos (exp_pos _) hx),g _ hx,mul_assoc]
  · exact ⟨1,one_ne_zero,by intro x _; simp⟩
  · rintro a ⟨z,hz,h⟩
    refine ⟨z⁻¹,inv_ne_zero hz,fun x hx => ?_⟩
    have he := h (exp (-a)*x) (by positivity)
    rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul] at he
    rw [he,inv_mul_cancel_left₀ hz]

def CharacterLaw (F : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, 0 < x → ∀ y : ℝ, 0 < y → F (x*y)*F 1 = F x * F y

theorem continuous_character (h : Continuous F) (ha : Alive F)
    (h₂ : ∃ z, Eigen F 2 z) (h₃ : ∃ z, Eigen F 3 z) : CharacterLaw F := by
  have aux (t : ℝ) (ht : 0 < t) (e : ∃ z, Eigen F t z) : log t ∈ spectrum F := by
    obtain ⟨z,hz⟩ := e
    exact ⟨z,ha.ne_eigen ht hz,by rwa [exp_log ht]⟩
  have hd : Dense (spectrum F : Set ℝ) :=
    (dense_addSubgroupClosure_pair_iff.mpr log_ratio).mono
      (show AddSubgroup.closure {log 2,log 3} ≤ spectrum F by
        rw [AddSubgroup.closure_le]
        exact Set.pair_subset_iff.mpr ⟨aux _ (by norm_num) h₂,aux _ (by norm_num) h₃⟩)
  intro x hx y hy
  have hh : ∀ t : ℝ, F (exp t * y)*F 1 = F (exp t)*F y := by
    let S := {t | F (exp t * y)*F 1 = F (exp t)*F y}
    have hc : IsClosed S := by
      apply isClosed_eq <;> fun_prop
    have hm : (spectrum F : Set ℝ) ⊆ S := by
      rintro t ⟨z,_,he⟩
      have hr := he 1 one_pos
      rw [mul_one] at hr
      dsimp [S]
      rw [he y hy,hr]
      ring
    exact fun t => closure_minimal hm hc (hd t)
  simpa only [exp_log hx] using hh (log x)

theorem CharacterLaw.ne (h : CharacterLaw F) (ha : Alive F)
    {x : ℝ} (hx : 0 < x) : F x ≠ 0 := by
  obtain ⟨u,hu,hn⟩ := ha
  have h₁ : F 1 ≠ 0 := (mul_ne_zero_iff.mp ((h u hu u hu).symm ▸ mul_ne_zero hn hn)).2
  intro he
  have eq := h x hx (u/x) (div_pos hu hx)
  rw [mul_div_cancel₀ _ hx.ne',he,zero_mul] at eq
  exact mul_ne_zero hn h₁ eq

end
end DigitRank

/-! Derivative of a continuous character, by translating an antiderivative. -/
namespace DigitRank
noncomputable section
open Real Filter Topology

variable {g F : ℝ → ℂ}

theorem smooth_character (hc : Continuous g) (hn : g 0 ≠ 0)
    (he : ∀ x y : ℝ, g (x+y) * g 0 = g x * g y) :
    ∃ c : ℂ, ∀ x : ℝ, HasDerivAt g (c*g x) x := by
  let I := fun u => ∫ x in (0:ℝ)..u, g x
  have hI (u : ℝ) : HasDerivAt I (g u) u :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  obtain ⟨a,ha⟩ : ∃ a, I a ≠ 0 := by
    by_contra! h
    have hz : I = fun _ => 0 := funext h
    have ht := hI 0
    rw [hz] at ht
    exact hn (ht.unique (hasDerivAt_const _ _))
  have hg : g = fun x => (I (a+x)-I x) * g 0 / I a := by
    ext1 x
    rw [eq_div_iff ha]
    unfold I
    rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have tr := intervalIntegral.integral_comp_add_right (a:=0) (b:=a) g x
    rw [zero_add] at tr
    rw [← tr,← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t _
    simp [he,mul_comm]
  refine ⟨(g a - g 0)/I a,fun x => ?_⟩
  have hshift : HasDerivAt (fun t => I (a+t)) (g (a+x)) x := by
    have H := (hI (a+x)).scomp x ((hasDerivAt_id' x).const_add a)
    rw [one_smul] at H
    exact H
  have h := (((hshift.sub (hI x)).mul_const (g 0)).div_const (I a))
  have eq : (g (a+x)-g x)*g 0/I a = (g a - g 0)/I a * g x := by
    rw [sub_mul,he]
    ring
  rw [eq] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall (congrFun hg))

theorem real_rate {r : ℝ} (hg : ∀ t : ℝ, HasDerivAt g ((r : ℂ)*g t) t) (t : ℝ) :
    g t = ↑(exp (r*t)) * g 0 := by
  let f (y : ℝ) := g y * ↑(exp (-r*y))
  have h (x : ℝ) : HasDerivAt f 0 x := by
    have h' := (((hasDerivAt_id' x).const_mul (-r)).exp).ofReal_comp
    have h := (hg x).mul h'
    convert h using 1
    push_cast
    ring
  have eq := is_const_of_deriv_eq_zero (f:=f) (fun x => (h x).differentiableAt)
    (fun x => (h x).deriv) t 0
  simp only [f,mul_zero,exp_zero,Complex.ofReal_one,inv_one,mul_one,neg_mul,exp_neg,Complex.ofReal_inv] at eq
  rw [mul_inv_eq_iff_eq_mul₀ (by exact_mod_cast (exp_pos (r*t)).ne')] at eq
  exact eq.trans (mul_comm _ _)

theorem Shape.exponent (hf : Shape F) (ha : Alive F) (he : CharacterLaw F) :
    ∃ c : ℂ, (∀ n : ℕ, c ≠ n) ∧
      ∀ x, 0 < x → HasDerivAt F (c * F x / (x:ℂ)) x := by
  let g (t : ℝ) := F (exp t)
  have h₁ : F 1 ≠ 0 := he.ne ha one_pos
  have h₀ : g 0 ≠ 0 := by simpa [g] using h₁
  have hr (x y : ℝ) : g (x+y) * g 0 = g x * g y := by
    simpa only [g,exp_add,exp_zero] using he _ (exp_pos x) _ (exp_pos y)
  obtain ⟨c,hc⟩ := smooth_character (g:=g) (hf.cont.comp continuous_exp) h₀ hr
  refine ⟨c,?_,?_⟩
  · intro n hn
    subst c
    have h (x : ℝ) (hx : 0 < x) : F x = ↑(exp (n*log x)) * F 1 := by
      have h' := real_rate (r:=(n:ℝ)) (g:=g) (by simpa using hc) (log x)
      simpa only [g, exp_log hx, exp_zero] using h'
    have hz := hf.eqn 1
    rw [h (1/2) (by norm_num),h (1/3) (by norm_num),← one_add_mul,← add_mul] at hz
    have bad := (mul_eq_zero.mp hz).resolve_right h₁
    norm_cast at bad
    exact (add_pos (add_pos one_pos (exp_pos _)) (exp_pos _)).ne' bad
  · intro x hx
    have h' := (hc (log x)).scomp x (hasDerivAt_log hx.ne')
    have h₃ : (x⁻¹ : ℝ) • (c * g (log x)) = c * F x / (x:ℂ) := by
      rw [Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul]
      simp only [g,exp_log hx]
    rw [h₃] at h'
    apply h'.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp only [Function.comp_apply,g,exp_log hy]

end
end DigitRank

/-! Successively annihilating one translate by a first-order operator. -/
namespace DigitRank
noncomputable section
open Filter Topology

structure Power (F : ℝ → ℂ) (c : ℂ) : Prop where
  ordinary : ∀ m : ℕ, c ≠ m
  regular : ∀ x : ℝ, 0 < x → F x ≠ 0
  rate : ∀ x : ℝ, 0 < x → HasDerivAt F (c * F x / (x : ℂ)) x

def lower (F : ℝ → ℂ) (x : ℝ) : ℂ := F x / x

variable {ε : ℝ} {F : ℝ → ℂ} {c : ℂ}

theorem Power.lower (hp : Power F c) : Power (DigitRank.lower F) (c-1) where
  ordinary m h := hp.ordinary (m+1) (by push_cast; linear_combination h)
  regular x hx := div_ne_zero (hp.regular x hx) (Complex.ofReal_ne_zero.mpr hx.ne')
  rate x hx := by
    have h : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have H := (hp.rate x hx).fun_div (hasDerivAt_id' x).ofReal_comp h
    have he : (c * F x / x * x - F x * ((1:ℝ):ℂ)) / (x:ℂ)^2 =
        (c-1) * (F x / x) / x := by
      rw [Complex.ofReal_one]
      field_simp
    rw [he] at H
    exact H

def vanishes (F : ℝ → ℂ) (ε : ℝ) (s : Finset ℕ) (a : ℕ → ℂ) : Prop :=
  ∀ y : ℝ, 0 < y → y < ε → ∑ i ∈ s, a i * F (i+y) = 0

/-- Apply ((n+y) d/dy - c) and divide by c. -/
theorem Power.prune (hp : Power F c) {s : Finset ℕ} {a : ℕ → ℂ}
    (h : vanishes F ε s a) (n : ℕ) :
    vanishes (DigitRank.lower F) ε s (fun i => a i * ((n:ℂ)-i)) := by
  intro y hy hy'
  have h₁ (i : ℕ) (_ : i ∈ s) :
      HasDerivAt (fun t : ℝ => a i * F (i+t)) (a i * (c * F (i+y) / ((i+y:ℝ):ℂ))) y := by
    have he := (hp.rate (i+y) (by positivity)).scomp y ((hasDerivAt_id' y).const_add (i:ℝ))
    rw [one_smul] at he
    exact he.const_mul _
  have h₂ := HasDerivAt.fun_sum h₁
  have h₃ := h₂.congr_of_eventuallyEq (f₁:=fun _ => (0:ℂ))
    (by filter_upwards [lt_mem_nhds hy,gt_mem_nhds hy'] with t ht ht'; exact (h t ht ht').symm)
  have hv := h₃.unique (hasDerivAt_const y (0:ℂ))
  have hc : c ≠ 0 := by simpa using hp.ordinary 0
  apply (mul_eq_zero_iff_left hc).mp
  calc
    _ = ((n+y : ℝ):ℂ) * (∑ i ∈ s, a i * (c * F (i+y) / ((i+y:ℝ):ℂ))) -
        c * (∑ i ∈ s, a i * F (i+y)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold DigitRank.lower
      have hi : ((i+y:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      field_simp
      push_cast
      ring
    _ = 0 := by rw [hv,h _ hy hy']; ring

theorem Power.independent (hp : Power F c) (hε : 0 < ε)
    (s : Finset ℕ) (a : ℕ → ℂ) (h : vanishes F ε s a) : ∀ i ∈ s, a i = 0 := by
  induction s using Finset.induction_on generalizing F c a with
  | empty => simp
  | @insert n s hn ih =>
    have h' := hp.prune h n
    have h₁ : vanishes (DigitRank.lower F) ε s (fun i => a i*((n:ℂ)-i)) := by
      intro y hy hy'
      simpa only [Finset.sum_insert hn, sub_self, mul_zero, zero_mul, zero_add] using h' y hy hy'
    have h₂ := ih hp.lower _ h₁
    have hz (i : ℕ) (hi : i ∈ s) : a i = 0 := by
      have hn' : n ≠ i := by rintro rfl; contradiction
      have hh : (n:ℂ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn')
      exact (mul_eq_zero.mp (h₂ i hi)).resolve_right hh
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hs
    · obtain ⟨x,hx,hx'⟩ := exists_between hε
      have eq := h x hx hx'
      rw [Finset.sum_insert hn, Finset.sum_eq_zero (fun j hj => by rw [hz j hj,zero_mul])] at eq
      rw [add_zero] at eq
      exact (mul_eq_zero.mp eq).resolve_right (hp.regular _ (by positivity))
    · exact hz i hs

theorem Power.infinite (hp : Power F c) : ¬ Translates F := by
  rintro ⟨ε,V,hε,hfd,hv⟩
  let L : ℕ → Module.Dual ℂ V := fun n => (LinearMap.proj n).comp V.subtype
  apply Module.Finite.not_linearIndependent_of_infinite (R:=ℂ) L
  apply linearIndependent_iff'.mpr
  intro s a h
  apply hp.independent hε s a
  intro t ht ht'
  have eq := LinearMap.congr_fun h ⟨_,hv t ht ht'⟩
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.zero_apply] at eq
  exact eq

theorem Shape.impossible (h : Shape F) (hn : Alive F) (he : CharacterLaw F) : False := by
  obtain ⟨c,hc,hr⟩ := h.exponent hn he
  have hp : Power F c := ⟨hc,fun _ hx => he.ne hn hx,hr⟩
  exact hp.infinite h.shifts

/-- A regular sequence of locally bounded variation cannot lose a positive
power of the scale under this mixed divide-by-two and divide-by-three operator. -/
theorem Regular.reflection {k : ℕ} {R : ℝ} {u : Seq} (hv : Regular k u)
    (hk : 2 ≤ k) (hr : 1 < R) (hu : localBound u) (hw : small k R (residual u)) :
    small k R u := by
  by_contra h
  obtain ⟨G,z,hG,hn,hz,hg⟩ := hv.limit hk hr hu hw h
  obtain ⟨H,hH,hm,h₂,h₃⟩ := hG.select hn (by exact_mod_cast (show 1 < k by omega)) hz hg
  exact hH.impossible hm (continuous_character hH.cont hm h₂ h₃)

end
end DigitRank
