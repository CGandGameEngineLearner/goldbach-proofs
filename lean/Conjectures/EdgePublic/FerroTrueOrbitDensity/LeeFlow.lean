import Conjectures.EdgePublic.FerroTrueOrbitDensity.LeeClosed

noncomputable section
namespace FTOD.Lee
open Filter Finset NormedSpace
open scoped Topology

section Flow
variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [NormOneClass E]

omit [NormedAlgebra ℝ E] in
private lemma power_distance {x y : E} {r : ℝ} (hr : 1 ≤ r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (n : ℕ) :
    ‖x^n - y^n‖ ≤ (n:ℝ) * r^n * ‖x-y‖ := by
  have hr' : 0 ≤ r := zero_le_one.trans hr
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, show x^n*x - y^n*y = (x^n-y^n)*x + y^n*(x-y) by
      rw [sub_mul, mul_sub]; abel]
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    have h₁ := mul_le_mul ih hx (norm_nonneg _) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right
      ((norm_pow_le y n).trans (pow_le_pow_left₀ (norm_nonneg y) hy n)) (norm_nonneg (x-y))
    refine (add_le_add h₁ h₂).trans ?_
    rw [pow_succ,Nat.cast_succ]
    nlinarith only [mul_le_mul_of_nonneg_left hr
      (show 0 ≤ r^n * ‖x-y‖ by positivity)]

omit [NormOneClass E] in
private lemma diff_scale {f : ℝ → E} {A : E} (h : HasDerivAt f A 0) :
    Tendsto (fun n : ℕ => (n:ℝ) • (f (n:ℝ)⁻¹ - f 0)) atTop (𝓝 A) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_natCast_atTop_atTop.inv_tendsto_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact show (n:ℝ)⁻¹ ≠ 0 by positivity
  simpa only [Function.comp_def, inv_inv, zero_add] using h.tendsto_slope_zero.comp ht

private lemma norm_step {f : ℝ → E} {A : E} (h : HasDerivAt f A 0) (hz : f 0 = 1) :
    ∀ᶠ n : ℕ in atTop, ‖f (n:ℝ)⁻¹‖ ≤ Real.exp ((‖A‖+1)/(n:ℝ)) := by
  filter_upwards [(diff_scale h).norm.eventually
    (gt_mem_nhds (show ‖A‖ < ‖A‖+1 by linarith)), eventually_gt_atTop 0] with n hn hp
  rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast, hz, mul_comm] at hn
  have he := (lt_div_iff₀ (by positivity : (0:ℝ) < n)).mpr hn
  have h₁ := norm_sub_norm_le (f (n:ℝ)⁻¹) 1
  rw [norm_one] at h₁
  linarith only [h₁,he,Real.add_one_le_exp ((‖A‖+1)/(n:ℝ))]

variable [CompleteSpace E]

/-- A first-order approximation at the identity suffices, also for an algebra
whose multiplication is not commutative. -/
theorem power_limit (hpow : ∀ (n : ℕ) (a : E), exp (n • a) = exp a ^ n)
    {f : ℝ → E} {A : E} (h : HasDerivAt f A 0) (hz : f 0 = 1) :
    Tendsto (fun n : ℕ => (f (n:ℝ)⁻¹)^n) atTop (𝓝 (exp A)) := by
  let q := fun s : ℝ => exp (s • A)
  have hq : HasDerivAt q A 0 := by
    simpa only [q, zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const A (0:ℝ)
  have hq0 : q 0 = 1 := by simp [q]
  have he : Tendsto (fun n : ℕ => Real.exp (‖A‖+1) *
      ‖(n:ℝ) • (f (n:ℝ)⁻¹ - q (n:ℝ)⁻¹)‖) atTop (𝓝 0) := by
    simpa only [Pi.sub_apply, hz, hq0, sub_zero, sub_self, norm_zero, mul_zero]
      using (diff_scale (h.sub hq)).norm.const_mul (Real.exp (‖A‖+1))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_const_nhds.squeeze' he (Eventually.of_forall fun _ => norm_nonneg _) ?_)
  filter_upwards [norm_step h hz, norm_step hq hq0, eventually_gt_atTop 0] with n hf hq' hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hp : (q (n:ℝ)⁻¹)^n = exp A := by
    rw [show q (n:ℝ)⁻¹ = exp ((n:ℝ)⁻¹ • A) from rfl, ← hpow,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn', one_smul]
  have hb := power_distance (Real.one_le_exp_iff.mpr (by positivity)) hf hq' n
  rw [hp, ← Real.exp_nat_mul, mul_div_cancel₀ _ hn'] at hb
  rw [norm_smul, Real.norm_eq_abs, Nat.abs_cast]
  exact hb.trans_eq (by ring)

end Flow

open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]

/-- A differentiable positive-time family of multipliers with a given tangent. -/
def Tangent (X : Mat A) := ∃ f : ℝ → Mat A, f 0 = 1 ∧ HasDerivAt f X 0 ∧
    ∀ s, 0 ≤ s → Acts (f s)

lemma Tangent.add {X Y : Mat A} (hx : Tangent X) (hy : Tangent Y) : Tangent (X+Y) := by
  obtain ⟨f,hf,hf',hu⟩ := hx
  obtain ⟨g,hg,hg',hv⟩ := hy
  refine ⟨fun s => f s * g s, by simp only [hf,hg,one_mul], ?_, fun s hs => (hu s hs).mul (hv s hs)⟩
  simpa only [hf,hg,one_mul,mul_one] using hf'.fun_mul hg'

lemma tangent_zero : Tangent (0 : Mat A) :=
  ⟨fun _ => 1, rfl, hasDerivAt_const _ _, fun _ _ => acts_one⟩

lemma tangent_swap (i j : A) {p : ℝ} (hp : 0 ≤ p) :
    Tangent (p • FSM.T (Equiv.swap i j)) := by
  let M := FSM.T (Equiv.swap i j)
  refine ⟨fun s : ℝ => 1 + (s*p) • M, by simp, ?_, ?_⟩
  · simpa only [one_mul] using
      ((((hasDerivAt_id' (0:ℝ)).mul_const p).smul_const M).const_add (1 : Mat A))
  · exact fun _ hs _ h => h.step i j (mul_nonneg hs hp)

lemma Tangent.sum {I : Type} {f : I → Mat A} (s : Finset I)
    (h : ∀ i ∈ s, Tangent (f i)) : Tangent (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact tangent_zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Tangent.acts {X : Mat A} (h : Tangent X) : Acts (exp X) := by
  obtain ⟨f,hz,hf,ha⟩ := h
  exact Acts.limit (fun n => (ha (n:ℝ)⁻¹ (by positivity)).pow n) (power_limit Matrix.exp_nsmul hf hz)

theorem acts_exp_sum {I : Type} (s : Finset I) (x y : I → A)
    (p : I → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) :
    Acts (exp (∑ i ∈ s, p i • FSM.T (Equiv.swap (x i) (y i)))) :=
  (Tangent.sum s fun i hi => tangent_swap (x i) (y i) (hp i hi)).acts

end FTOD.Lee
