import Mathlib

noncomputable section
namespace GLim.Perturbation
open MeasureTheory Metric Filter Topology Polynomial

variable {A t R η : ℝ} {f : ℂ → ℂ}

def growth (A : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ z, ‖f z‖ ≤ A*Real.exp (‖z‖^2/2)

def coeff (f : ℂ → ℂ) (k : ℕ) : ℂ := (k.factorial:ℂ)⁻¹*iteratedDeriv k f 0

def trunc (f : ℂ → ℂ) (t : ℝ) (m : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range m, C (coeff f k*(t:ℂ)^k)*X^k

lemma trunc_degree (f : ℂ → ℂ) (t : ℝ) (m : ℕ) : (trunc f t m).natDegree ≤ m :=
  natDegree_sum_le_of_forall_le _ _ fun _ hk =>
    (natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.mp hk).le

lemma trunc_eval (f : ℂ → ℂ) (t : ℝ) (m : ℕ) (z : ℂ) :
    (trunc f t m).eval z = ∑ k ∈ Finset.range m, coeff f k*((t:ℂ)*z)^k := by
  simp only [trunc,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,mul_pow,mul_assoc]

lemma Taylor_sum (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun k => coeff f k*z^k) (f z) := by
  convert Complex.hasSum_taylorSeries_of_entire hf 0 z using 1
  funext k
  simp only [coeff,sub_zero,smul_eq_mul]
  ring

lemma coeff_est (hf : Differentiable ℂ f) (hg : growth A f)
    (hA : 0 ≤ A) (k : ℕ) (z : ℂ) :
    ‖coeff f k*z^k‖ ≤ A*Real.exp (‖z‖^2/2) := by
  by_cases hz : z = 0
  · subst z
    cases k with
    | zero => simpa [coeff] using hg 0
    | succ k =>
      rw [zero_pow (Nat.succ_ne_zero _),mul_zero,norm_zero]
      positivity
  have hp := norm_pos_iff.mpr hz
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := 0) (C := A*Real.exp (‖z‖^2/2)) k hp hf.diffContOnCl (by
      intro w hw
      have he : ‖w‖ = ‖z‖ := mem_sphere_zero_iff_norm.mp hw
      exact (hg w).trans_eq (by rw [he]))
  have hk : (0:ℝ) < k.factorial := by positivity
  rw [coeff,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,norm_pow]
  field_simp at h ⊢
  linarith

lemma trunc_growth (hf : Differentiable ℂ f) (hg : growth A f)
    (hA : 0 ≤ A) (ht : 0 ≤ t) (ht' : t ≤ 1) (m : ℕ) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ‖(trunc f t m).eval z‖ ≤ (m*(A*Real.exp (1/2)))*‖z‖^m := by
  rw [trunc_eval]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range m, (A*Real.exp (1/2))*‖z‖^m := by
      refine Finset.sum_le_sum fun k hk => ?_
      have h : ‖coeff f k‖ ≤ A*Real.exp (1/2) := by simpa using coeff_est hf hg hA k 1
      rw [norm_mul,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
      exact mul_le_mul h ((pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) ht') k).trans
        (pow_le_pow_right₀ hz (Finset.mem_range.mp hk).le)) (by positivity) (by positivity)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

lemma trunc_remainder (hf : Differentiable ℂ f) (hg : growth A f)
    (hA : 0 ≤ A) (ht : 0 ≤ t) (ht' : t < 1) (m : ℕ) (z : ℂ) :
    ‖f ((t:ℂ)*z) - (trunc f t m).eval z‖ ≤
      ((1-t)⁻¹*t^m*A)*Real.exp (‖z‖^2/2) := by
  let H := A*Real.exp (‖z‖^2/2)
  let u (k : ℕ) := coeff f k*((t:ℂ)*z)^k
  have hu : HasSum u (f ((t:ℂ)*z)) := Taylor_sum hf _
  have h : HasSum (fun i : ℕ => t^i*(t^m*H)) ((1-t)⁻¹*(t^m*H)) :=
    (hasSum_geometric_of_lt_one ht ht').mul_right _
  have hb (i : ℕ) : ‖u (i+m)‖ ≤ t^i*(t^m*H) := by
    rw [← mul_assoc,← pow_add,show u (i+m) = (t:ℂ)^(i+m)*(coeff f (i+m)*z^(i+m)) by
      unfold u; rw [mul_pow,mul_left_comm], norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (coeff_est hf hg hA _ _) (by positivity)
  have hu' : Summable (fun i : ℕ => ‖u (i+m)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb h.summable
  have htail := (norm_tsum_le_tsum_norm hu').trans (hu'.tsum_le_tsum hb h.summable)
  have heq := (hu.summable.sum_add_tsum_nat_add m).trans hu.tsum_eq
  rw [trunc_eval,← heq]
  change ‖(∑ k ∈ Finset.range m, u k) + _ - (∑ k ∈ Finset.range m, u k)‖ ≤ _
  rw [add_sub_cancel_left]
  refine htail.trans_eq ?_
  rw [h.tsum_eq]
  unfold H
  ring

lemma compact_deriv (hf : Differentiable ℂ f) (hg : growth A f)
    (hA : 0 ≤ A) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖deriv f z‖ ≤ A*Real.exp ((R+1)^2/2) := by
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z)
    (C := A*Real.exp ((R+1)^2/2)) zero_lt_one hf.diffContOnCl ?_).trans_eq (div_one _)
  intro w hw
  have hw' := mem_sphere_iff_norm.mp hw
  have hn : ‖w‖ ≤ R+1 := by
    linarith [norm_sub_norm_le w z]
  refine (hg w).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) zero_le_two

lemma compact_diff (hf : Differentiable ℂ f) (hg : growth A f)
    (hA : 0 ≤ A) (ht : 0 ≤ t) (ht' : t ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖f z - f ((t:ℂ)*z)‖ ≤ A*Real.exp ((R+1)^2/2)*((1-t)*R) := by
  have hu : (t:ℂ)*z ∈ closedBall (0:ℂ) R := by
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans hz
  refine ((convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hf x) (fun _ hx => compact_deriv hf hg hA (mem_closedBall_zero_iff.mp hx))
    hu (mem_closedBall_zero_iff.mpr hz)).trans ?_
  rw [← one_sub_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht')]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr ht'))
    (by positivity)

end GLim.Perturbation
end
