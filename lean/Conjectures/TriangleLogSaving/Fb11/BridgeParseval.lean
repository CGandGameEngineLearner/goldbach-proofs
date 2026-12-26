import Conjectures.TriangleLogSaving.Fb11.Basic

noncomputable section
namespace FB11
open scoped Classical ComplexConjugate
open Finset

theorem bridge_e_continuous : Continuous e := by
  unfold e
  fun_prop

theorem bridge_e_unit (x : ℝ) : ‖e x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem bridge_e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp only [e, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem bridge_e_conj (x : ℝ) : conj (e x) = e (-x) := by
  simp only [e, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, Complex.ofReal_neg, neg_mul]

theorem bridge_orth (i j : ℕ) :
    (∫ t in (0:ℝ)..1, e (i*t) * e (-(j:ℝ)*t)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    have he (t : ℝ) : e (i*t) * e (-(i:ℝ)*t) = 1 := by
      rw [← bridge_e_add, neg_mul, add_neg_cancel]
      simp [e]
    simp only [he]
    simp
  rw [ite_eq_right h]
  let z : ℤ := i - (j:ℤ)
  have hz : z ≠ 0 := by unfold z; omega
  let u : ℂ := (z : ℂ) * (2 * Real.pi * Complex.I)
  have hu : u ≠ 0 := by
    exact mul_ne_zero (Int.cast_ne_zero.mpr hz)
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
  have he (t : ℝ) : e (i*t) * e (-(j:ℝ)*t) = Complex.exp (u*t) := by
    rw [← bridge_e_add, e]
    congr 1
    unfold u z
    push_cast
    ring
  simp only [he]
  rw [integral_exp_mul_complex hu, Complex.ofReal_one, Complex.ofReal_zero, mul_one,
    mul_zero, Complex.exp_zero, show Complex.exp u = 1 from Complex.exp_int_mul_two_pi_mul_I z,
    sub_self, zero_div]

theorem bridge_integral_sum {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ S, Continuous (g i)) :
    (∫ t in (0:ℝ)..1, ∑ i ∈ S, g i t) = ∑ i ∈ S, ∫ t in (0:ℝ)..1, g i t :=
  intervalIntegral.integral_finsetSum (fun i hi => (hg i hi).intervalIntegrable _ _)

private theorem bridge_parseval_one (S : Finset ℕ) (g : ℕ → ℂ) (i : ℕ) (hi : i ∈ S) :
    (∫ t in (0:ℝ)..1, (g i * e (i*t)) * conj (∑ j ∈ S, g j * e (j*t))) =
      g i * conj (g i) := by
  have hc (j : ℕ) : Continuous (fun t : ℝ => e (j*t)) :=
    bridge_e_continuous.comp (continuous_const.mul continuous_id')
  simp only [map_sum, mul_sum]
  rw [bridge_integral_sum S (fun j t => g i * e (i*t) * conj (g j * e (j*t)))
    (fun j _ => (continuous_const.mul (hc i)).mul
      (continuous_const.mul (hc j)).star)]
  calc
    _ = ∑ j ∈ S, g i * conj (g j) * (if i = j then 1 else 0) := by
      refine sum_congr rfl fun j _ => ?_
      have het (t : ℝ) : g i * e (i*t) * conj (g j * e (j*t)) =
          (g i * conj (g j)) * (e (i*t) * e (-(j:ℝ)*t)) := by
        rw [map_mul, bridge_e_conj, neg_mul, mul_mul_mul_comm (g i)]
      simp only [het, intervalIntegral.integral_const_mul, bridge_orth]
    _ = _ := by simp [hi]

theorem bridge_parseval (S : Finset ℕ) (g : ℕ → ℂ) :
    (∫ t in (0:ℝ)..1, ‖∑ i ∈ S, g i * e (i*t)‖^2) = ∑ i ∈ S, ‖g i‖^2 := by
  have hc (i : ℕ) : Continuous (fun t : ℝ => g i * e (i*t)) :=
    continuous_const.mul (bridge_e_continuous.comp (continuous_const.mul continuous_id'))
  have hs : Continuous (fun t : ℝ => ∑ i ∈ S, g i * e (i*t)) :=
    continuous_finsetSum _ (fun i _ => hc i)
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  simp only [Complex.ofReal_pow, ← Complex.mul_conj']
  conv_lhs => arg 1; ext t; rw [sum_mul]
  rw [bridge_integral_sum S
    (fun i t => g i * e (i*t) * conj (∑ j ∈ S, g j * e (j*t)))
    (fun i _ => (hc i).mul hs.star)]
  exact sum_congr rfl fun i hi => bridge_parseval_one S g i hi

theorem bridge_parseval_neg (S : Finset ℕ) (g : ℕ → ℂ) :
    (∫ t in (0:ℝ)..1, ‖∑ i ∈ S, g i * e (-(i:ℝ)*t)‖^2) = ∑ i ∈ S, ‖g i‖^2 := by
  have h (t : ℝ) : ‖∑ i ∈ S, g i * e (-(i:ℝ)*t)‖ =
      ‖∑ i ∈ S, conj (g i) * e (i*t)‖ := by
    rw [← RCLike.norm_conj (∑ i ∈ S, conj (g i) * e (i*t))]
    simp only [map_sum, map_mul, starRingEnd_self_apply, bridge_e_conj, neg_mul]
  simp only [h]
  simpa only [RCLike.norm_conj] using bridge_parseval S (fun i => conj (g i))

theorem F_parseval (Y : ℕ) (b : ℝ) :
    (∫ t in (0:ℝ)..1, ‖F Y b t‖^2) = ∑ x ∈ box Y, (f Y b x)^2 := by
  simpa only [F, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    bridge_parseval (box Y) (fun x => (f Y b x : ℂ))

theorem F_energy (X Y : ℕ) (hv : valid X Y) (b : ℝ)
    (hf : ∀ x ∈ box Y, |f Y b x| ≤ 10) :
    (∫ t in (0:ℝ)..1, ‖F Y b t‖^2) ≤ 200 * (X:ℝ) := by
  have hcard : (box Y).card ≤ 2*X := by
    rw [box, Nat.card_Ioc]
    have := hv.2
    omega
  rw [F_parseval]
  calc
    _ ≤ ∑ _x ∈ box Y, (10:ℝ)^2 := by
      refine sum_le_sum fun x hx => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf x hx) 2
    _ = ((box Y).card:ℝ) * 10^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 200 * (X:ℝ) := by
      have h : ((box Y).card:ℝ) ≤ 2*X := by exact_mod_cast hcard
      linarith only [h]

end FB11
end
