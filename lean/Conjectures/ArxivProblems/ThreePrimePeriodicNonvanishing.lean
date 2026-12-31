import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SumOverResidueClass
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Conjectures.ArxivProblems.ThreePrimePeriodicNonvanishing.PartA

section
namespace Es2Aux

open Filter Topology

noncomputable def A_G (n : ℕ) : ℂ → ℂ :=
  ((fun (g : ℂ → ℂ) (w : ℂ) => w * deriv g w)^[n]) (fun w => (w + 1) / (2 * (w - 1)))

noncomputable def A_E (z : ℂ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)

noncomputable def A_zs (x : ℝ) (N : ℕ) : ℂ :=
  (x : ℂ) + ((1 / ((N : ℝ) + 1) : ℝ) : ℂ) * Complex.I

theorem A_G_succ (n : ℕ) (w : ℂ) : A_G (n + 1) w = w * deriv (A_G n) w := by
  unfold A_G
  rw [Function.iterate_succ_apply']

theorem A_f_diff : DifferentiableOn ℂ (fun w : ℂ => (w + 1) / (2 * (w - 1))) {w : ℂ | w ≠ 1} := by
  intro w hw
  have hw' : 2 * (w - 1) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hw)
  have h1 : DifferentiableAt ℂ (fun w : ℂ => w + 1) w := by fun_prop
  have h2 : DifferentiableAt ℂ (fun w : ℂ => 2 * (w - 1)) w := by fun_prop
  exact (h1.div h2 hw').differentiableWithinAt

theorem A_G_zero : A_G 0 = fun w : ℂ => (w + 1) / (2 * (w - 1)) := rfl

theorem A_G_diff (n : ℕ) : DifferentiableOn ℂ (A_G n) {w : ℂ | w ≠ 1} := by
  induction n with
  | zero =>
    rw [A_G_zero]
    exact A_f_diff
  | succ n ih =>
    have h1 : A_G (n + 1) = fun w : ℂ => w * deriv (A_G n) w := funext (A_G_succ n)
    rw [h1]
    exact differentiableOn_id.mul (ih.deriv isOpen_ne)

theorem A_E_ne_one_of_im_pos {z : ℂ} (hz : 0 < z.im) : A_E z ≠ 1 := by
  intro h
  have hre : (2 * (Real.pi : ℂ) * Complex.I * z).re = -(2 * Real.pi * z.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  have h1 : ‖A_E z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
    unfold A_E
    rw [Complex.norm_exp, hre]
  have h2 : Real.exp (-(2 * Real.pi * z.im)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have := Real.pi_pos
    nlinarith
  rw [h] at h1
  simp at h1
  linarith

theorem A_E_ne_one_real {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : A_E (x : ℂ) ≠ 1 := by
  intro h
  unfold A_E at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have h3 : (x : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ h2
    rw [hn]; ring
  have h4 : x = (n : ℝ) := by exact_mod_cast h3
  rw [h4] at hx0 hx1
  have h5 : (0 : ℤ) < n := by exact_mod_cast hx0
  have h6 : n < (1 : ℤ) := by exact_mod_cast hx1
  omega

theorem A_E_hasDerivAt (z : ℂ) :
    HasDerivAt A_E (A_E z * (2 * (Real.pi : ℂ) * Complex.I)) z := by
  have h : HasDerivAt (fun z : ℂ => 2 * (Real.pi : ℂ) * Complex.I * z)
      (2 * (Real.pi : ℂ) * Complex.I) z := by
    simpa using (hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ) * Complex.I)
  exact h.cexp

theorem A_iter (n : ℕ) : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
    iteratedDerivWithin n (fun x : ℂ => (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x))
      UpperHalfPlane.upperHalfPlaneSet z =
      (2 * (Real.pi : ℂ) * Complex.I) ^ (n + 1) * A_G n (A_E z) := by
  induction n with
  | zero =>
    intro z hz
    have hne : A_E z ≠ 1 := A_E_ne_one_of_im_pos hz
    have h1 : A_E z - 1 ≠ 0 := sub_ne_zero.mpr hne
    have h2 : 1 - A_E z ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hG0 : A_G 0 (A_E z) = (A_E z + 1) / (2 * (A_E z - 1)) := rfl
    simp only [iteratedDerivWithin_zero]
    rw [Complex.cot_pi_eq_exp_ratio, hG0]
    change (Real.pi : ℂ) * ((A_E z + 1) / (Complex.I * (1 - A_E z))) = _
    have h3 : (A_E z + 1) / (Complex.I * (1 - A_E z)) = Complex.I * (A_E z + 1) / (A_E z - 1) := by
      rw [div_eq_div_iff (mul_ne_zero Complex.I_ne_zero h2) h1]
      linear_combination ((A_E z + 1) * (A_E z - 1)) * Complex.I_sq
    rw [h3]
    field_simp
    ring
  | succ n ih =>
    intro z hz
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih z hz),
      derivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hz]
    have hne : A_E z ≠ 1 := A_E_ne_one_of_im_pos hz
    have hG : HasDerivAt (A_G n) (deriv (A_G n) (A_E z)) (A_E z) :=
      ((A_G_diff n).differentiableAt (isOpen_ne.mem_nhds hne)).hasDerivAt
    have hc : HasDerivAt
        (fun y : ℂ => (2 * (Real.pi : ℂ) * Complex.I) ^ (n + 1) * A_G n (A_E y))
        ((2 * (Real.pi : ℂ) * Complex.I) ^ (n + 1) *
          (deriv (A_G n) (A_E z) * (A_E z * (2 * (Real.pi : ℂ) * Complex.I)))) z :=
      (HasDerivAt.comp z hG (A_E_hasDerivAt z)).const_mul _
    rw [hc.deriv, A_G_succ]
    ring

theorem A_upper (K : ℕ) (hK : 1 ≤ K) (z : ℂ) (hz : 0 < z.im) :
    (2 * (Real.pi : ℂ) * Complex.I) ^ (K + 1) * A_G K (A_E z) =
      (-1) ^ K * (K.factorial : ℂ) * ∑' n : ℤ, 1 / (z + n) ^ (K + 1) := by
  rw [← A_iter K z hz]
  exact iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow hK hz

theorem A_bound_summable (K : ℕ) (hK : 1 ≤ K) (x : ℝ) :
    Summable (fun n : ℤ => 1 / |(n : ℝ) + x| ^ (K + 1)) := by
  have h := (Real.summable_one_div_int_add_rpow x ((K + 1 : ℕ) : ℝ)).mpr (by norm_cast; omega)
  refine h.congr (fun n => ?_)
  rw [Real.rpow_natCast]

theorem A_norm (K : ℕ) (x : ℝ) (n : ℤ) :
    ‖(1 : ℂ) / ((x : ℂ) + n) ^ (K + 1)‖ = 1 / |(n : ℝ) + x| ^ (K + 1) := by
  have h : (x : ℂ) + (n : ℂ) = (((n : ℝ) + x : ℝ) : ℂ) := by push_cast; ring
  rw [h, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs]

theorem A_summ_int (K : ℕ) (hK : 1 ≤ K) (x : ℝ) :
    Summable (fun n : ℤ => (1 : ℂ) / ((x : ℂ) + n) ^ (K + 1)) := by
  apply Summable.of_norm
  exact (A_bound_summable K hK x).congr (fun n => (A_norm K x n).symm)

theorem A_abs_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (n : ℤ) : (0 : ℝ) < |(n : ℝ) + x| := by
  rw [abs_pos]
  intro h
  have h4 : x = ((-n : ℤ) : ℝ) := by push_cast; linarith
  rw [h4] at hx0 hx1
  have h5 : (0 : ℤ) < -n := by exact_mod_cast hx0
  have h6 : -n < (1 : ℤ) := by exact_mod_cast hx1
  omega

theorem A_real (K : ℕ) (hK : 1 ≤ K) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (2 * (Real.pi : ℂ) * Complex.I) ^ (K + 1) * A_G K (A_E (x : ℂ)) =
      (-1) ^ K * (K.factorial : ℂ) * ∑' n : ℤ, 1 / ((x : ℂ) + n) ^ (K + 1) := by
  have hzim : ∀ N, 0 < (A_zs x N).im := by
    intro N
    have : (A_zs x N).im = 1 / ((N : ℝ) + 1) := by
      unfold A_zs
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]
      ring
    rw [this]
    positivity
  have hzre : ∀ (N : ℕ) (n : ℤ), (A_zs x N + (n : ℂ)).re = (n : ℝ) + x := by
    intro N n
    unfold A_zs
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.intCast_re]
    ring
  have hzlim : Tendsto (A_zs x) atTop (𝓝 (x : ℂ)) := by
    have h0 : Tendsto (fun N : ℕ => (1 / ((N : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun N : ℕ => ((1 / ((N : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp h0
    have h2 := (h1.mul_const Complex.I).const_add (x : ℂ)
    have h3 : A_zs x = fun N : ℕ => (x : ℂ) + ((1 / ((N : ℝ) + 1) : ℝ) : ℂ) * Complex.I := rfl
    rw [h3]
    convert h2 using 2
    simp
  have hne : A_E (x : ℂ) ≠ 1 := A_E_ne_one_real hx0 hx1
  have hcont : ContinuousAt (A_G K) (A_E (x : ℂ)) :=
    ((A_G_diff K).differentiableAt (isOpen_ne.mem_nhds hne)).continuousAt
  have hEcont : Continuous A_E := by unfold A_E; fun_prop
  have hL : Tendsto
      (fun N => (2 * (Real.pi : ℂ) * Complex.I) ^ (K + 1) * A_G K (A_E (A_zs x N))) atTop
      (𝓝 ((2 * (Real.pi : ℂ) * Complex.I) ^ (K + 1) * A_G K (A_E (x : ℂ)))) :=
    (hcont.tendsto.comp ((hEcont.tendsto _).comp hzlim)).const_mul _
  have hR : Tendsto (fun N => ∑' n : ℤ, (1 : ℂ) / (A_zs x N + n) ^ (K + 1)) atTop
      (𝓝 (∑' n : ℤ, (1 : ℂ) / ((x : ℂ) + n) ^ (K + 1))) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun (N : ℕ) (n : ℤ) => (1 : ℂ) / (A_zs x N + n) ^ (K + 1))
      (g := fun n : ℤ => (1 : ℂ) / ((x : ℂ) + n) ^ (K + 1))
      (bound := fun n : ℤ => 1 / |(n : ℝ) + x| ^ (K + 1))
      (A_bound_summable K hK x) ?_ ?_
    · intro n
      have hx' : ((x : ℂ) + n) ^ (K + 1) ≠ 0 := by
        apply pow_ne_zero
        have h : (x : ℂ) + (n : ℂ) = (((n : ℝ) + x : ℝ) : ℂ) := by push_cast; ring
        rw [h]
        exact Complex.ofReal_ne_zero.mpr (abs_pos.mp (A_abs_pos hx0 hx1 n))
      have hnum : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
      have hden : Tendsto (fun N : ℕ => (A_zs x N + (n : ℂ)) ^ (K + 1)) atTop
          (𝓝 (((x : ℂ) + (n : ℂ)) ^ (K + 1))) := (hzlim.add_const (n : ℂ)).pow (K + 1)
      exact hnum.div hden hx'
    · filter_upwards with N n
      rw [norm_div, norm_one, norm_pow]
      apply one_div_le_one_div_of_le (pow_pos (A_abs_pos hx0 hx1 n) _)
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [← hzre N n]
      exact Complex.abs_re_le_norm _
  have hR' := hR.const_mul ((-1) ^ K * (K.factorial : ℂ))
  have heq : (fun N => (2 * (Real.pi : ℂ) * Complex.I) ^ (K + 1) * A_G K (A_E (A_zs x N))) =
      fun N => (-1) ^ K * (K.factorial : ℂ) * ∑' n : ℤ, (1 : ℂ) / (A_zs x N + n) ^ (K + 1) :=
    funext fun N => A_upper K hK (A_zs x N) (hzim N)
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR'

theorem A_summ_nat (k : ℕ) (hk : 2 ≤ k) (x : ℝ) :
    Summable (fun m : ℕ => (1 : ℂ) / ((m : ℂ) + (x : ℂ)) ^ k) := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  have hS := (A_summ_int K (by omega) x).comp_injective Nat.cast_injective
  refine hS.congr (fun m => ?_)
  simp [add_comm]

theorem key (k : ℕ) (hk : 2 ≤ k) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ((2 * (Real.pi : ℂ) * Complex.I) ^ k) *
      ((((-1 : ℂ) ^ (k - 1)) / (Nat.factorial (k - 1) : ℂ)) *
        (((fun (g : ℂ → ℂ) (w : ℂ) => w * deriv g w)^[k - 1]) (fun w => (w + 1) / (2 * (w - 1)))
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))))) =
      ∑' m : ℕ, ((1 : ℂ) / (((m : ℂ) + (x : ℂ)) ^ k) +
         ((-1 : ℂ) ^ k) / (((m : ℂ) + 1 - (x : ℂ)) ^ k)) := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  have hK : 1 ≤ K := by omega
  have h := A_real K hK x hx0 hx1
  have hS := A_summ_int K hK x
  have hf1 : Summable (fun m : ℕ => (1 : ℂ) / ((x : ℂ) + ((m : ℤ) : ℂ)) ^ (K + 1)) :=
    hS.comp_injective Nat.cast_injective
  have hinj : Function.Injective (fun m : ℕ => -((m : ℤ) + 1)) := by
    intro a b hab
    simpa using hab
  have hf2 : Summable
      (fun m : ℕ => (1 : ℂ) / ((x : ℂ) + ((-((m : ℤ) + 1) : ℤ) : ℂ)) ^ (K + 1)) :=
    hS.comp_injective hinj
  have hsplit : ∑' n : ℤ, (1 : ℂ) / ((x : ℂ) + n) ^ (K + 1) =
      ∑' m : ℕ, (1 : ℂ) / ((x : ℂ) + ((m : ℤ) : ℂ)) ^ (K + 1) +
      ∑' m : ℕ, (1 : ℂ) / ((x : ℂ) + ((-((m : ℤ) + 1) : ℤ) : ℂ)) ^ (K + 1) :=
    tsum_of_nat_of_neg_add_one (f := fun n : ℤ => (1 : ℂ) / ((x : ℂ) + n) ^ (K + 1)) hf1 hf2
  simp only [Nat.add_sub_cancel]
  change (2 * (Real.pi : ℂ) * Complex.I) ^ (K + 1) *
    ((-1 : ℂ) ^ K / (K.factorial : ℂ) * A_G K (A_E (x : ℂ))) = _
  have hfac : (K.factorial : ℂ) ≠ 0 := by exact_mod_cast K.factorial_ne_zero
  have hsq : ((-1 : ℂ) ^ K) * ((-1 : ℂ) ^ K) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have e1 : (2 * (Real.pi : ℂ) * Complex.I) ^ (K + 1) *
      ((-1 : ℂ) ^ K / (K.factorial : ℂ) * A_G K (A_E (x : ℂ))) =
      ∑' n : ℤ, (1 : ℂ) / ((x : ℂ) + n) ^ (K + 1) := by
    have e0 : (2 * (Real.pi : ℂ) * Complex.I) ^ (K + 1) *
        ((-1 : ℂ) ^ K / (K.factorial : ℂ) * A_G K (A_E (x : ℂ))) =
        (-1 : ℂ) ^ K / (K.factorial : ℂ) *
          ((2 * (Real.pi : ℂ) * Complex.I) ^ (K + 1) * A_G K (A_E (x : ℂ))) := by ring
    rw [e0, h]
    have e00 : (-1 : ℂ) ^ K / (K.factorial : ℂ) *
        ((-1) ^ K * (K.factorial : ℂ) * ∑' n : ℤ, 1 / ((x : ℂ) + n) ^ (K + 1)) =
        ((-1 : ℂ) ^ K * (-1 : ℂ) ^ K) * ((K.factorial : ℂ) / (K.factorial : ℂ)) *
          ∑' n : ℤ, 1 / ((x : ℂ) + n) ^ (K + 1) := by ring
    rw [e00, hsq, div_self hfac, one_mul, one_mul]
  rw [e1, hsplit, ← hf1.tsum_add hf2]
  refine tsum_congr (fun m => ?_)
  have h1 : ((-1 : ℂ) ^ (K + 1))⁻¹ = (-1) ^ (K + 1) := by rw [← inv_pow]; norm_num
  have e2 : (x : ℂ) + ((m : ℤ) : ℂ) = (m : ℂ) + x := by push_cast; ring
  have e3 : (x : ℂ) + ((-((m : ℤ) + 1) : ℤ) : ℂ) = -((m : ℂ) + 1 - x) := by push_cast; ring
  rw [e2, e3, neg_pow]
  congr 1
  rw [one_div, mul_inv, h1, div_eq_mul_inv]

end Es2Aux

namespace Es2Aux
open Polynomial

noncomputable def G (n : ℕ) : ℂ → ℂ :=
  ((fun (g : ℂ → ℂ) (w : ℂ) => w * deriv g w)^[n]) (fun w => (w + 1) / (2 * (w - 1)))

noncomputable def pQ : ℕ → ℚ[X]
  | 0 => X + C (1/2)
  | (n+1) => -(X^2 + X) * derivative (pQ n)

lemma G_eq (n : ℕ) : ∀ w : ℂ, w ≠ 1 → G n w = aeval ((w-1)⁻¹) (pQ n) := by
  induction n with
  | zero =>
    intro w hw
    have h1 : w - 1 ≠ 0 := sub_ne_zero.2 hw
    simp only [G, Function.iterate_zero, id, pQ, map_add, aeval_X, aeval_C, eq_ratCast]
    push_cast
    field_simp
    ring
  | succ n ih =>
    intro w hw
    have h1 : w - 1 ≠ 0 := sub_ne_zero.2 hw
    have hG : G (n+1) w = w * deriv (G n) w := by
      simp only [G, Function.iterate_succ_apply']
    have hev : G n =ᶠ[nhds w] fun w => aeval ((w-1)⁻¹) (pQ n) := by
      filter_upwards [isOpen_ne.mem_nhds hw] with v hv using ih v hv
    have hd : HasDerivAt (fun w : ℂ => (w-1)⁻¹) (-1 / (w-1)^2) w := by
      have h0 := ((hasDerivAt_id w).sub_const 1).inv h1
      exact h0
    have hp : HasDerivAt (fun y : ℂ => aeval y (pQ n))
        (aeval ((w-1)⁻¹) (derivative (pQ n))) ((w-1)⁻¹) :=
      Polynomial.hasDerivAt_aeval (pQ n) ((w-1)⁻¹)
    have hd2 := HasDerivAt.comp (h₂ := fun y : ℂ => aeval y (pQ n))
      (h := fun w : ℂ => (w-1)⁻¹) w hp hd
    have hd3 : deriv (fun w : ℂ => aeval ((w-1)⁻¹) (pQ n)) w
        = aeval ((w-1)⁻¹) (derivative (pQ n)) * (-1 / (w-1)^2) := hd2.deriv
    rw [hG, hev.deriv_eq, hd3]
    simp only [pQ, map_mul, map_neg, map_add, map_pow, aeval_X]
    generalize aeval ((w-1)⁻¹) (derivative (pQ n)) = P
    field_simp
    ring

noncomputable def T (q : ℕ) : ℚ[X] :=
  C (-(1:ℚ)/q) * ∑ j ∈ Finset.range q, ∑ i ∈ Finset.range j, X^i

lemma T_spec (q : ℕ) (hq : 0 < q) (w : ℂ) (hw : w^q = 1) (hw1 : w ≠ 1) :
    aeval w (T q) = (w-1)⁻¹ := by
  have h1 : w - 1 ≠ 0 := sub_ne_zero.2 hw1
  apply eq_inv_of_mul_eq_one_left
  simp only [T, map_mul, aeval_C, map_sum, map_pow, aeval_X]
  have h2 : (∑ j ∈ Finset.range q, ∑ i ∈ Finset.range j, w^i) * (w - 1) = -(q:ℂ) := by
    rw [Finset.sum_mul]
    simp only [geom_sum_mul]
    rw [Finset.sum_sub_distrib]
    have h3 : (∑ j ∈ Finset.range q, w^j) = 0 := by
      have := geom_sum_mul w q
      rw [hw, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_right h1
    simp [h3]
  rw [mul_assoc, h2]
  have : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [eq_ratCast]
  push_cast
  field_simp

noncomputable def U (q k : ℕ) : ℚ[X] :=
  (C (((-1:ℚ)^(k-1)) / ((k-1).factorial : ℚ)) * pQ (k-1)).comp (T q)

noncomputable def Rk (k : ℕ) (z : ℂ) : ℂ :=
  (((-1 : ℂ) ^ (k - 1)) / (Nat.factorial (k - 1) : ℂ)) * G (k-1) z

lemma U_spec (q k : ℕ) (hq : 0 < q) (w : ℂ) (hw : w^q = 1) (hw1 : w ≠ 1) :
    aeval w (U q k) = Rk k w := by
  rw [U, aeval_comp, T_spec q hq w hw hw1, map_mul, aeval_C, Rk, G_eq _ w hw1]
  congr 1
  simp

lemma galois (q k : ℕ) (hq : 3 ≤ q) (H : Finset ℕ) (hH : ∀ a ∈ H, 1 ≤ a ∧ a < q)
    (c : ℕ → ℚ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ q)
    (h : ∑ a ∈ H, (c a : ℂ) * Rk k (ζ^a) = 0) (b : ℕ) (hb : b.Coprime q) :
    ∑ a ∈ H, (c a : ℂ) * Rk k (ζ^(a*b)) = 0 := by
  have hq0 : 0 < q := by omega
  have hev : ∀ b : ℕ, b.Coprime q →
      aeval (ζ^b) (∑ a ∈ H, C (c a) * (U q k).comp (X^a)) =
        ∑ a ∈ H, (c a : ℂ) * Rk k (ζ^(a*b)) := by
    intro b hb
    simp only [map_sum, map_mul, aeval_C, aeval_comp, map_pow, aeval_X, eq_ratCast]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← pow_mul, mul_comm b a]
    congr 1
    apply U_spec q k hq0
    · rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · intro h1
      have h2 := (hζ.pow_eq_one_iff_dvd _).1 h1
      have h3 : q ∣ a := (hb.symm).dvd_of_dvd_mul_right h2
      have h4 := hH a ha
      have h5 := Nat.le_of_dvd (by omega) h3
      omega
  have h1 : aeval ζ (∑ a ∈ H, C (c a) * (U q k).comp (X^a)) = 0 := by
    have h2 := hev 1 (Nat.coprime_one_left q)
    simp only [pow_one, mul_one] at h2
    rw [h2, h]
  have hmin := minpoly.dvd ℚ ζ h1
  have hζb : IsPrimitiveRoot (ζ^b) q := hζ.pow_of_coprime b hb
  have e1 := Polynomial.cyclotomic_eq_minpoly_rat hζ hq0
  have e2 := Polynomial.cyclotomic_eq_minpoly_rat hζb hq0
  rw [← e1, e2] at hmin
  obtain ⟨W, hW⟩ := hmin
  rw [← hev b hb, hW, map_mul, minpoly.aeval, zero_mul]

lemma card_half (q : ℕ) (hq : 3 ≤ q) :
    2 * ((Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime]
  have hdis : Disjoint ((Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q))
      (((Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q)).image (fun a => q - a)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_image] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
    have h2 : q = 2 * b := by omega
    have h3 : b ∣ Nat.gcd b q := Nat.dvd_gcd dvd_rfl (h2 ▸ Dvd.intro_left 2 rfl)
    have h4 : Nat.gcd b q = 1 := hb.2
    rw [h4] at h3
    have h5 := Nat.dvd_one.1 h3
    omega
  have hunion : (Finset.range q).filter (fun a => q.Coprime a) =
      ((Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q)) ∪
      (((Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q)).image (fun a => q - a)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image,
      Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      have ha0 : a ≠ 0 := by
        rintro rfl
        simp at h2
        omega
      by_cases h : a ≤ q / 2
      · left; exact ⟨⟨by omega, h⟩, h2.symm⟩
      · right
        refine ⟨q - a, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        exact (Nat.coprime_self_sub_left h1.le).2 h2.symm
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨b, ⟨⟨h1, h2⟩, h3⟩, rfl⟩)
      · exact ⟨by omega, h3.symm⟩
      · refine ⟨by omega, ?_⟩
        have h4 : b ≤ q := by omega
        exact ((Nat.coprime_self_sub_left h4).2 h3).symm
  rw [hunion, Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn, two_mul]
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
  simp only at hab
  omega

noncomputable def zt (q : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))

noncomputable def A (q k : ℕ) (j : ZMod q) : ℂ :=
  ∑' m : ℕ, (1 : ℂ) / ((m : ℂ) + (j.val : ℂ) / (q : ℂ)) ^ k

noncomputable def Dz (q k : ℕ) (j : ZMod q) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) ^ k * Rk k (zt q ^ j.val)

lemma summA (k : ℕ) (hk : 2 ≤ k) (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun m : ℕ => (1 : ℂ) / ((m : ℂ) + (x : ℂ)) ^ k) := by
  rw [← summable_nat_add_iff 1]
  have hs : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by
    have h0 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine h0.congr fun m => ?_
    push_cast
    rfl
  refine Summable.of_norm_bounded hs fun m => ?_
  have h1 : ((↑(m + 1) : ℂ) + (x : ℂ)) = (((m : ℝ) + 1 + x : ℝ) : ℂ) := by push_cast; ring
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [h1, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1 + x) ^ k :=
    le_trans (pow_le_pow_right₀ (by linarith) hk) (pow_le_pow_left₀ (by positivity) (by linarith) k)
  exact one_div_le_one_div_of_le (by positivity) h2

lemma charsum (q k : ℕ) [NeZero q] (hk : 2 ≤ k) (χ : DirichletCharacter ℂ q) :
    ∑ j : ZMod q, χ j * A q k j = (q : ℂ) ^ k * LSeries (fun n : ℕ => χ (n : ZMod q)) k := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have hk1 : (1 : ℝ) < ((k : ℂ)).re := by
    rw [Complex.natCast_re]; exact_mod_cast hk
  have hs := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hk1
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [LSeries, Nat.sumByResidueClasses hs q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hterm : ∀ m : ℕ, LSeries.term (fun n : ℕ => χ (n : ZMod q)) k (j.val + q * m) =
      χ j / (q : ℂ) ^ k * ((1 : ℂ) / ((m : ℂ) + (j.val : ℂ) / (q : ℂ)) ^ k) := by
    intro m
    rw [LSeries.term_of_ne_zero' hk0, Complex.cpow_natCast]
    have e0 : ((↑(j.val + q * m) : ℕ) : ZMod q) = j := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    have e1 : (m : ℂ) + (j.val : ℂ) / (q : ℂ) = ((↑(j.val + q * m) : ℕ) : ℂ) / (q : ℂ) := by
      push_cast
      field_simp
      ring
    rw [e0, e1, div_pow, one_div_div, div_mul_div_comm, mul_comm (χ j), mul_div_mul_left _ _ (pow_ne_zero k hq0)]
  simp_rw [hterm]
  have hqk : (q : ℂ) ^ k ≠ 0 := pow_ne_zero k hq0
  rw [tsum_mul_left, A, ← mul_assoc]
  congr 1
  rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hqk, mul_one]

lemma Dz_eq (q k : ℕ) [NeZero q] (hk : 2 ≤ k) (j : ZMod q) (hj : j ≠ 0) :
    Dz q k j = A q k j + (-1) ^ k * A q k (-j) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have hjpos : 0 < j.val := Nat.pos_of_ne_zero (by rwa [Ne, ZMod.val_eq_zero])
  have hjlt : j.val < q := ZMod.val_lt j
  have hjr : (0 : ℝ) < (j.val : ℝ) := Nat.cast_pos.2 hjpos
  have hx0 : (0 : ℝ) < (j.val : ℝ) / q := by positivity
  have hx1 : (j.val : ℝ) / q < 1 := by
    rw [div_lt_one hq0]; exact_mod_cast hjlt
  have hkey := key k hk ((j.val : ℝ) / q) hx0 hx1
  have s1 := summA k hk ((j.val : ℝ) / q) hx0.le
  have s2 := summA k hk (1 - (j.val : ℝ) / q) (by linarith)
  have hX : ((((j.val : ℝ) / q : ℝ)) : ℂ) = (j.val : ℂ) / (q : ℂ) := by push_cast; rfl
  have hX2 : (((1 - (j.val : ℝ) / q : ℝ)) : ℂ) = 1 - (j.val : ℂ) / (q : ℂ) := by push_cast; rfl
  rw [hX] at hkey s1
  rw [hX2] at s2
  have he : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j.val : ℂ) / (q : ℂ))) = zt q ^ j.val := by
    rw [zt, ← Complex.exp_nat_mul]; congr 1; ring
  rw [he] at hkey
  have hneg : (((-j).val : ℕ) : ℂ) / (q : ℂ) = 1 - (j.val : ℂ) / (q : ℂ) := by
    simp only [ZMod.neg_val, hj, ↓reduceIte]
    rw [Nat.cast_sub hjlt.le]; field_simp
  refine Eq.trans hkey ?_
  have e : ∀ m : ℕ, ((-1 : ℂ) ^ k) / (((m : ℂ) + 1 - (j.val : ℂ) / (q : ℂ)) ^ k) =
      (-1) ^ k * ((1 : ℂ) / ((m : ℂ) + (1 - (j.val : ℂ) / (q : ℂ))) ^ k) := by
    intro m
    rw [mul_one_div, add_sub_assoc]
  simp_rw [e]
  rw [Summable.tsum_add s1 (s2.mul_left _), tsum_mul_left, A, A, hneg]

lemma charsumD (q k : ℕ) [NeZero q] (hq : 3 ≤ q) (hk : 2 ≤ k) (χ : DirichletCharacter ℂ q) :
    ∑ j : ZMod q, χ j * Dz q k j =
      (1 + (-1) ^ k * χ (-1)) * ((q : ℂ) ^ k * LSeries (fun n : ℕ => χ (n : ZMod q)) k) := by
  have : Fact (1 < q) := ⟨by omega⟩
  have h0 : χ 0 = 0 := χ.map_nonunit not_isUnit_zero
  have h1 : ∀ j : ZMod q, χ j * Dz q k j = χ j * A q k j + (-1) ^ k * (χ j * A q k (-j)) := by
    intro j
    by_cases hj : j = 0
    · subst hj; simp [h0]
    · rw [Dz_eq q k hk j hj]; ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, charsum q k hk χ]
  have h2 : ∑ j : ZMod q, χ j * A q k (-j) =
      χ (-1) * ((q : ℂ) ^ k * LSeries (fun n : ℕ => χ (n : ZMod q)) k) := by
    rw [← charsum q k hk χ, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ fun j => ?_
    simp only [Equiv.neg_apply]
    rw [← mul_assoc, ← map_mul, neg_one_mul, neg_neg]
  rw [h2]; ring

lemma neg_inv_unit (q : ℕ) (u : (ZMod q)ˣ) : (-(u : ZMod q))⁻¹ = -(u : ZMod q)⁻¹ := by
  rw [← Units.val_neg, ZMod.inv_coe_unit, ZMod.inv_coe_unit, inv_neg, Units.val_neg]

lemma core (q k : ℕ) (hq : 3 ≤ q) (hk : 2 ≤ k) (c : ℕ → ℚ)
    (h : ∑ a ∈ (Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q),
      (c a : ℂ) * Rk k (zt q ^ a) = 0) :
    ∀ a0 ∈ (Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q), c a0 = 0 := by
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < q) := ⟨by omega⟩
  have hHmem : ∀ a ∈ (Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q),
      1 ≤ a ∧ a ≤ q / 2 ∧ Nat.Coprime a q := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    exact ⟨ha.1.1, ha.1.2, ha.2⟩
  generalize hHdef : (Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q) = H at h hHmem ⊢
  have hζ : IsPrimitiveRoot (zt q) q := Complex.isPrimitiveRoot_exp q (by omega)
  have hstar := galois q k hq H
    (fun a ha => ⟨(hHmem a ha).1, by have := (hHmem a ha).2.1; omega⟩) c (zt q) hζ h
  have hss : ∀ u : (ZMod q)ˣ, ∑ a ∈ H, (c a : ℂ) * Dz q k ((a : ZMod q) * u) = 0 := by
    intro u
    have h1 := hstar (u : ZMod q).val (ZMod.val_coe_unit_coprime u)
    have h2 : ∀ a : ℕ, Dz q k ((a : ZMod q) * u) =
        (2 * (Real.pi : ℂ) * Complex.I) ^ k * Rk k (zt q ^ (a * (u : ZMod q).val)) := by
      intro a
      have h3 : ((a : ZMod q) * (u : ZMod q)).val = (a * (u : ZMod q).val) % q := by
        rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [Dz, h3, ← pow_eq_pow_mod _ hζ.pow_eq_one]
    simp_rw [h2]
    have h4 : ∑ a ∈ H, (c a : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I) ^ k *
        Rk k (zt q ^ (a * (u : ZMod q).val))) =
        (2 * (Real.pi : ℂ) * Complex.I) ^ k * ∑ a ∈ H, (c a : ℂ) *
          Rk k (zt q ^ (a * (u : ZMod q).val)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [h4, h1, mul_zero]
  have hχ : ∀ χ : DirichletCharacter ℂ q,
      (1 + (-1) ^ k * χ (-1)) * ∑ a ∈ H, (c a : ℂ) * χ ((a : ZMod q)⁻¹) = 0 := by
    intro χ
    have hL : (q : ℂ) ^ k * LSeries (fun n : ℕ => χ (n : ZMod q)) k ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) ?_
      refine DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ ?_
      rw [Complex.natCast_re]; exact_mod_cast hk
    have hS : ∑ j : ZMod q, χ j * ∑ a ∈ H, (c a : ℂ) * Dz q k ((a : ZMod q) * j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : IsUnit j
      · obtain ⟨u, rfl⟩ := hj
        rw [hss u, mul_zero]
      · rw [χ.map_nonunit hj, zero_mul]
    have hT : ∀ a ∈ H, ∑ j : ZMod q, χ j * Dz q k ((a : ZMod q) * j) =
        χ ((a : ZMod q)⁻¹) * ((1 + (-1) ^ k * χ (-1)) *
          ((q : ℂ) ^ k * LSeries (fun n : ℕ => χ (n : ZMod q)) k)) := by
      intro a ha
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a q).2 (hHmem a ha).2.2
      rw [← hu, ZMod.inv_coe_unit, ← charsumD q k hq hk χ, Finset.mul_sum]
      refine Fintype.sum_equiv (Units.mulLeft u) _ _ fun j => ?_
      rw [Units.mulLeft_apply, ← mul_assoc, ← map_mul, ← mul_assoc, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_mul]
    have hS2 : (∑ a ∈ H, (c a : ℂ) * χ ((a : ZMod q)⁻¹)) * (1 + (-1) ^ k * χ (-1)) *
        ((q : ℂ) ^ k * LSeries (fun n : ℕ => χ (n : ZMod q)) k) = 0 := by
      rw [← hS]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha => ?_
      have e : ∑ j : ZMod q, χ j * ((c a : ℂ) * Dz q k ((a : ZMod q) * j)) =
          (c a : ℂ) * ∑ j : ZMod q, χ j * Dz q k ((a : ZMod q) * j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, hT a ha]; ring
    rcases mul_eq_zero.1 hS2 with h3 | h3
    · rw [mul_comm]; exact h3
    · exact absurd h3 hL
  intro a0 ha0
  have hfin : ∑ χ : DirichletCharacter ℂ q, χ (a0 : ZMod q) *
      ((1 + (-1) ^ k * χ (-1)) * ∑ a ∈ H, (c a : ℂ) * χ ((a : ZMod q)⁻¹)) = 0 :=
    Finset.sum_eq_zero fun χ _ => by rw [hχ χ, mul_zero]
  have hterm : ∀ χ : DirichletCharacter ℂ q, χ (a0 : ZMod q) *
      ((1 + (-1) ^ k * χ (-1)) * ∑ a ∈ H, (c a : ℂ) * χ ((a : ZMod q)⁻¹)) =
      ∑ a ∈ H, (c a : ℂ) * (χ ((a : ZMod q)⁻¹) * χ (a0 : ZMod q) +
        (-1) ^ k * (χ ((-(a : ZMod q))⁻¹) * χ (a0 : ZMod q))) := by
    intro χ
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a q).2 (hHmem a ha).2.2
    rw [← hu, neg_inv_unit, ← neg_one_mul ((u : ZMod q)⁻¹), map_mul]
    ring
  simp_rw [hterm] at hfin
  rw [Finset.sum_comm] at hfin
  have hsum : ∀ a ∈ H, ∑ χ : DirichletCharacter ℂ q, (c a : ℂ) *
      (χ ((a : ZMod q)⁻¹) * χ (a0 : ZMod q) +
        (-1) ^ k * (χ ((-(a : ZMod q))⁻¹) * χ (a0 : ZMod q))) =
      (c a : ℂ) * (if a = a0 then (q.totient : ℂ) else 0) := by
    intro a ha
    have hu := (ZMod.isUnit_iff_coprime a q).2 (hHmem a ha).2.2
    have ha' := hHmem a ha
    have ha0' := hHmem a0 ha0
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu.neg]
    have e1 : ((a : ZMod q) = (a0 : ZMod q)) ↔ a = a0 := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have e2 : ¬ (-(a : ZMod q) = (a0 : ZMod q)) := by
      intro h
      have h1 : ((a0 + a : ℕ) : ZMod q) = 0 := by rw [Nat.cast_add, ← h]; ring
      rw [ZMod.natCast_eq_zero_iff] at h1
      have h2 := Nat.le_of_dvd (by omega) h1
      have h3 : q = a * 2 := by omega
      have h4 : a ∣ Nat.gcd a q := Nat.dvd_gcd dvd_rfl ⟨2, h3⟩
      have h5 : Nat.gcd a q = 1 := ha'.2.2
      rw [h5] at h4
      have h6 := Nat.dvd_one.1 h4
      omega
    simp only [e2, ↓reduceIte, mul_zero, add_zero, e1]
  rw [Finset.sum_congr rfl hsum] at hfin
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', ha0, ↓reduceIte] at hfin
  have hφ : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.totient_pos.2 (by omega)).ne'
  exact_mod_cast (mul_eq_zero.1 hfin).resolve_right hφ

end Es2Aux

theorem Conjectures.Erdos.Ms20Wc1ChowlaMilnorSameParityCotangentQRank : (∀ (q k : ℕ),
  3 ≤ q → 2 ≤ k →
  let op : (ℂ → ℂ) → (ℂ → ℂ) := fun g w => w * deriv g w
  let R_cot : ℂ → ℂ := fun z =>
    (((-1 : ℂ) ^ (k - 1)) / (Nat.factorial (k - 1) : ℂ)) *
      ((op^[k - 1]) (fun w => (w + 1) / (2 * (w - 1))) z)
  let halfUnits : Finset ℕ := (Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q)
  let zeta : ℕ → ℂ := fun a =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (q : ℂ))
  2 * halfUnits.card = Nat.totient q ∧
  (∀ a ∈ halfUnits,
    ((2 * (Real.pi : ℂ) * Complex.I) ^ k) * R_cot (zeta a) =
      ∑' m : ℕ,
        ((1 : ℂ) / (((m : ℂ) + (a : ℂ) / (q : ℂ)) ^ k) +
         ((-1 : ℂ) ^ k) / (((m : ℂ) + 1 - (a : ℂ) / (q : ℂ)) ^ k))) ∧
  LinearIndependent ℚ (fun a : ↥halfUnits => R_cot (zeta a.val))) := by
  intro q k hq hk op R_cot halfUnits zeta
  have hR : ∀ z, R_cot z = Es2Aux.Rk k z := fun z => rfl
  have hz : ∀ a : ℕ, zeta a = Es2Aux.zt q ^ a := by
    intro a
    show Complex.exp _ = Complex.exp _ ^ a
    rw [← Complex.exp_nat_mul]; congr 1; ring
  refine ⟨Es2Aux.card_half q hq, ?_, ?_⟩
  · intro a ha
    have ha3 := Finset.mem_filter.1 ha
    have ha' := Finset.mem_Icc.1 ha3.1
    have har : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.2 (by omega)
    have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
    have hx0 : (0 : ℝ) < (a : ℝ) / q := by positivity
    have hx1 : (a : ℝ) / q < 1 := by
      rw [div_lt_one hqr]
      have : a < q := by omega
      exact_mod_cast this
    have hkey := Es2Aux.key k hk ((a : ℝ) / q) hx0 hx1
    have e : ((((a : ℝ) / q : ℝ)) : ℂ) = (a : ℂ) / (q : ℂ) := by push_cast; rfl
    have e2 : 2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (q : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (q : ℂ) := by ring
    rw [e, e2] at hkey
    exact hkey
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hc : ∀ j : ↥halfUnits,
        (fun a : ℕ => if h : a ∈ halfUnits then g ⟨a, h⟩ else 0) j.val = g j := by
      intro j
      simp only [j.2, ↓reduceDIte, Subtype.coe_eta]
    have h1 : ∑ a ∈ halfUnits,
        (((fun a : ℕ => if h : a ∈ halfUnits then g ⟨a, h⟩ else 0) a : ℚ) : ℂ) *
          Es2Aux.Rk k (Es2Aux.zt q ^ a) = 0 := by
      rw [← Finset.sum_coe_sort halfUnits (fun a : ℕ =>
        (((fun a : ℕ => if h : a ∈ halfUnits then g ⟨a, h⟩ else 0) a : ℚ) : ℂ) *
          Es2Aux.Rk k (Es2Aux.zt q ^ a)), ← hg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hc j, Rat.smul_def, hz, hR]
    have h2 := Es2Aux.core q k hq hk _ h1 i.val i.2
    exact (hc i).symm.trans h2
end

section
open Finset
namespace CotangentPath

variable {T : ℕ → ℚ} {l h m : ℕ} {σ A : ℚ}

theorem single_odd (hl : 0 < l) (hh : 0 < h) (ha : 1 < A)
    (symm : reflect ((2*l+1)*h) σ T) (one : law (2*l+1) h A T)
    (small : early (l*h) T) :
    ∀ j < (2*l+1)*h, T j = 0 := by
  apply one_gap (by omega) hh (by ring) ha symm one small
  have e := one 0 hh
  simp only [zero_add, mul_zero] at e
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)), mul_zero] at e
  · exact fixed (Or.inr (by rw [abs_of_pos (by linarith : 0 < A)]; exact ha)) e
  intro i hi ne
  have pos : 0 < h*i := Nat.mul_pos hh (by omega)
  by_cases close : i ≤ l
  · exact small _ pos (by rw [Nat.mul_comm l]; exact Nat.mul_le_mul_left _ close)
  have up := mem_range.mp hi
  have bound : h*i < (2*l+1)*h := by
    rw [Nat.mul_comm (2*l+1)]
    exact Nat.mul_lt_mul_of_pos_left up hh
  have t := symm ((2*l+1)*h-h*i) (by omega) (by omega)
  have k := Nat.mul_le_mul_left h (show l+1 ≤ i by omega)
  have a : (2*l+1)*h-h*i ≤ l*h := by
    apply Nat.sub_le_iff_le_add.mpr
    nlinarith
  rw [Nat.sub_sub_self bound.le, small ((2*l+1)*h-h*i) (by omega) a, mul_zero] at t
  exact t

theorem single_two (hm : 0 < m) (ha : 1 < A)
    (symm : reflect (2*(2*m)) σ T) (one : law 2 (2*m) A T)
    (small : early m T) :
    ∀ j < 2*(2*m), T j = 0 := by
  apply one_gap (by omega) (by omega) (by omega) ha symm one small
  have mid := one m (by omega)
  have high := symm m hm (by omega)
  rw [small m hm le_rfl, mul_zero, show 2*(2*m)-m = m+2*m by omega] at high
  rw [sum_range_succ, sum_range_one, mul_zero, add_zero, mul_one, high,
    small m hm le_rfl, add_zero] at mid
  have z : T (2*m) = 0 := (mul_eq_zero.mp mid.symm).resolve_left (by linarith)
  have e := one 0 (by omega)
  rw [sum_range_succ, sum_range_one, mul_zero, add_zero, mul_one, zero_add, z, add_zero,
    mul_zero] at e
  exact fixed (Or.inr (by rw [abs_of_pos (by linarith : 0 < A)]; exact ha)) e

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {C : ℕ → V} {n p q w h a b : ℕ} {A σ : ℚ}

def start (C : ℕ → V) (w : ℕ) (i : Fin w) : V := C (i.val+1)

def spans (n w : ℕ) (C : ℕ → V) : Prop :=
  ∀ j < n, C j ∈ Submodule.span ℚ (Set.range (start C w))

def mirror (n : ℕ) (σ : ℚ) (C : ℕ → V) : Prop :=
  ∀ j, 0 < j → j < n → C (n-j) = σ • C j

def distribute (p q : ℕ) (A : ℚ) (C : ℕ → V) : Prop :=
  ∀ i < q, ∑ j ∈ range p, C (i+q*j) = A • C (p*i)

lemma mirror.map (r : mirror n σ C) (f : V →ₗ[ℚ] ℚ) : reflect n σ (f ∘ C) := by
  intro i lo hi
  simp only [Function.comp_apply, r _ lo hi, map_smul, smul_eq_mul]

lemma distribute.map (d : distribute p q A C) (f : V →ₗ[ℚ] ℚ) : law p q A (f ∘ C) := by
  intro i hi
  simpa only [Function.comp_apply, map_sum, map_smul, smul_eq_mul]
    using congrArg f (d i hi)

lemma transfer
    (unique : ∀ f : V →ₗ[ℚ] ℚ, early w (f ∘ C) → ∀ j < n, f (C j) = 0) :
    spans n w C := by
  intro j hj
  by_contra no
  obtain ⟨f, ne, le⟩ := Submodule.exists_le_ker_of_notMem no
  refine ne (unique f ?_ j hj)
  intro i lo hi
  have mem : C i ∈ Set.range (start C w) := by
    refine ⟨⟨i-1, by omega⟩, ?_⟩
    change C (i-1+1) = C i
    rw [Nat.sub_add_cancel lo]
  exact LinearMap.mem_ker.mp (le (Submodule.subset_span mem))

theorem span_two (data : good p q w a b σ h)
    (r : mirror (h*(p*q)) σ C) (d : distribute p (h*q) a C)
    (e : distribute q (h*p) b C) :
    spans (h*(p*q)) (h*w) C := by
  apply transfer
  intro f small
  exact data _ (r.map f) (d.map f) (e.map f) small

theorem span_odd {l : ℕ} (hl : 0 < l) (hh : 0 < h) (ha : 1 < A)
    (r : mirror ((2*l+1)*h) σ C) (d : distribute (2*l+1) h A C) :
    spans ((2*l+1)*h) (l*h) C := by
  apply transfer
  intro f small
  exact single_odd hl hh ha (r.map f) (d.map f) small

theorem span_four {m : ℕ} (hm : 0 < m) (ha : 1 < A)
    (r : mirror (2*(2*m)) σ C) (d : distribute 2 (2*m) A C) :
    spans (2*(2*m)) m C := by
  apply transfer
  intro f small
  exact single_two hm ha (r.map f) (d.map f) small

theorem change_basis (readings : spans n w C) (old : Fin w → ℕ)
    (bounds : ∀ i, old i < n) (known : LinearIndependent ℚ (C ∘ old)) :
    LinearIndependent ℚ (start C w) := by
  classical
  rw [linearIndependent_iff_notMem_span]
  intro i in_span
  let s := (univ : Finset (Fin w)).erase i
  let u := s.image (start C w)
  have eq : (u : Set V) = start C w '' (Set.univ \ {i}) := by
    rw [show u = s.image (start C w) from rfl, coe_image]
    congr 1
    ext j
    simp [s]
  let U := Submodule.span ℚ (u : Set V)
  have all : Submodule.span ℚ (Set.range (start C w)) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases t : j = i
    · subst j
      unfold U
      rw [eq]
      exact in_span
    apply Submodule.subset_span
    rw [eq]
    exact Set.mem_image_of_mem _ (by simp [t])
  have lower : Submodule.span ℚ (Set.range (C ∘ old)) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact all (readings _ (bounds j))
  let _ : Module.Finite ℚ U := Module.Finite.span_of_finite ℚ u.finite_toSet
  have rank := Submodule.finrank_mono lower
  rw [finrank_span_eq_card known, Fintype.card_fin] at rank
  have up : Module.finrank ℚ U ≤ s.card :=
    (finrank_span_finset_le_card (R := ℚ) u).trans card_image_le
  have size : s.card = w-1 := by simp [s]
  have hi := i.isLt
  omega

end CotangentPath
end

section
open Finset
namespace CotangentPath

def halfUnits (n : ℕ) : Finset ℕ := (Icc 1 (n / 2)).filter (fun a => Nat.Coprime a n)

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {n p q k : ℕ} {C : ℕ → V}

structure Inputs (n k : ℕ) (C : ℕ → V) : Prop where
  positive : 0 < k
  reflection : mirror n ((-1)^k) C
  grouping : ∀ p q, 1 < p → 0 < q → n = p*q → distribute p q ↑(p^k) C
  size : 2 * (halfUnits n).card = n.totient
  primitive : LinearIndependent ℚ (fun i : ↥(halfUnits n) => C i.val)

def initialBasis (n : ℕ) (C : ℕ → V) : Prop :=
  spans n (n.totient/2) C ∧ LinearIndependent ℚ (start C (n.totient/2))

inductive Shape : ℕ → Prop where
  | one {p : ℕ} (hp : p.Prime) (u : ℕ) : Shape (p^(u+1))
  | two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q) (u v : ℕ) :
      Shape (p^(u+1)*q^(v+1))

lemma Inputs.finish {w : ℕ} (data : Inputs n k C) (hn : 3 ≤ n)
    (count : n.totient = 2*w) (sp : spans n w C) : initialBasis n C := by
  have card : Fintype.card ↥(halfUnits n) = w := by
    rw [Fintype.card_coe]
    have := data.size
    omega
  let e := (Fintype.equivFinOfCardEq card).symm
  unfold initialBasis
  rw [show n.totient / 2 = w by omega]
  refine ⟨sp, change_basis sp (fun i => (e i).val) ?_ (data.primitive.comp e e.injective)⟩
  intro i
  have := (mem_Icc.mp (mem_filter.mp (e i).property).1).2
  omega

lemma Inputs.step (data : Inputs n k C) (hp : 1 < p) : 1 < p^k :=
  Nat.one_lt_pow data.positive.ne' hp

theorem Inputs.one (hp : p.Prime) (u : ℕ) (hn : 3 ≤ p^(u+1))
    (data : Inputs (p^(u+1)) k C) : initialBasis (p^(u+1)) C := by
  have ht := Nat.totient_prime_pow hp (show 0 < u+1 by omega)
  rw [Nat.add_sub_cancel] at ht
  rcases hp.eq_two_or_odd with e | odd
  · subst p
    cases u with
    | zero => norm_num at hn
    | succ u =>
      have eq : 2^(u+1+1) = 2*(2*2^u) := by ring
      apply data.finish hn (w := 2^u)
      · rw [ht, pow_succ]
        ring
      rw [eq] at data ⊢
      exact span_four (by positivity) (A := ↑((2:ℕ)^k))
        (by exact_mod_cast data.step (show 1 < 2 by decide)) data.reflection
        (data.grouping 2 _ (by decide) (by positivity) rfl)
  · obtain ⟨l, hl, rfl⟩ : ∃ l, 0 < l ∧ p = 2*l+1 :=
      ⟨p/2, by have := hp.two_le; omega, by omega⟩
    have eq : (2*l+1)^(u+1) = (2*l+1)*(2*l+1)^u := by ring
    apply data.finish hn (w := l*(2*l+1)^u)
    · rw [ht, Nat.add_sub_cancel]
      ring
    rw [eq] at data ⊢
    exact span_odd hl (by positivity) (A := ↑((2*l+1)^k))
      (by exact_mod_cast data.step hp.one_lt) data.reflection
      (data.grouping _ _ hp.one_lt (by positivity) rfl)

theorem Inputs.two (hp : p.Prime) (hq : q.Prime) (lt : p < q) (u v : ℕ)
    (hn : 3 ≤ p^(u+1)*q^(v+1)) (data : Inputs (p^(u+1)*q^(v+1)) k C) :
    initialBasis (p^(u+1)*q^(v+1)) C := by
  have ht : (p^(u+1)*q^(v+1)).totient = p^u*(p-1)*(q^v*(q-1)) := by
    rw [Nat.totient_mul (Nat.coprime_pow_primes _ _ hp hq lt.ne),
      Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hq (by omega),
      Nat.add_sub_cancel, Nat.add_sub_cancel]
  have sign : |(-1 : ℚ)^k| = 1 := by simp [abs_pow]
  have cp := Nat.coprime_primes hq hp |>.mpr lt.ne'
  have eq : p^(u+1)*q^(v+1) = p^u*q^v*(p*q) := by ring
  have hp0 := hp.pos
  have hq0 := hq.pos
  have d := data.grouping p (p^u*q^v*q) hp.one_lt (by positivity) (by ring)
  have e := data.grouping q (p^u*q^v*p) hq.one_lt (by positivity) (by ring)
  have lo := hp.two_le
  obtain ⟨m, hm, rfl⟩ : ∃ m, 0 < m ∧ q = 2*m+1 :=
    ⟨q/2, by omega, by have := hq.eq_two_or_odd; omega⟩
  rcases hp.eq_two_or_odd with rfl | odd
  · apply data.finish hn (w := 2^u*(2*m+1)^v*m)
    · rw [ht, Nat.add_sub_cancel]
      ring
    rw [eq] at data ⊢
    exact span_two (even_powers hm sign (data.step hp.one_lt) (data.step hq.one_lt) u v)
      data.reflection d e
  · obtain ⟨l, hl, rfl⟩ : ∃ l, 0 < l ∧ p = 2*l+1 := ⟨p/2, by omega, by omega⟩
    apply data.finish hn (w := (2*l+1)^u*(2*m+1)^v*(2*l*m))
    · rw [ht, Nat.add_sub_cancel, Nat.add_sub_cancel]
      ring
    rw [eq] at data ⊢
    exact span_two (odd_powers hl (by omega) cp sign (data.step hp.one_lt)
      (data.step hq.one_lt) u v) data.reflection d e

theorem Inputs.basis (hn : 3 ≤ n) (shape : Shape n) (data : Inputs n k C) :
    initialBasis n C := by
  cases shape with
  | one hp u => exact data.one hp u hn
  | two hp hq lt u v => exact data.two hp hq lt u v hn

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {k n p q : ℕ}

noncomputable def hurwitz (k : ℕ) (x : ℝ) : ℂ :=
  ∑' m : ℕ, 1 / ((m : ℂ) + x)^k

noncomputable def bilateral (n k a : ℕ) : ℂ :=
  hurwitz k (a / (n : ℝ)) + (-1)^k * hurwitz k (1 - a / (n : ℝ))

def summableRows (k : ℕ) : Prop :=
  ∀ x : ℝ, Summable fun m : ℕ => (1 : ℂ) / ((m : ℂ) + x)^k

lemma residue_sum [NeZero p] (f : ℕ → ℂ) :
    ∑ j ∈ range p, f j = ∑ j : ZMod p, f j.val := by
  exact sum_bij' (fun i _ => (i : ZMod p)) (fun j _ => j.val)
    (fun _ _ => mem_univ _) (fun j _ => mem_range.mpr (ZMod.val_lt j))
    (fun _ h => ZMod.val_natCast_of_lt (mem_range.mp h))
    (fun j _ => ZMod.natCast_zmod_val j)
    (fun i hi => congrArg f (ZMod.val_natCast_of_lt (mem_range.mp hi)).symm)

lemma hurwitz_multiply (s : summableRows k) (hp : 0 < p) (x : ℝ) :
    ∑ j ∈ range p, hurwitz k ((x+j)/p) = (p:ℂ)^k * hurwitz k x := by
  let _ : NeZero p := ⟨hp.ne'⟩
  rw [residue_sum, hurwitz, Nat.sumByResidueClasses (s x) p, mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [hurwitz, ← tsum_mul_left]
  refine tsum_congr (fun m => ?_)
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have eq : (m : ℂ) + (((x + j.val) / p : ℝ) : ℂ) =
      ((↑(j.val + p*m) : ℂ) + x) / p := by
    push_cast
    field_simp
    ring
  rw [eq, div_pow, one_div_div, mul_one_div]

lemma bilateral_reflection (hn : 0 < n) (k : ℕ) :
    mirror n ((-1)^k) (bilateral n k) := by
  intro a _ ha
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have eq : ((n-a : ℕ) : ℝ) / n = 1 - a/(n:ℝ) := by
    rw [Nat.cast_sub ha.le, sub_div, div_self hn']
  have e : (-1:ℂ)^k * (-1)^k = 1 := by rw [← mul_pow]; simp
  rw [bilateral, eq, sub_sub_cancel, bilateral, Rat.smul_def]
  push_cast
  rw [mul_add, ← mul_assoc, e, one_mul, add_comm]

theorem bilateral_grouping (s : summableRows k) (hp : 0 < p) (hq : 0 < q) :
    distribute p q ↑(p^k) (bilateral (p*q) k) := by
  intro a _
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have shift : ∀ j : ℕ, (↑(a+q*j) : ℝ) / ↑(p*q) = (a/(q:ℝ) + j) / p := by
    intro j
    push_cast
    field_simp
  have endpoint : (↑(p*a) : ℝ) / ↑(p*q) = a / (q:ℝ) := by
    push_cast
    field_simp
  have rev : ∑ j ∈ range p, hurwitz k (1 - (a/(q:ℝ) + j) / p) =
      ∑ j ∈ range p, hurwitz k ((1 - a/(q:ℝ) + j) / p) := by
    rw [← sum_range_reflect _ p]
    refine sum_congr rfl (fun j hj => congrArg (hurwitz k) ?_)
    have := mem_range.mp hj
    rw [Nat.cast_sub (show j ≤ p-1 by omega), Nat.cast_sub hp, Nat.cast_one]
    field_simp
    ring
  simp only [bilateral, shift, endpoint, sum_add_distrib, ← mul_sum]
  rw [rev, hurwitz_multiply s hp, hurwitz_multiply s hp, Rat.smul_def]
  push_cast
  ring

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {n k : ℕ}

noncomputable def scale (k : ℕ) : ℂ := (2 * (Real.pi : ℂ) * Complex.I)^k

noncomputable def rootRow (n k a : ℕ) : ℂ :=
  Es2Aux.Rk k (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * a / n))

lemma scale_ne (k : ℕ) : scale k ≠ 0 := by
  unfold scale
  exact pow_ne_zero k (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast
    Real.pi_ne_zero)) Complex.I_ne_zero)

lemma scale_independent {ι : Type*} {v : ι → ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : LinearIndependent ℚ v) : LinearIndependent ℚ (fun i => c * v i) :=
  h.map' (LinearMap.mulLeft ℚ c) (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hc))

lemma bilateral_value (hk : 2 ≤ k) (x : ℝ) :
    hurwitz k x + (-1)^k * hurwitz k (1 - x) =
      ∑' m : ℕ, ((1:ℂ) / ((m:ℂ) + x)^k + (-1:ℂ)^k / ((m:ℂ) + 1 - x)^k) := by
  rw [hurwitz, hurwitz, ← tsum_mul_left,
    ← (Es2Aux.A_summ_nat k hk x).tsum_add ((Es2Aux.A_summ_nat k hk (1-x)).mul_left _)]
  refine tsum_congr fun m => ?_
  push_cast
  rw [← add_sub_assoc, mul_one_div]

theorem higher_inputs (hn : 3 ≤ n) (hk : 2 ≤ k) : Inputs n k (bilateral n k) := by
  obtain ⟨size, values, li⟩ := Conjectures.Erdos.Ms20Wc1ChowlaMilnorSameParityCotangentQRank
    n k hn hk
  refine ⟨by omega, bilateral_reflection (by omega) k, ?_, size, ?_⟩
  · rintro p q hp hq rfl
    exact bilateral_grouping (Es2Aux.A_summ_nat k hk) (by omega) hq
  · have eq : (fun i : ↥(halfUnits n) => bilateral n k i.val) =
        (fun i : ↥(halfUnits n) => scale k * rootRow n k i.val) := by
      funext i
      rw [bilateral, bilateral_value hk]
      push_cast
      exact (values _ i.property).symm
    rw [eq]
    exact scale_independent (scale_ne _) li

theorem higher_basis (hn : 3 ≤ n) (hk : 2 ≤ k) (shape : Shape n) :
    initialBasis n (bilateral n k) :=
  (higher_inputs hn hk).basis hn shape

end CotangentPath
end

section
open Finset
namespace CotangentPath

variable {n : ℕ} [NeZero n]
variable {ι : Type*} [Fintype ι] {a : ι → ZMod n} {K : ZMod n → ℂ}
variable {c : ι → ℂ} {σ : ℂ}

def detects (K : ZMod n → ℂ) (σ : ℂ) : Prop :=
  ∀ χ : DirichletCharacter ℂ n, 1 + σ * χ (-1) ≠ 0 → ∑ j : ZMod n, χ j * K j ≠ 0

lemma twist_shift (χ : DirichletCharacter ℂ n) {t : ZMod n} (h : IsUnit t) (K : ZMod n → ℂ) :
    ∑ j, χ j * K (t*j) = χ t⁻¹ * ∑ j, χ j * K j := by
  obtain ⟨u, rfl⟩ := h
  rw [mul_sum, ZMod.inv_coe_unit]
  refine Fintype.sum_equiv (Units.mulLeft u) _ _ (fun j => ?_)
  rw [Units.mulLeft_apply, ← mul_assoc, ← map_mul, ← mul_assoc, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_mul]

lemma twist_vanish (units : ∀ i, IsUnit (a i))
    (zero : ∀ u : (ZMod n)ˣ, ∑ i, c i * K (a i * u) = 0)
    (χ : DirichletCharacter ℂ n) (nz : ∑ j, χ j * K j ≠ 0) :
    ∑ i, c i * χ (a i)⁻¹ = 0 := by
  apply mul_right_cancel₀ nz
  rw [zero_mul]
  calc
    _ = ∑ i, c i * ∑ j, χ j * K (a i * j) := by
      rw [sum_mul]
      exact sum_congr rfl (fun i _ => by rw [twist_shift χ (units i), mul_assoc])
    _ = ∑ j, χ j * ∑ i, c i * K (a i*j) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => by ring))
    _ = 0 := by
      apply sum_eq_zero
      intro j _
      by_cases hj : IsUnit j
      · obtain ⟨u,rfl⟩ := hj
        rw [zero u, mul_zero]
      · rw [χ.map_nonunit hj, zero_mul]

omit [NeZero n] in
lemma opposite_value (χ : DirichletCharacter ℂ n) {t : ZMod n} (h : IsUnit t) :
    χ (-t)⁻¹ = χ (-1) * χ t⁻¹ := by
  obtain ⟨u,rfl⟩ := h
  rw [← Units.val_neg, ZMod.inv_coe_unit, inv_neg, Units.val_neg, ← neg_one_mul,
    map_mul, ZMod.inv_coe_unit]

theorem detects.recover (test : detects K σ) (units : ∀ i, IsUnit (a i))
    (inj : Function.Injective a) (disjoint : ∀ i j, -a i ≠ a j)
    (zero : ∀ u : (ZMod n)ˣ, ∑ i, c i * K (a i*u) = 0) : ∀ i, c i = 0 := by
  classical
  intro j
  have read : ∀ χ : DirichletCharacter ℂ n,
      ∑ i, c i * (χ (a i)⁻¹ * χ (a j) + σ * (χ (-a i)⁻¹ * χ (a j))) = 0 := by
    intro χ
    calc
      _ = (1+σ*χ (-1)) * (∑ i, c i * χ (a i)⁻¹) * χ (a j) := by
        rw [mul_sum, sum_mul]
        refine sum_congr rfl (fun i _ => ?_)
        rw [opposite_value χ (units i)]
        ring
      _ = 0 := by
        by_cases h : 1 + σ*χ (-1) = 0
        · rw [h, zero_mul, zero_mul]
        · rw [twist_vanish units zero χ (test χ h), mul_zero, zero_mul]
  have eq := sum_eq_zero (s := univ) (fun χ _ => read χ)
  rw [sum_comm] at eq
  have point : ∀ i, (∑ χ : DirichletCharacter ℂ n,
      c i * (χ (a i)⁻¹ * χ (a j) + σ * (χ (-a i)⁻¹ * χ (a j)))) =
      if i = j then c i * (n.totient:ℂ) else 0 := by
    intro i
    rw [← mul_sum, sum_add_distrib, ← mul_sum,
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ (units i),
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ (units i).neg]
    simp only [disjoint i j, ↓reduceIte, mul_zero, add_zero, inj.eq_iff, mul_ite]
  simp_rw [point] at eq
  simp only [sum_ite_eq', mem_univ, ↓reduceIte] at eq
  exact (mul_eq_zero.mp eq).resolve_right (Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (NeZero.pos n)).ne')

theorem detects.independent (test : detects K σ) (units : ∀ i, IsUnit (a i))
    (inj : Function.Injective a) (disjoint : ∀ i j, -a i ≠ a j) :
    LinearIndependent ℂ (fun i => fun u : (ZMod n)ˣ => K (a i*u)) := by
  rw [Fintype.linearIndependent_iff]
  intro c h
  apply test.recover units inj disjoint
  intro u
  have e := congrFun h u
  rw [Finset.sum_apply] at e
  exact e

end CotangentPath
end

section
open Complex Filter Topology HurwitzZeta
namespace CotangentPath
variable {x s : ℝ}

lemma difference_bound (hx : x ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (1:ℝ) 2)
    {m : ℝ} (hm : 1 ≤ m) :
    ‖(m+x)^(-s) - (m+1-x)^(-s)‖ ≤ 2 * (1 / m^2) := by
  have diff : ∀ z ∈ Set.Ici m,
      HasDerivWithinAt (fun z : ℝ => z ^ (-s)) (-s*z^(-s-1)) (Set.Ici m) z := by
    intro z hz
    exact (Real.hasDerivAt_rpow_const (Or.inl (by linarith [Set.mem_Ici.mp hz] :
      z ≠ 0))).hasDerivWithinAt
  have ctrl : ∀ z ∈ Set.Ici m, ‖-s*z^(-s-1)‖ ≤ 2 * (1 / m^2) := by
    intro z hz
    have zm := Set.mem_Ici.mp hz
    have pos : 0 < z := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by linarith [hs.1] : 0 < s),
      abs_of_pos (Real.rpow_pos_of_pos pos _)]
    refine mul_le_mul hs.2 ?_ (by positivity) (by norm_num)
    calc
      _ ≤ z ^ (-(2:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (hm.trans zm) (by linarith [hs.1])
      _ = 1 / z^2 := by rw [Real.rpow_neg pos.le, Real.rpow_two, one_div]
      _ ≤ _ := one_div_le_one_div_of_le (pow_pos (by linarith) 2)
        (pow_le_pow_left₀ (by linarith) zm _)
  have h := (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le diff ctrl
    (show m+1-x ∈ Set.Ici m by exact Set.mem_Ici.mpr (by linarith [hx.2]))
    (show m+x ∈ Set.Ici m by exact Set.mem_Ici.mpr (by linarith [hx.1]))
  refine h.trans (mul_le_of_le_one_right (by positivity) ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1, hx.2]

noncomputable def pairTerm (x s : ℝ) (m : ℕ) : ℂ :=
  (((m:ℝ)+x)^(-s) - ((m:ℝ)+1-x)^(-s) : ℝ)

noncomputable def majorant (x : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then x^(-(2:ℝ)) + (1-x)^(-(2:ℝ)) else 2 * (1 / (m:ℝ)^2)

lemma majorant_sum (x : ℝ) : Summable (majorant x) := by
  rw [← summable_nat_add_iff 1]
  have h := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left 2
  exact ((summable_nat_add_iff 1).mpr h).congr fun n => by simp [majorant]

lemma pair_bound (hx : x ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Icc (1:ℝ) 2)
    (m : ℕ) : ‖pairTerm x s m‖ ≤ majorant x m := by
  rw [pairTerm, Complex.norm_real, majorant]
  split
  next e =>
    subst m
    rw [Nat.cast_zero, zero_add, zero_add]
    refine (norm_sub_le _ _).trans ?_
    have pos : 0 < 1-x := sub_pos.mpr hx.2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx.1 _),
      abs_of_pos (Real.rpow_pos_of_pos pos _)]
    exact add_le_add (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith [hs.2]))
      (Real.rpow_le_rpow_of_exponent_ge pos (by linarith [hx.1]) (by linarith [hs.2]))
  next ne =>
    exact difference_bound ⟨hx.1.le,hx.2.le⟩ hs (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne)

lemma pair_summable (hx : x ∈ Set.Ioo (0:ℝ) 1) : Summable (pairTerm x 1) :=
  Summable.of_norm_bounded (majorant_sum x) (pair_bound hx ⟨le_rfl,by norm_num⟩)

lemma pair_eq (hx : x ∈ Set.Ioo (0:ℝ) 1) (m : ℕ) (s : ℝ) :
    pairTerm x s m = 1 / ((m:ℂ) + x)^(s:ℂ) - 1 / ((m:ℂ)+1-x)^(s:ℂ) := by
  have hp : 0 ≤ (m:ℝ)+x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]
  have hq : 0 ≤ (m:ℝ)+1-x := by linarith [hx.2, Nat.cast_nonneg (α := ℝ) m]
  rw [pairTerm, Real.rpow_neg hp, Real.rpow_neg hq, Complex.ofReal_sub, Complex.ofReal_inv,
    Complex.ofReal_inv, Complex.ofReal_cpow hp, Complex.ofReal_cpow hq]
  push_cast
  simp only [one_div]

theorem odd_limit (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    ∑' m, pairTerm x 1 m = 2 * hurwitzZetaOdd (x : UnitAddCircle) 1 := by
  have h : Tendsto (fun s : ℝ => ∑' m, pairTerm x s m) (𝓝[>] 1)
      (𝓝 (∑' m, pairTerm x 1 m)) := by
    refine tendsto_tsum_of_dominated_convergence (majorant_sum x) ?_ ?_
    · intro m
      apply tendsto_nhdsWithin_of_tendsto_nhds
      suffices ContinuousAt (fun s => pairTerm x s m) (1:ℝ) from this.tendsto
      have ha : (m:ℝ)+x ≠ 0 := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]
      have hb : (m:ℝ)+1-x ≠ 0 := by linarith [hx.2, Nat.cast_nonneg (α := ℝ) m]
      exact Complex.continuous_ofReal.continuousAt.comp
        (((Real.continuousAt_const_rpow ha).comp continuousAt_id.neg).sub
          ((Real.continuousAt_const_rpow hb).comp continuousAt_id.neg))
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1:ℝ) < 2)] with s hs
      exact pair_bound hx ⟨hs.1.le,hs.2.le⟩
  have cont : Continuous (fun s : ℝ => 2 * hurwitzZetaOdd (x : UnitAddCircle) s) :=
    continuous_const.mul ((differentiable_hurwitzZetaOdd _).continuous.comp
      Complex.continuous_ofReal)
  have lim := cont.continuousAt (x := 1) |>.continuousWithinAt (s := Set.Ioi 1)
  rw [ContinuousWithinAt, Complex.ofReal_one] at lim
  apply tendsto_nhds_unique h
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have high := hasSum_nat_hurwitzZetaOdd_of_mem_Icc
    (show x ∈ Set.Icc (0:ℝ) 1 from ⟨hx.1.le,hx.2.le⟩)
    (show 1 < (s:ℂ).re by simpa using (show 1 < s from hs))
  exact ((high.mul_left 2).congr_fun (g := pairTerm x s) (fun m => by
    rw [pair_eq hx]
    ring)).tsum_eq.symm

end CotangentPath
end

section
open Complex Filter Topology HurwitzZeta Finset
namespace CotangentPath
variable {x : ℝ}

noncomputable def reciprocal (x : ℝ) (m : ℕ) : ℂ :=
  1 / ((m:ℂ)+x) - 1 / ((m:ℂ)+1-x)

noncomputable def cotValue (x : ℝ) : ℂ :=
  (Real.pi:ℂ) * Complex.cot (Real.pi * (x:ℂ))

lemma at_one (x : ℝ) : pairTerm x 1 = reciprocal x := by
  funext m
  rw [pairTerm, Real.rpow_neg_one, Real.rpow_neg_one, reciprocal]
  push_cast
  simp only [one_div]

lemma summable_reciprocal (hx : x ∈ Set.Icc (0:ℝ) 1) : Summable (reciprocal x) := by
  rw [← at_one]
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left 2) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [pairTerm, Complex.norm_real]
  exact difference_bound hx ⟨le_rfl,by norm_num⟩ (by exact_mod_cast hm)

lemma interior_not_int (hx : x ∈ Set.Ioo (0:ℝ) 1) : (x:ℂ) ∈ integerComplement := by
  rw [mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  have ne : (n:ℝ) = x := by exact_mod_cast congrArg Complex.re hn
  have lo : (0:ℤ) < n := by exact_mod_cast (show (0:ℝ) < n by rw [ne]; exact hx.1)
  have hi : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by rw [ne]; exact hx.2)
  omega

lemma end_limit (x : ℝ) :
    Tendsto (fun m : ℕ => (1:ℂ) / ((m:ℂ)+x)) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop x tendsto_natCast_atTop_atTop)
  have e := (Complex.continuous_ofReal.tendsto _).comp h
  simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_zero, one_div] using e

lemma cot_tail (hx : x ∈ Set.Ico (0:ℝ) 1) :
    HasSum (cotTerm x) (cotValue x - 1 / (x:ℂ)) := by
  rcases hx.1.eq_or_lt with e | lo
  · subst x
    simp only [cotValue, ofReal_zero, mul_zero, div_zero, sub_zero, Complex.cot, cos_zero,
      sin_zero]
    refine hasSum_zero.congr_fun (fun m => ?_)
    simp only [cotTerm, zero_sub, zero_add, div_neg, neg_add_cancel]
  have hz := interior_not_int ⟨lo,hx.2⟩
  rw [cotValue, cot_series_rep' hz]
  exact (summable_cotTerm hz).hasSum

theorem reciprocal_sum (hx : x ∈ Set.Ico (0:ℝ) 1) :
    HasSum (reciprocal x) (cotValue x) := by
  have sum := summable_reciprocal ⟨hx.1,hx.2.le⟩
  apply (sum.hasSum_iff_tendsto_nat).mpr
  let f : ℕ → ℂ := fun n => 1 / ((n:ℂ)+x)
  have lim : Tendsto (fun n => f 0 - f n) atTop (𝓝 (f 0 - 0)) :=
    tendsto_const_nhds.sub (end_limit x)
  have val : cotValue x = cotValue x - 1/(x:ℂ) + (f 0 - 0) := by simp [f]
  rw [val]
  refine ((cot_tail hx).tendsto_sum_nat.add lim).congr (fun n => ?_)
  rw [← sum_range_sub' f n, ← sum_add_distrib]
  refine sum_congr rfl (fun m _ => ?_)
  have sign : 1 / ((x:ℂ) - (m+1)) = -(1 / ((m:ℂ)+1-x)) := by
    rw [← div_neg, neg_sub]
  unfold cotTerm reciprocal f
  rw [sign, Nat.cast_add, Nat.cast_one, add_comm (x:ℂ) (m+1)]
  ring

theorem cot_odd (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    cotValue x = 2 * hurwitzZetaOdd (x : UnitAddCircle) 1 := by
  rw [← odd_limit hx, at_one]
  exact (reciprocal_sum ⟨hx.1.le,hx.2⟩).tsum_eq.symm

end CotangentPath
end

section
open Finset
namespace CotangentPath
variable {p q n a : ℕ} {x : ℝ}

noncomputable def firstRow (n a : ℕ) : ℂ := cotValue (a/(n:ℝ))

lemma fraction (ha : a < n) : a / (n:ℝ) ∈ Set.Ico (0:ℝ) 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact ⟨by positivity, (div_lt_one hn).2 (by exact_mod_cast ha)⟩

lemma reciprocal_split (hp : 0 < p) (x : ℝ) (m : ℕ) :
    ∑ j ∈ range p, reciprocal ((x+j)/p) m =
      (p:ℂ) * ∑ j ∈ range p, reciprocal x (j+p*m) := by
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [reciprocal, sum_sub_distrib]
  rw [← sum_range_reflect (fun j : ℕ => (1:ℂ) / ((m:ℂ)+1-↑((x+j)/(p:ℝ)))) p,
    ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl (fun j hj => ?_)
  have h := mem_range.mp hj
  have f : (m:ℂ) + ↑((x+j)/(p:ℝ)) = (↑(j+p*m) + (x:ℂ))/p := by
    push_cast
    field_simp
    ring
  have b : (m:ℂ)+1 - ↑((x+↑(p-1-j))/(p:ℝ)) = (↑(j+p*m) + 1 - (x:ℂ))/p := by
    rw [Nat.cast_sub (show j ≤ p-1 by omega), Nat.cast_sub hp]
    push_cast
    field_simp
    ring
  rw [f, b, one_div_div, one_div_div, mul_sub, mul_one_div, mul_one_div]

theorem first_multiply (hp : 0 < p) (hx : x ∈ Set.Ico (0:ℝ) 1) :
    ∑ j ∈ range p, cotValue ((x+j)/p) = (p:ℂ) * cotValue x := by
  let _ : NeZero p := ⟨hp.ne'⟩
  have good : ∀ j ∈ range p, (x+j)/(p:ℝ) ∈ Set.Ico (0:ℝ) 1 := by
    intro j hj
    have h : (j:ℝ) + 1 ≤ p := by exact_mod_cast mem_range.mp hj
    have hx0 := hx.1
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [hx.2])⟩
  have s := (reciprocal_sum hx).summable
  have steps : ∀ j ∈ range p, Summable (fun m : ℕ => reciprocal x (j+p*m)) := by
    intro j _
    exact s.comp_injective (fun m n h =>
      Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h))
  calc
    _ = ∑ j ∈ range p, ∑' m, reciprocal ((x+j)/p) m :=
      sum_congr rfl (fun j hj => (reciprocal_sum (good j hj)).tsum_eq.symm)
    _ = ∑' m, ∑ j ∈ range p, reciprocal ((x+j)/p) m :=
      (Summable.tsum_finsetSum (fun j hj => (reciprocal_sum (good j hj)).summable)).symm
    _ = (p:ℂ) * ∑ j ∈ range p, ∑' m, reciprocal x (j+p*m) := by
      simp_rw [reciprocal_split hp, tsum_mul_left, Summable.tsum_finsetSum steps]
    _ = _ := by rw [← (reciprocal_sum hx).tsum_eq, Nat.sumByResidueClasses s p, residue_sum]

theorem first_grouping (hp : 0 < p) (hq : 0 < q) :
    distribute p q (p:ℚ) (firstRow (p*q)) := by
  intro a ha
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have shift : ∀ j : ℕ, (↑(a+q*j) : ℝ) / ↑(p*q) = (a/(q:ℝ) + j) / p := by
    intro j
    push_cast
    field_simp
  have endpt : (↑(p*a) : ℝ) / ↑(p*q) = a / (q:ℝ) := by
    push_cast
    field_simp
  simp only [firstRow, shift, endpt, Rat.smul_def, Rat.cast_natCast]
  exact first_multiply hp (fraction ha)

theorem first_reflection (n : ℕ) : mirror n (-1) (firstRow n) := by
  intro a lo hi
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have rev : reciprocal ((n-a:ℕ)/(n:ℝ)) = fun m => -reciprocal ((a:ℝ)/n) m := by
    funext m
    rw [Nat.cast_sub hi.le, sub_div, div_self hn, reciprocal, reciprocal]
    push_cast
    rw [add_sub_assoc, sub_sub_cancel, neg_sub, add_sub_assoc]
  have one := reciprocal_sum (fraction hi)
  have two := reciprocal_sum (fraction (show n-a < n by omega))
  rw [rev] at two
  rw [neg_one_smul]
  exact two.unique one.neg

end CotangentPath
end

section
open Finset HurwitzZeta
namespace CotangentPath

variable {n : ℕ}

lemma half_bounds (hn : 3 ≤ n) {a : ℕ} (ha : a ∈ halfUnits n) :
    1 ≤ a ∧ 2*a < n ∧ Nat.Coprime a n := by
  obtain ⟨mem, cop⟩ := mem_filter.mp ha
  obtain ⟨lo, hi⟩ := mem_Icc.mp mem
  refine ⟨lo, ?_, cop⟩
  by_contra bad
  have eq : n = a*2 := by omega
  have h : a ∣ Nat.gcd a n := Nat.dvd_gcd dvd_rfl ⟨2, eq⟩
  rw [cop.gcd_eq_one] at h
  have := Nat.dvd_one.mp h
  omega

lemma half_independent {C : ℕ → ℂ} {σ : ℂ} (hn : 3 ≤ n) [NeZero n]
    (test : detects (fun j : ZMod n => C j.val) σ)
    (transport : ∀ b : (ZMod n)ˣ, ∀ c : ℕ → ℚ,
      (∑ a ∈ halfUnits n, (c a:ℂ) * C a) = 0 →
      (∑ a ∈ halfUnits n, (c a:ℂ) * C ((a : ZMod n)*b).val) = 0) :
    LinearIndependent ℚ (fun i : ↥(halfUnits n) => C i.val) := by
  let a : ↥(halfUnits n) → ZMod n := fun i => i.val
  have lo (i : ↥(halfUnits n)) := half_bounds hn i.property
  have units (i : ↥(halfUnits n)) : IsUnit (a i) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (lo i).2.2
  have inj : Function.Injective a := by
    intro i j eq
    change (i.val : ZMod n) = j.val at eq
    have hi := lo i
    have hj := lo j
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at eq
    exact Subtype.ext eq
  have disjoint : ∀ i j, -a i ≠ a j := by
    intro i j e
    have z : ((j.val+i.val:ℕ):ZMod n) = 0 := by
      rw [Nat.cast_add]
      change a j + a i = 0
      rw [← e, neg_add_cancel]
    have hi := lo i
    have hj := lo j
    have := Nat.le_of_dvd (show 0 < j.val+i.val by omega)
      ((ZMod.natCast_eq_zero_iff _ _).mp z)
    omega
  rw [Fintype.linearIndependent_iff]
  intro f zero i
  let c := fun j : ℕ => if h : j ∈ halfUnits n then f ⟨j,h⟩ else 0
  have e : ∀ j : ↥(halfUnits n), c j.val = f j := by
    intro j
    simp [c, j.property]
  have z : (∑ j ∈ halfUnits n, (c j:ℂ) * C j) = 0 := by
    rw [← sum_coe_sort (halfUnits n) (fun j => (c j:ℂ) * C j)]
    simpa only [e, Rat.smul_def] using zero
  have rows : ∀ u : (ZMod n)ˣ, ∑ j, (f j:ℂ) * C (a j*u).val = 0 := by
    intro u
    have t := transport u c z
    rw [← sum_coe_sort (halfUnits n) (fun j => (c j:ℂ) * C ((j:ZMod n)*u).val)] at t
    simpa only [e, a] using t
  exact_mod_cast test.recover units inj disjoint rows i

lemma first_detects (hn : 3 ≤ n) [NeZero n] :
    detects (fun j : ZMod n => firstRow n j.val) (-1) := by
  let _ : Fact (1 < n) := ⟨by omega⟩
  intro χ parity
  have odd : χ.Odd := by
    rcases χ.even_or_odd with even | odd
    · have e : χ (-1) = 1 := even
      simp [e] at parity
    exact odd
  have ne : χ ≠ 1 := by
    rintro rfl
    exact DirichletCharacter.Odd.not_even _ odd DirichletCharacter.even_one
  have nz : ZMod.LFunction χ 1 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl ne) (by simp)
  rw [ZMod.LFunction_def_odd odd.to_fun] at nz
  have val : ∀ j : ZMod n, χ j * firstRow n j.val =
      2 * (χ j * hurwitzZetaOdd (ZMod.toAddCircle j) 1) := by
    intro j
    by_cases hj : j = 0
    · rw [hj, χ.map_nonunit not_isUnit_zero, zero_mul, zero_mul, mul_zero]
    have h : 0 < j.val := Nat.pos_of_ne_zero (by rwa [Ne, ZMod.val_eq_zero])
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [firstRow, cot_odd ⟨by positivity, (fraction (ZMod.val_lt j)).2⟩,
      ZMod.toAddCircle_apply]
    ring
  simp_rw [val, ← mul_sum]
  exact mul_ne_zero two_ne_zero (right_ne_zero_of_mul nz)

end CotangentPath
end

section
open Finset
namespace CotangentPath
variable {n k a : ℕ}

lemma first_root (n a : ℕ) :
    firstRow n a = scale 1 * Es2Aux.Rk 1 (Es2Aux.zt n ^ a) := by
  have e : Complex.exp (2 * (Real.pi:ℂ) * Complex.I * ↑(a/(n:ℝ))) =
      Es2Aux.zt n ^ a := by
    rw [Es2Aux.zt, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have r (z : ℂ) : Es2Aux.Rk 1 z = (z+1)/(2*(z-1)) := by
    simp [Es2Aux.Rk, Es2Aux.G]
  rw [firstRow, cotValue, Complex.cot_pi_eq_exp_ratio, e, scale, pow_one, r]
  generalize Es2Aux.zt n ^ a = z
  rw [show 1-z = -(z-1) by ring]
  simp only [div_eq_mul_inv, mul_inv, Complex.inv_I, inv_neg]
  ring

theorem first_primitive (hn : 3 ≤ n) :
    LinearIndependent ℚ (fun i : ↥(halfUnits n) => firstRow n i.val) := by
  let _ : NeZero n := ⟨by omega⟩
  apply half_independent hn (first_detects hn)
  intro b c h
  have root : IsPrimitiveRoot (Es2Aux.zt n) n := Complex.isPrimitiveRoot_exp n (by omega)
  have e : (∑ i ∈ halfUnits n, (c i:ℂ) * Es2Aux.Rk 1 (Es2Aux.zt n ^ i)) = 0 := by
    apply mul_left_cancel₀ (scale_ne 1)
    rw [mul_zero, ← h, mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [first_root]
    ring
  have shifted := Es2Aux.galois n 1 hn (halfUnits n) (fun i hi =>
    ⟨(half_bounds hn hi).1, by have := (half_bounds hn hi).2.1; omega⟩)
    c (Es2Aux.zt n) root e (b:ZMod n).val (ZMod.val_coe_unit_coprime b)
  rw [← mul_zero (scale 1), ← shifted, mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  have red : ((i:ZMod n)*b).val = (i*(b:ZMod n).val) % n := by
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [first_root, red, ← pow_eq_pow_mod _ root.pow_eq_one]
  ring

theorem first_inputs (hn : 3 ≤ n) : Inputs n 1 (firstRow n) := by
  refine ⟨by decide, ?_, ?_, Es2Aux.card_half n hn, first_primitive hn⟩
  · rw [pow_one]
    exact first_reflection n
  · rintro p q hp hq rfl
    rw [pow_one]
    exact first_grouping (by omega) hq

theorem first_basis (hn : 3 ≤ n) (shape : Shape n) :
    initialBasis n (firstRow n) := (first_inputs hn).basis hn shape

noncomputable def value (n k : ℕ) : ℕ → ℂ :=
  if k = 1 then firstRow n else bilateral n k

theorem value_inputs (hn : 3 ≤ n) (hk : 0 < k) : Inputs n k (value n k) := by
  by_cases h : k = 1
  · subst k
    simpa [value] using first_inputs hn
  · simpa [value, h] using higher_inputs hn (show 2 ≤ k by omega)

theorem consecutive (hn : 3 ≤ n) (hk : 0 < k) (shape : Shape n) :
    initialBasis n (value n k) := (value_inputs hn hk).basis hn shape

theorem root_value (hn : 3 ≤ n) (hk : 0 < k) (lo : 0 < a) (hi : a < n) :
    value n k a = scale k * rootRow n k a := by
  have ne : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  by_cases h : k = 1
  · subst k
    simp only [value, ↓reduceIte, first_root, rootRow, Es2Aux.zt, ← Complex.exp_nat_mul]
    rw [show (a:ℂ) * (2 * (Real.pi:ℂ) * Complex.I / n) =
      2 * (Real.pi:ℂ) * Complex.I * a / n by ring]
  · have k2 : 2 ≤ k := by omega
    have key := Es2Aux.key k k2 (a/(n:ℝ)) (by positivity) (fraction hi).2
    simp only [value, h, ↓reduceIte, bilateral, bilateral_value k2]
    rw [← key]
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, ← mul_div_assoc]
    rfl

theorem consecutive_roots (hn : 3 ≤ n) (hk : 0 < k) (shape : Shape n) :
    LinearIndependent ℚ (start (rootRow n k) (n.totient/2)) := by
  have h := (consecutive hn hk shape).2
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro f zero
  apply h
  rw [← mul_zero (scale k), ← zero, mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  have hi := i.isLt
  have := Nat.totient_le n
  rw [start, start, root_value hn hk (by omega) (by omega), Rat.smul_def, Rat.smul_def]
  ring

end CotangentPath
end

section
open Finset Filter Topology
namespace CotangentPath
variable {n w k : ℕ}

lemma block_sum (f : ℕ → ℂ) (n m : ℕ) :
    ∑ t ∈ range (n*m), f t = ∑ j ∈ range m, ∑ i ∈ range n, f (n*j+i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ m]

theorem from_blocks {f : ℕ → ℂ} {z : ℂ} (hn : 0 < n)
    (whole : HasSum (fun m => ∑ i ∈ range n, f (n*m+i)) z)
    (tail : ∀ i < n, Tendsto (fun m => f (n*m+i)) atTop (𝓝 0)) :
    Tendsto (fun b => ∑ t ∈ range b, f t) atTop (𝓝 z) := by
  have endpt : Tendsto (fun m => ∑ t ∈ range (n*m), f t) atTop (𝓝 z) := by
    simpa only [block_sum f n] using whole.tendsto_sum_nat
  have each : ∀ r ∈ range n, Tendsto (fun m => ∑ t ∈ range (n*m+r), f t) atTop (𝓝 z) := by
    intro r hr
    have lim : Tendsto (fun m => ∑ i ∈ range r, f (n*m+i)) atTop
        (𝓝 (∑ _ ∈ range r, (0:ℂ))) :=
      tendsto_finsetSum (range r) (fun i hi =>
        tail i ((mem_range.mp hi).trans (mem_range.mp hr)))
    simpa only [sum_range_add, sum_const_zero, add_zero] using endpt.add lim
  have div : Tendsto (fun b : ℕ => b / n) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (m*n)] with b hb
    exact (Nat.le_div_iff_mul_le hn).mpr hb
  apply tendsto_iff_forall_eventually_mem.mpr
  intro s hs
  have all : ∀ᶠ m in atTop, ∀ r ∈ range n, ∑ t ∈ range (n*m+r), f t ∈ s :=
    (range n).eventually_all.mpr (fun r hr => (each r hr).eventually hs)
  filter_upwards [div.eventually all] with b hb
  simpa only [Nat.div_add_mod] using hb (b % n) (mem_range.mpr (Nat.mod_lt b hn))

def supported (n w : ℕ) (f : ℕ → ℚ) : Prop :=
  ∀ i < n, f i ≠ 0 → (1 ≤ i ∧ i ≤ w) ∨ (1 ≤ n-i ∧ n-i ≤ w)

lemma choose_side {i : ℕ} (hi : i < n)
    (mem : (1 ≤ i ∧ i ≤ w) ∨ (1 ≤ n-i ∧ n-i ≤ w)) :
    (∃ j : Fin w, j.val+1 = i) ∨ ∃ j : Fin w, n-(j.val+1) = i := by
  rcases mem with h | h
  · exact Or.inl ⟨⟨i-1,by omega⟩,by simp; omega⟩
  · exact Or.inr ⟨⟨n-i-1,by omega⟩,by simp; omega⟩

lemma pair_sum (hw : 2*w < n) (g : ℕ → ℂ)
    (support : ∀ i < n, g i ≠ 0 → (1 ≤ i ∧ i ≤ w) ∨ (1 ≤ n-i ∧ n-i ≤ w)) :
    ∑ i ∈ range n, g i = ∑ j : Fin w, (g (j.val+1) + g (n-(j.val+1))) := by
  let a : Fin w → ℕ := fun j => j.val+1
  let b : Fin w → ℕ := fun j => n-(j.val+1)
  have dis : Disjoint (univ.image a) (univ.image b) := by
    apply disjoint_left.mpr
    intro i h t
    obtain ⟨j, _, rfl⟩ := mem_image.mp h
    obtain ⟨l, _, e⟩ := mem_image.mp t
    unfold a b at e
    omega
  have small : univ.image a ∪ univ.image b ⊆ range n := by
    intro i h
    obtain h|h := mem_union.mp h
    · obtain ⟨j, _, rfl⟩ := mem_image.mp h
      unfold a
      exact mem_range.mpr (by omega)
    · obtain ⟨j, _, rfl⟩ := mem_image.mp h
      unfold b
      exact mem_range.mpr (by omega)
  have incl : ∀ i ∈ range n, i ∉ univ.image a ∪ univ.image b → g i = 0 := by
    intro i hi miss
    by_contra ne
    apply miss
    apply mem_union.mpr
    rcases choose_side (mem_range.mp hi) (support i (mem_range.mp hi) ne) with
      ⟨j,e⟩ | ⟨j,e⟩
    · exact Or.inl (mem_image.mpr ⟨j,mem_univ _,e⟩)
    · exact Or.inr (mem_image.mpr ⟨j,mem_univ _,e⟩)
  have one : Set.InjOn a (↑(univ:Finset (Fin w)) : Set (Fin w)) := by
    intro i _ j _ eq
    unfold a at eq
    exact Fin.ext (by omega)
  have two : Set.InjOn b (↑(univ:Finset (Fin w)) : Set (Fin w)) := by
    intro i _ j _ eq
    unfold b at eq
    exact Fin.ext (by omega)
  rw [← sum_subset small incl, sum_union dis, sum_image one, sum_image two, sum_add_distrib]

noncomputable def summand (n k : ℕ) (f : ℕ → ℚ) (t : ℕ) : ℂ :=
  (f (t % n) : ℂ) / (t:ℂ)^k

lemma summand_tail (hn : 0 < n) (hk : 0 < k) (f : ℕ → ℚ) (i : ℕ) :
    Tendsto (fun m => summand n k f (n*m+i)) atTop (𝓝 0) := by
  have step : Tendsto (fun m : ℕ => n*m+i) atTop atTop :=
    tendsto_atTop_mono (fun m => (Nat.le_mul_of_pos_left m hn).trans (Nat.le_add_right _ _))
      tendsto_id
  have inv : Tendsto (fun t : ℕ => (t:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero, Complex.ofReal_natCast, Complex.ofReal_inv, Function.comp_def]
      using (Complex.continuous_ofReal.tendsto _).comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa only [summand, Nat.mul_add_mod, div_eq_mul_inv, inv_pow, Function.comp_def,
    zero_pow hk.ne', mul_zero] using ((inv.comp step).pow k).const_mul (f (i % n):ℂ)

end CotangentPath
end

section
open Finset Filter Topology
namespace CotangentPath

variable {n k a w : ℕ} {f : ℕ → ℚ}

noncomputable def rowPair (n k a m : ℕ) : ℂ :=
  (1:ℂ) / ((m:ℂ) + (a:ℂ) / n)^k + (-1:ℂ)^k / ((m:ℂ) + 1 - (a:ℂ) / n)^k

lemma pair_total (ha : a < n) (hk : 0 < k) :
    HasSum (rowPair n k a) (value n k a) := by
  by_cases h : k = 1
  · subst k
    simp only [value, ↓reduceIte, firstRow]
    refine (reciprocal_sum (fraction ha)).congr_fun (fun m => ?_)
    rw [reciprocal, rowPair]
    push_cast
    simp only [pow_one, neg_div, sub_eq_add_neg]
  · have k2 : 2 ≤ k := by omega
    simp only [value, h, ↓reduceIte, bilateral, hurwitz]
    have plus := (Es2Aux.A_summ_nat k k2 (a/(n:ℝ))).hasSum
    have minus := (Es2Aux.A_summ_nat k k2 (1-a/(n:ℝ))).hasSum
    refine (plus.add (minus.mul_left ((-1:ℂ)^k))).congr_fun (fun m => ?_)
    rw [rowPair]
    push_cast
    rw [← add_sub_assoc, mul_one_div]

lemma pair_scale (ha : a < n) (lo : 0 < a) (parity : mirror n ((-1)^k) f) (m : ℕ) :
    summand n k f (n*m+a) + summand n k f (n*m+(n-a)) =
    ((f a:ℂ) / (n:ℂ)^k) * rowPair n k a m := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have one : (m:ℂ)+(a:ℂ)/n = ↑(n*m+a)/(n:ℂ) := by
    push_cast
    field_simp
  have two : (m:ℂ)+1-(a:ℂ)/n = ↑(n*m+(n-a))/(n:ℂ) := by
    rw [Nat.cast_add, Nat.cast_sub ha.le, Nat.cast_mul]
    field_simp
    ring
  rw [summand, summand, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (show n-a < n by omega), parity a lo ha, smul_eq_mul, rowPair,
    one, two, div_pow, div_pow]
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
  rw [mul_add, div_div_eq_mul_div, div_div_eq_mul_div, div_mul_div_comm, div_mul_div_comm]
  field_simp

noncomputable def seriesValue (n k w : ℕ) (f : ℕ → ℚ) : ℂ :=
  (∑ i : Fin w, f (i.val+1) • value n k (i.val+1)) / (n:ℂ)^k

theorem series_limit (hw : 2*w < n) (hk : 0 < k) (parity : mirror n ((-1)^k) f)
    (short : supported n w f) :
    Tendsto (fun b => ∑ t ∈ range b, summand n k f t) atTop (𝓝 (seriesValue n k w f)) := by
  have hn : 0 < n := by omega
  apply from_blocks hn _ (fun i _ => summand_tail hn hk f i)
  have h : ∀ i : Fin w, HasSum
      (fun m => summand n k f (n*m+(i.val+1)) + summand n k f (n*m+(n-(i.val+1))))
      ((f (i.val+1) • value n k (i.val+1)) / (n:ℂ)^k) := by
    intro i
    rw [Rat.smul_def, mul_div_right_comm]
    refine ((pair_total (show i.val+1 < n by omega) hk).mul_left _).congr_fun
      (fun m => pair_scale (by omega) (by omega) parity m)
  rw [seriesValue, sum_div]
  refine (hasSum_sum (s := univ) (fun i _ => h i)).congr_fun (fun m => ?_)
  apply pair_sum hw (fun i => summand n k f (n*m+i))
  intro i hi ne
  apply short i hi
  intro he
  exact ne (by simp [summand, Nat.mod_eq_of_lt hi, he])

theorem series_nonzero_of_independent (hn : 0 < n) (hw : 2*w < n)
    (li : LinearIndependent ℚ (start (value n k) w))
    (parity : mirror n ((-1)^k) f) (short : supported n w f)
    (nonzero : ∃ a < n, f a ≠ 0) :
    seriesValue n k w f ≠ 0 := by
  apply div_ne_zero _ (pow_ne_zero k (Nat.cast_ne_zero.mpr hn.ne'))
  intro zero
  have small := (Fintype.linearIndependent_iff.mp li) (fun i => f (i.val+1)) zero
  obtain ⟨a,ha,ne⟩ := nonzero
  rcases choose_side ha (short a ha ne) with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact ne (small i)
  · apply ne
    rw [parity _ (by omega) (by omega), small i, smul_zero]

theorem nonvanishing (hn : 3 ≤ n) (hk : 0 < k) (shape : Shape n)
    (parity : mirror n ((-1)^k) f) (short : supported n (n.totient/2) f)
    (nonzero : ∃ a < n, f a ≠ 0) :
    Tendsto (fun b => ∑ t ∈ range b, summand n k f t) atTop
        (𝓝 (seriesValue n k (n.totient/2) f)) ∧ seriesValue n k (n.totient/2) f ≠ 0 := by
  have hw : 2*(n.totient/2) < n := by have := Nat.totient_lt n (by omega); omega
  exact ⟨series_limit hw hk parity short, series_nonzero_of_independent
    (by omega) hw (consecutive hn hk shape).2 parity short nonzero⟩

end CotangentPath
end

section
open Finset Filter Topology
namespace CotangentPath
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {q k n : ℕ} {C : ℕ → V}

lemma Inputs.triple (prime : q.Prime) (big : 5 ≤ q) (u v t : ℕ)
    (eq : n = 2^(u+1)*3^(v+1)*q^(t+1)) (data : Inputs n k C)
    (bottom : Six.good q k ((-1)^k) (q^t)) : initialBasis n C := by
  let h := 2^u*(3^v*q^t)
  have ht : n.totient = 2 * (h*(q-1)) := by
    have two := Nat.prime_two
    have three := Nat.prime_three
    rw [eq, Nat.totient_mul ((Nat.coprime_pow_primes _ _ two prime (by omega)).mul_left
      (Nat.coprime_pow_primes _ _ three prime (by omega))),
      Nat.totient_mul (Nat.coprime_pow_primes _ _ two three (by decide)),
      Nat.totient_prime_pow two (by omega), Nat.totient_prime_pow three (by omega),
      Nat.totient_prime_pow prime (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel,
      Nat.add_sub_cancel]
    unfold h
    norm_num
    ring
  have size : n = 6*(h*q) := by rw [eq]; unfold h; ring
  have hq := prime.pos
  have hh : 0 < h := by unfold h; positivity
  have hn : 3 ≤ n := by have := Nat.mul_pos hh hq; omega
  apply data.finish hn ht
  have a := data.grouping 2 (3*(h*q)) (by decide) (by positivity) (by rw [size]; ring)
  have b := data.grouping 3 (2*(h*q)) (by decide) (by positivity) (by rw [size]; ring)
  have c := data.grouping q (6*h) prime.one_lt (by positivity) (by rw [size]; ring)
  have symm := data.reflection
  rw [size] at symm ⊢
  have valid := Six.powers prime big data.positive (by positivity) bottom u v
  apply transfer
  intro f small
  exact valid _ (symm.map f) (a.map f) (b.map f) (c.map f) small

theorem Inputs.three (prime : q.Prime) (big : 5 ≤ q) (u v : ℕ)
    (eq : n = 2^(u+1)*3^(v+1)*q) (data : Inputs n k C) : initialBasis n C := by
  apply data.triple prime big u v 0 (by simpa)
  simpa using Six.three_primes (σ := (-1)^k) prime big data.positive 0 0

lemma large_three (prime : q.Prime) (big : 5 ≤ q) (u v : ℕ)
    (eq : n = 2^(u+1)*3^(v+1)*q) : 3 ≤ n := by
  have hq := prime.pos
  have t : 0 < 2^(u+1)*3^(v+1) := by positivity
  have e := Nat.mul_le_mul_right q (show 1 ≤ 2^(u+1)*3^(v+1) from t)
  omega

theorem consecutive_three (prime : q.Prime) (big : 5 ≤ q) (u v : ℕ)
    (eq : n = 2^(u+1)*3^(v+1)*q) (pos : 0 < k) :
    initialBasis n (value n k) :=
  (value_inputs (large_three prime big u v eq) pos).three prime big u v eq

theorem nonvanishing_three {f : ℕ → ℚ} (prime : q.Prime) (big : 5 ≤ q) (u v : ℕ)
    (eq : n = 2^(u+1)*3^(v+1)*q) (pos : 0 < k)
    (parity : mirror n ((-1)^k) f) (short : supported n (n.totient/2) f)
    (nonzero : ∃ a < n, f a ≠ 0) :
    Tendsto (fun b => ∑ t ∈ range b, summand n k f t) atTop
        (𝓝 (seriesValue n k (n.totient/2) f)) ∧ seriesValue n k (n.totient/2) f ≠ 0 := by
  have hn := large_three prime big u v eq
  have hw : 2*(n.totient/2) < n := by have := Nat.totient_lt n (by omega); omega
  exact ⟨series_limit hw pos parity short, series_nonzero_of_independent (by omega) hw
    (consecutive_three prime big u v eq pos).2 parity short nonzero⟩

end CotangentPath
end

theorem Conjectures.ArxivProblems.ThreePrimePeriodicNonvanishing :
  (by
  classical
  exact ∀ (q u v k : ℕ) (f : ℕ → ℚ), Nat.Prime q → 5 ≤ q → 0 < k →
    let n := 2^(u+1)*3^(v+1)*q
    let w := n.totient/2
    (∀ j, 0 < j → j < n → f (n-j) = ((-1 : ℚ)^k) • f j) →
    (∀ i < n, f i ≠ 0 → (1 ≤ i ∧ i ≤ w) ∨ (1 ≤ n-i ∧ n-i ≤ w)) →
    (∃ a < n, f a ≠ 0) →
    ∃ z : ℂ, Filter.Tendsto (fun b => ∑ t ∈ Finset.range b,
      (f (t % n) : ℂ) / (t : ℂ)^k) Filter.atTop (nhds z) ∧ z ≠ 0) := by
  intro q u v k f prime big pos n w parity short ne
  exact ⟨_, CotangentPath.nonvanishing_three prime big u v (n := n) rfl pos parity short ne⟩
