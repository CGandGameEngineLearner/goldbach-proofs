import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SumOverResidueClass
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.PSeries
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Conjectures.ArxivProblems.PrimeRecurrenceZeroDetection.PartA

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
open Finset Filter Topology PeriodicOperator PeriodicLimits CotangentPath
namespace PeriodicAnalytic

variable {n k : ℕ} {f : Table}

lemma mirrored (hm : Match n k f) : mirror n ((-1)^k) f := by
  intro j _ hj
  rw [smul_eq_mul]
  exact hm (by rw [Nat.add_sub_of_le hj.le])

lemma away (h : ∀ j < n, n ∣ j+j → f j = 0) :
    supported n ((n-1)/2) f := by
  intro j hj he
  have neq : j+j ≠ n := fun e => he (h j hj (by rw [e]))
  have pos : j ≠ 0 := by rintro rfl; exact he (h 0 hj (by simp))
  omega

theorem regular (hn : 0 < n) (hk : 0 < k) (f : Table)
    (hf : Period n f) (hm : Match n k f) : Converges k f := by
  by_cases he : k = 1
  · subst k
    have short : supported n ((n-1)/2) f := by
      apply away
      intro j _ h
      have eq := hm h
      rw [pow_one, neg_one_mul] at eq
      linarith
    exact ⟨_, convert_series hk hf
      (series_limit (by omega) hk (mirrored hm) short)⟩
  · exact high hn (by omega) hf

lemma unit_support (hn : 3 ≤ n) (f : Table) : supported n ((n-1)/2) (units n f) := by
  apply away
  intro j _ h
  have bad : ¬ j.Coprime n := by
    intro hc
    rw [← two_mul] at h
    have := Nat.le_of_dvd (show 0 < 2 by decide) (hc.symm.dvd_of_dvd_mul_right h)
    omega
  exact ite_eq_right bad

lemma unit_sum (hn : 3 ≤ n) (k : ℕ) (f : Table) :
    (∑ i : Fin ((n-1)/2), units n f (i.val+1) • value n k (i.val+1)) =
      ∑ a ∈ halfUnits n, f a • value n k a := by
  let m := (n-1)/2
  let p (i : Fin m) := (i.val+1).Coprime n
  have incl : ∀ i ∈ (univ : Finset (Fin m)),
      units n f (i.val+1) • value n k (i.val+1) ≠ 0 → p i := by
    intro i _ he
    by_contra h
    unfold p at h
    exact he (by simp [units,h])
  rw [← sum_filter_of_ne incl]
  apply sum_bij (fun i _ => i.val+1)
  · intro i hi
    have lo := i.isLt
    unfold m at lo
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact Fin.ext (Nat.succ.inj h)
  · intro a ha
    obtain ⟨lo,hi,hc⟩ := half_bounds hn ha
    have h : a-1 < m := by unfold m; omega
    refine ⟨⟨a-1,h⟩, mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · change (a-1+1).Coprime n
      rwa [Nat.sub_add_cancel lo]
    · exact Nat.sub_add_cancel lo
  · intro i hi
    have he : (i.val+1).Coprime n := (mem_filter.mp hi).2
    rw [units, ite_eq_left he]

theorem unit_zero (hn : 3 ≤ n) (hk : 0 < k) (hf : Period n f)
    (hm : Match n k f) (hz : Has k (units n f) 0) :
    ∀ x : ℕ, x.Coprime n → f x = 0 := by
  have hi := (value_inputs hn hk).primitive
  have h := convert_series hk (units_period hf)
    (series_limit (by omega) hk (mirrored (units_match hm)) (unit_support hn f))
  have e : seriesValue n k ((n-1)/2) (units n f) = 0 := tendsto_nhds_unique h hz
  rw [seriesValue, unit_sum hn k f] at e
  have den : (n:ℂ)^k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
  have eq := (div_eq_zero_iff.mp e).resolve_right den
  rw [← sum_coe_sort (halfUnits n) (fun i => f i • value n k i)] at eq
  have low := (Fintype.linearIndependent_iff.mp hi) (fun i => f i.val) eq
  have small (j : ℕ) (hj : 1 ≤ j) (up : j ≤ (n-1)/2) : units n f j = 0 := by
    unfold units
    split
    next hc => exact low ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj, by omega⟩,hc⟩⟩
    next => rfl
  intro x hx
  have hzero : units n f (x % n) = 0 := by
    have hx' := Nat.mod_lt x (show 0 < n by omega)
    by_contra he
    rcases unit_support hn f _ hx' he with ⟨a,b⟩ | ⟨a,b⟩
    · exact he (small _ a b)
    have reflecting := units_match hm (x := n-x % n) (y := x % n)
      (by rw [Nat.sub_add_cancel hx'.le])
    rw [small _ a b, mul_zero] at reflecting
    exact he reflecting
  rw [(units_period hf).mod, units, ite_eq_left hx] at hzero
  exact hzero

theorem hidden (hn : 0 < n) (hk : 0 < k) (hf : Period n f)
    (hm : Match n k f) (hz : Has k f 0) : Hidden n k n.primeFactors.toList f := by
  obtain ⟨g,hg,gm,he,hv⟩ := PeriodicLimits.reduce hn hk (regular hn hk) hf hm
  refine ⟨g,hg,?_,he⟩
  by_cases low : n ≤ 2
  · exact small hn low hg ((hv 0).mp hz)
  · exact unit_zero (by omega) hk hg gm ((hv 0).mp hz)

lemma chain_match (hn : 0 < n) (hk : 0 < k) (hf : Period n f)
    (l : List ℕ) (hl : ∀ p ∈ l, 1 < p) (h : Match n k (chain k l f)) : Match n k f := by
  induction l with
  | nil => exact h
  | cons p l ih =>
    exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (match_of_step hn (hl p (by simp)) hk (hf.chain k l) h)

theorem hidden_iff (hn : 0 < n) (hk : 0 < k) (hf : Period n f) (hm : Match n k f) :
    Has k f 0 ↔ Hidden n k n.primeFactors.toList f := by
  refine ⟨hidden hn hk hf hm,?_⟩
  rintro ⟨g,hg,hu,rfl⟩
  have hp (p : ℕ) (he : p ∈ n.primeFactors.toList) : p.Prime ∧ p ∣ n := by
    have d := Nat.mem_primeFactors.mp (mem_toList.mp he)
    exact ⟨d.1,d.2.1⟩
  have hgm := chain_match hn hk hg _ (fun p he => (hp p he).1.one_lt) hm
  have eq : units n g = fun _ => 0 := by
    ext x
    by_cases h : x.Coprime n
    · exact (ite_eq_left h).trans (hu x h)
    · exact ite_eq_right h
  rw [transfer (regular hn hk) hg hgm _ (nodup_toList _) hp, keep_units hn.ne', eq]
  exact PeriodicLimits.zero k

theorem period_one (hk : 0 < k) (hf : Period 1 f) (hm : Match 1 k f)
    (hz : Has k f 0) : ∀ x, f x = 0 := by
  obtain ⟨g,_,hg,h⟩ := hidden (by decide) hk hf hm hz
  have he : chain k (Nat.primeFactors 1).toList g = g := by simp [chain]
  rw [he] at h
  exact fun x => h ▸ hg x (Nat.coprime_one_right _)

end PeriodicAnalytic
end

section
open Finset
namespace PeriodicChebyshev

theorem interlace {g h : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (h x) x)
    (s : Finset ℝ) (hs : ∀ x ∈ s, g x = 0) :
    ∃ t : Finset ℝ, t.card = s.card - 1 ∧ (∀ x ∈ t, h x = 0) ∧
      ∀ b : ℝ, (∀ x ∈ s, b ≤ x) → ∀ y ∈ t, b < y := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨∅, by simp⟩
  | insert a s ha ih =>
    by_cases hne : s.Nonempty
    · have hna : a ∉ s := fun hin => (lt_irrefl a) (ha a hin)
      obtain ⟨t, ht, hz, hb⟩ := ih (fun x hx => hs x (mem_insert_of_mem hx))
      let b := s.min' hne
      have hbs : b ∈ s := s.min'_mem hne
      have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
      obtain ⟨y, hy, hdy⟩ := exists_hasDerivAt_eq_zero (ha b hbs) hc.continuousOn
        ((hs a (mem_insert_self a s)).trans (hs b (mem_insert_of_mem hbs)).symm)
        (fun x _ => hd x)
      have hbt : ∀ x ∈ t, b < x := hb b fun x hx => s.min'_le x hx
      have hyt : y ∉ t := fun hin => (lt_asymm hy.2 (hbt y hin))
      refine ⟨insert y t, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hyt, ht, card_insert_of_notMem hna]
        have := card_pos.mpr hne
        omega
      · intro x hx
        rcases mem_insert.mp hx with rfl | he
        · exact hdy
        · exact hz x he
      · intro z h x hx
        rcases mem_insert.mp hx with rfl | he
        · exact lt_of_le_of_lt (h a (mem_insert_self a s)) hy.1
        · exact lt_of_le_of_lt (h b (mem_insert_of_mem hbs)) (hbt x he)
    · have he := not_nonempty_iff_eq_empty.mp hne
      exact ⟨∅, by simp [he]⟩

variable {ι : Type*}

noncomputable def value (u : Finset ι) (a b : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ u, a i * Real.exp (b i * x)

theorem derivative (u : Finset ι) (a b : ι → ℝ) (x : ℝ) :
    HasDerivAt (value u a b) (value u (fun i => a i * b i) b x) x := by
  unfold value
  apply HasDerivAt.fun_sum
  intro i _
  convert (((hasDerivAt_id' x).const_mul (b i)).exp.const_mul (a i)) using 1
  ring

theorem shift (u : Finset ι) (a b : ι → ℝ) (x z : ℝ) :
    value u a (fun i => b i - z) x = value u a b x / Real.exp (z*x) := by
  simp only [value, div_eq_mul_inv, sub_mul, Real.exp_sub, sum_mul, mul_assoc]

theorem bound {u : Finset ι} {a b : ι → ℝ} (hu : u.Nonempty)
    (ha : ∀ i ∈ u, a i ≠ 0) (hb : Set.InjOn b ↑u)
    (s : Finset ℝ) (hs : ∀ x ∈ s, value u a b x = 0) : s.card < u.card := by
  classical
  induction u using Finset.induction_on generalizing a b s with
  | empty => simp at hu
  | @insert i u hi ih =>
    rw [card_insert_of_notMem hi]
    by_cases h : u.Nonempty
    · let z (j : ι) := b j - b i
      let w (j : ι) := a j * z j
      have hsub (j : ι) (hj : j ∈ u) : j ∈ insert i u := mem_insert_of_mem hj
      have hz : ∀ j ∈ u, w j ≠ 0 := by
        intro j hj
        refine mul_ne_zero (ha j (hsub j hj)) (sub_ne_zero.mpr ?_)
        intro he
        exact hi ((hb (hsub j hj) (mem_insert_self i u) he) ▸ hj)
      have hinj : Set.InjOn z ↑u := by
        intro j hj k hk he
        exact hb (hsub j hj) (hsub k hk) (sub_left_inj.mp he)
      have hd (x : ℝ) : HasDerivAt (value (insert i u) a z) (value u w z x) x := by
        have hd' := derivative (insert i u) a z x
        change HasDerivAt _ (value (insert i u) w z x) _ at hd'
        have he : value (insert i u) w z x = value u w z x := by
          simp [value, sum_insert hi, w, z]
        rwa [he] at hd'
      have hs' : ∀ x ∈ s, value (insert i u) a z x = 0 := by
        intro x hx
        rw [show z = fun j => b j - b i from rfl, shift, hs x hx, zero_div]
      obtain ⟨t, ht, hv, _⟩ := interlace hd s hs'
      have := ih h hz hinj t hv
      omega
    · have he := not_nonempty_iff_eq_empty.mp h
      subst u
      have se : s = ∅ := by
        by_contra hns
        obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hns
        have hz := hs x hx
        simp only [value, insert_empty_eq, sum_singleton] at hz
        exact (mul_ne_zero (ha i (mem_insert_self _ _)) (Real.exp_pos _).ne') hz
      simp [se]

theorem detect {u : Finset ι} {a b : ι → ℝ} (hb : Set.InjOn b ↑u)
    {s : Finset ℝ} (hsize : u.card ≤ s.card)
    (hs : ∀ x ∈ s, value u a b x = 0) : ∀ i ∈ u, a i = 0 := by
  classical
  intro i hi
  by_contra hne
  let v := u.filter (fun j => a j ≠ 0)
  have sub : v ⊆ u := filter_subset _ _
  have hn : v.Nonempty := ⟨i, mem_filter.mpr ⟨hi, hne⟩⟩
  have ha : ∀ j ∈ v, a j ≠ 0 := fun _ hj => (mem_filter.mp hj).2
  have hz (x : ℝ) (hx : x ∈ s) : value v a b x = 0 := by
    refine Eq.trans (sum_subset sub ?_) (hs x hx)
    intro j hj hn'
    have he : a j = 0 := by
      by_contra h
      exact hn' (mem_filter.mpr ⟨hj, h⟩)
    simp [he]
  have hle := (card_le_card sub).trans hsize
  exact (not_lt_of_ge hle) (bound hn ha (hb.mono sub) s hz)

theorem powers {u : Finset ι} {a b : ι → ℝ} (hp : ∀ i ∈ u, 0 < b i)
    (hb : Set.InjOn b ↑u) {s : Finset ℝ} (hsize : u.card ≤ s.card)
    (hs : ∀ x ∈ s, ∑ i ∈ u, a i * (b i) ^ x = 0) :
    ∀ i ∈ u, a i = 0 := by
  have hinj : Set.InjOn (fun i => Real.log (b i)) ↑u := by
    intro i hi j hj he
    exact hb hi hj (Real.log_injOn_pos (hp i hi) (hp j hj) he)
  apply detect hinj hsize
  intro x hx
  refine Eq.trans (sum_congr rfl ?_) (hs x hx)
  intro i hi
  rw [Real.rpow_def_of_pos (hp i hi)]

theorem rational {u : Finset ι} {a b : ι → ℚ} (hp : ∀ i ∈ u, 0 < b i)
    (hb : Set.InjOn b ↑u) {s : Finset ℕ} (hsize : u.card ≤ s.card)
    (hs : ∀ x ∈ s, ∑ i ∈ u, a i * (b i) ^ x = 0) :
    ∀ i ∈ u, a i = 0 := by
  let t := s.image (fun x : ℕ => (x : ℝ))
  have ht : t.card = s.card := card_image_of_injective _ Nat.cast_injective
  have hp' : ∀ i ∈ u, 0 < (b i : ℝ) := fun i hi => by exact_mod_cast hp i hi
  have hb' : Set.InjOn (fun i => (b i : ℝ)) ↑u := by
    intro i hi j hj h
    change (b i : ℝ) = (b j : ℝ) at h
    exact hb hi hj (by exact_mod_cast h)
  have hs' : ∀ x ∈ t, ∑ i ∈ u, (a i : ℝ) * (b i : ℝ) ^ x = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    simp only [Real.rpow_natCast]
    exact_mod_cast hs y hy
  intro i hi
  exact_mod_cast powers hp' hb' (hsize.trans_eq ht.symm) hs' i hi

end PeriodicChebyshev
end

section
open Finset PeriodicOperator
namespace PeriodicTensor

variable {ι : Type} {u : Finset ι} {p n k s : ℕ} {b : ι → ℕ} {f : ι → Table}
variable {a t : ℕ → ℕ} {r : ℕ → ℚ}

def expand (u : Finset ι) (b : ι → ℕ) (f : ι → Table) (k : ℕ) : Table :=
  fun x => ∑ i ∈ u, f i x * weight (b i) k

def extendBase (p : ℕ) (b : ι → ℕ) (i : ι × ℕ) : ℕ := b i.1 * p^i.2

def extendRow (p v : ℕ) (c : ℚ) (f : ι → Table) (i : ι × ℕ) : Table :=
  layer p v c i.2 (f i.1)

lemma stops_expand {v : ℕ} {c : ℚ}
    (h : ∀ i ∈ u, Stops p s v c (f i)) : Stops p s v c (expand u b f k) := by
  intro x
  rw [expand, expand, mul_sum]
  exact sum_congr rfl fun i hi => by rw [h i hi x, mul_assoc]

lemma expand_layer (u : Finset ι) (b : ι → ℕ) (f : ι → Table) (k p v j x : ℕ) (c : ℚ) :
    layer p v c j (expand u b f k) x =
      ∑ i ∈ u, layer p v c j (f i) x * weight (b i) k := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [layer, expand, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring

lemma expand_more (u : Finset ι) (b : ι → ℕ) (f : ι → Table) (k p s v : ℕ) (c : ℚ) :
    numerator p s v k c (expand u b f k) =
      expand (u ×ˢ range (s+1)) (extendBase p b) (extendRow p v c f) k := by
  ext x
  simp only [numerator, expand_layer, sum_mul]
  rw [sum_comm, expand, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [extendBase, extendRow, weight_mul, weight_pow, mul_assoc]

lemma idx (hp : p.Prime) {m : ℕ} (hm : 0 < m) (h : ¬p ∣ m) (j : ℕ) :
    (m*p^j).factorization p = j := by
  rw [Nat.factorization_mul hm.ne' (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h, Nat.factorization_pow_self hp, zero_add]

lemma inj_more (hp : p.Prime) (hpos : ∀ i ∈ u, 0 < b i)
    (hb : Set.InjOn b ↑u) (hnp : ∀ i ∈ u, ¬p ∣ b i) :
    Set.InjOn (extendBase p b) ↑(u ×ˢ range (s+1)) := by
  rintro ⟨i,j⟩ hi ⟨d,v⟩ hd e
  have hx := (mem_product.mp hi).1
  have hy := (mem_product.mp hd).1
  change b i * p^j = b d * p^v at e
  have hj := idx hp (hpos i hx) (hnp i hx) j
  rw [e, idx hp (hpos d hy) (hnp d hy)] at hj
  subst v
  exact Prod.ext (hb hx hy (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) e)) rfl

lemma at_units {S : Finset ℕ} (hpos : ∀ i ∈ u, 0 < b i)
    (hb : Set.InjOn b ↑u) (hs : u.card ≤ S.card)
    (hz : ∀ k ∈ S, Hidden n k [] (expand u b f k)) (x : ℕ) (hx : x.Coprime n) :
    ∀ i ∈ u, f i x = 0 := by
  have hp : ∀ i ∈ u, 0 < (b i : ℚ)⁻¹ := fun i hi => inv_pos.mpr (by exact_mod_cast hpos i hi)
  have hinj : Set.InjOn (fun i => (b i : ℚ)⁻¹) ↑u := by
    intro i hi j hj he
    have hh : (b i : ℚ) = b j := inv_injective he
    exact hb hi hj (by exact_mod_cast hh)
  apply PeriodicChebyshev.rational (a := fun i => f i x) hp hinj hs
  intro k hk
  obtain ⟨g,_,h,he⟩ := hz k hk
  change expand u b f k x = 0
  rw [← he]
  exact h x hx

def width (a : ℕ → ℕ) (l : List ℕ) : ℕ := (l.map fun p => a p + 1).prod

lemma enough {S : Finset ℕ} (hn : 1 < n) (hk : ∀ k ∈ S, 0 < k)
    (l : List ℕ) (nd : l.Nodup)
    (prime : ∀ p ∈ l, p.Prime ∧ p ∣ n) (unit : ∀ p ∈ l, (t p).Coprime n)
    (m : ℕ) (prior : ∀ y : ℕ, y.Coprime n → y.Coprime m)
    (rest : ∀ y : ℕ, y.Coprime m → (∀ p ∈ l, ¬p ∣ y) → y.Coprime n)
    (hpos : ∀ i ∈ u, 0 < b i) (hb : Set.InjOn b ↑u)
    (clean : ∀ p ∈ l, ∀ i ∈ u, ¬p ∣ b i)
    (stop : ∀ p ∈ l, ∀ i ∈ u, Stops p (a p) (t p) (r p) (f i))
    (hs : u.card * width a l ≤ S.card)
    (hz : ∀ k ∈ S, Hidden n k l (expand u b f k)) :
    ∀ x : ℕ, 0 < x → x.Coprime m → ∀ i ∈ u, f i x = 0 := by
  induction l generalizing ι u b f m with
  | nil =>
    intro x _ hx
    exact at_units hpos hb (by simpa [width] using hs) hz x (rest x hx (by simp))
  | cons p l ih =>
    have hnd := List.nodup_cons.mp nd
    have hp := (prime p (by simp)).1
    have hpn := (prime p (by simp)).2
    have ht := unit p (by simp)
    have htp : 0 < t p := by
      by_contra! he
      have h := ht
      rw [Nat.eq_zero_of_le_zero he, Nat.coprime_zero_left] at h
      omega
    have sub (q : ℕ) (hq : q ∈ l) : q ∈ p::l := List.mem_cons_of_mem _ hq
    let v := u ×ˢ range (a p+1)
    let c := extendBase p b
    let g := extendRow p (t p) (r p) f
    have prior' (y : ℕ) (hy : y.Coprime n) : y.Coprime (m*p) :=
      (prior y hy).mul_right (hy.of_dvd_right hpn)
    have rest' (y : ℕ) (hy : y.Coprime (m*p)) (no : ∀ q ∈ l, ¬q ∣ y) :
        y.Coprime n := by
      have h := Nat.coprime_mul_iff_right.mp hy
      apply rest y h.1
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp.coprime_iff_not_dvd.mp h.2.symm
      · exact no q hq
    have pos' : ∀ j ∈ v, 0 < c j := fun j hj =>
      Nat.mul_pos (hpos _ (mem_product.mp hj).1) (pow_pos hp.pos _)
    have clean' : ∀ q ∈ l, ∀ j ∈ v, ¬q ∣ c j := by
      intro q hq j hj
      have hq' := (prime q (sub q hq)).1
      have ne : q ≠ p := by rintro rfl; exact hnd.1 hq
      exact hq'.coprime_iff_not_dvd.mp
        ((hq'.coprime_iff_not_dvd.mpr (clean q (sub q hq) _ (mem_product.mp hj).1)).mul_right
          (((Nat.coprime_primes hq' hp).mpr ne).pow_right j.2))
    have stop' : ∀ q ∈ l, ∀ j ∈ v, Stops q (a q) (t q) (r q) (g j) := by
      intro q hq j hj
      exact (stop q (sub q hq) _ (mem_product.mp hj).1).layer _ _ _ _
    have hs' : v.card * width a l ≤ S.card := by
      simpa [v, width, card_product, Nat.mul_assoc] using hs
    have hz' (k : ℕ) (h : k ∈ S) : Hidden n k l (expand v c g k) := by
      have doc := (hz k h).remove (by omega) hp.one_lt (hk k h) ht
        (stops_expand (stop p (by simp)))
      rw [expand_more] at doc
      exact doc
    have ans := ih hnd.2 (fun q hq => prime q (sub q hq)) (fun q hq => unit q (sub q hq))
      (m*p) prior' rest' pos' (inj_more hp hpos hb (clean p (by simp))) clean' stop' hs' hz'
    intro x hx hx' i hi
    obtain ⟨d,y,no,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx.ne' p hp.ne_one
    rw [he] at hx hx' ⊢
    have hy : 0 < y := Nat.pos_of_ne_zero (fun e => by simp [e] at hx)
    have cop : y.Coprime (m*p) := (hx'.of_dvd_left (dvd_mul_left _ _)).mul_right
      (hp.coprime_iff_not_dvd.mpr no).symm
    let R : ℕ → Prop := fun z => 0 < z ∧ z.Coprime (m*p)
    apply recover (R := R) (stop p (by simp) i hi) _ _ d y ⟨hy,cop⟩
    · intro z hz
      exact ⟨Nat.mul_pos htp hz.1, (prior' _ ht).mul_left hz.2⟩
    · intro j hj z h
      exact ans z h.1 h.2 (i,j) (mem_product.mpr ⟨hi, mem_range.mpr (by omega)⟩)

theorem detect {S : Finset ℕ} {z : Table} (hn : 1 < n)
    (hk : ∀ k ∈ S, 0 < k) (cycle : Period n z)
    (unit : ∀ p ∈ n.primeFactors, (t p).Coprime n)
    (stop : ∀ p ∈ n.primeFactors, Stops p (a p) (t p) (r p) z)
    (hs : (∏ p ∈ n.primeFactors, (a p + 1)) ≤ S.card)
    (hz : ∀ k ∈ S, Hidden n k n.primeFactors.toList z) : ∀ x, z x = 0 := by
  let l := n.primeFactors.toList
  have prime (p : ℕ) (hp : p ∈ l) : p.Prime ∧ p ∣ n := by
    have h := Nat.mem_primeFactors.mp (mem_toList.mp hp)
    exact ⟨h.1, h.2.1⟩
  have rest (y : ℕ) (_ : y.Coprime 1) (no : ∀ p ∈ l, ¬p ∣ y) : y.Coprime n := by
    apply Nat.coprime_of_dvd'
    intro p hp hm hd
    exact (no p (mem_toList.mpr (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)) hm).elim
  let v : Finset ℕ := {0}
  let d : ℕ → ℕ := fun _ => 1
  let g : ℕ → Table := fun _ => z
  have hs' : v.card * width a l ≤ S.card := by
    simpa only [v, card_singleton, one_mul, width, l, prod_map_toList] using hs
  have hz' (k : ℕ) (h : k ∈ S) : Hidden n k l (expand v d g k) := by
    have eq : expand v d g k = z := by ext x; simp [v,d,g,expand,weight]
    rw [eq]
    exact hz k h
  have ans := enough hn hk l (nodup_toList _) prime (t := t)
    (fun p hp => unit _ (mem_toList.mp hp)) 1 (fun y _ => Nat.coprime_one_right _) rest
    (b := d) (u := v) (f := g) (fun _ _ => by decide)
    (by intro i hi j hj _; simp [v] at hi hj; exact hi.trans hj.symm)
    (fun p hp _ _ => (prime p hp).1.not_dvd_one)
    (r := r) (fun p hp _ _ => stop p (mem_toList.mp hp)) hs' hz'
  intro x
  have eq := ans (x+n) (by omega) (Nat.coprime_one_right _) 0 (mem_singleton_self _)
  change z (x+n) = 0 at eq
  exact (cycle (x := x+n) (y := x) (Nat.add_mod_right _ _)).symm.trans eq

def substitute (n p : ℕ) : ℕ :=
  if h : p.Prime ∧ n ≠ 0 then
    (Nat.chineseRemainder ((Nat.coprime_ordCompl h.1 h.2).pow_left (n.factorization p)) 1 p).val
  else 1

lemma substitute_info (hn : n ≠ 0) (hp : p.Prime) :
    (substitute n p).Coprime n ∧
      p^(n.factorization p+1) ≡ p^n.factorization p * substitute n p [MOD n] := by
  let e := n.factorization p
  let m := n / p^e
  have cp : p.Coprime m := Nat.coprime_ordCompl hp hn
  have h : substitute n p ≡ 1 [MOD p^e] ∧ substitute n p ≡ p [MOD m] := by
    unfold substitute
    rw [dite_eq_left ⟨hp,hn⟩]
    exact (Nat.chineseRemainder (cp.pow_left e) 1 p).property
  have he : p^e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  constructor
  · have a : (substitute n p).Coprime (p^e) := by
      rw [Nat.coprime_iff_gcd_eq_one, h.1.gcd_eq, Nat.gcd_one_left]
    have b : (substitute n p).Coprime m := by
      rw [Nat.coprime_iff_gcd_eq_one, h.2.gcd_eq, cp.gcd_eq_one]
    exact he ▸ a.mul_right b
  · have eq := h.2.symm.mul_left' (p^e)
    rw [he] at eq
    rw [pow_succ]
    exact eq

theorem basic {S : Finset ℕ} {z : Table} (hn : 1 < n)
    (hk : ∀ k ∈ S, 0 < k) (cycle : Period n z)
    (hs : n.divisors.card ≤ S.card)
    (hz : ∀ k ∈ S, Hidden n k n.primeFactors.toList z) : ∀ x, z x = 0 := by
  have nn : n ≠ 0 := by omega
  rw [Nat.card_divisors nn] at hs
  apply detect (a := fun p => n.factorization p) (t := substitute n) (r := fun _ => 1)
    hn hk cycle (fun p hp => (substitute_info nn (Nat.mem_primeFactors.mp hp).1).1) _ hs hz
  intro p hp x
  rw [one_mul, ← mul_assoc]
  exact cycle ((substitute_info nn (Nat.mem_primeFactors.mp hp).1).2.mul_right x)

lemma count_width {m : ℕ} (hn : n ≠ 0) (hd : m ∣ n) :
    (∏ p ∈ n.primeFactors, (m.factorization p + 1)) = m.divisors.card := by
  have hm : m ≠ 0 := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)).ne'
  rw [Nat.card_divisors hm]
  symm
  apply prod_subset (Nat.primeFactors_mono hd hn)
  intro p hp hpm
  have nd : ¬ p ∣ m := fun h => hpm
    (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, h, hm⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd nd, zero_add]

theorem restricted {m : ℕ} {S : Finset ℕ} {z : Table} (hn : 1 < n)
    (hk : ∀ k ∈ S, 0 < k) (cycle : Period n z) (hd : m ∣ n)
    (off : ∀ p ∈ n.primeFactors, m.factorization p < n.factorization p →
      ∀ x, z (p^(m.factorization p+1)*x) = 0)
    (hs : m.divisors.card ≤ S.card)
    (hz : ∀ k ∈ S, Hidden n k n.primeFactors.toList z) : ∀ x, z x = 0 := by
  have nn : n ≠ 0 := by omega
  have hm := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero nn)).ne'
  have le := (Nat.factorization_le_iff_dvd hm nn).mpr hd
  rw [← count_width nn hd] at hs
  let r (p : ℕ) : ℚ := if m.factorization p < n.factorization p then 0 else 1
  apply detect (a := fun p => m.factorization p) (t := substitute n) (r := r)
    hn hk cycle (fun p hp => (substitute_info nn (Nat.mem_primeFactors.mp hp).1).1) _ hs hz
  intro p hp x
  by_cases h : m.factorization p < n.factorization p
  · simp [r, h, off p hp h x]
  · have he := le_antisymm (le p) (le_of_not_gt h)
    unfold r
    rw [ite_eq_right h, one_mul, he, ← mul_assoc]
    exact cycle ((substitute_info nn (Nat.mem_primeFactors.mp hp).1).2.mul_right x)

theorem gcd_support {m : ℕ} {S : Finset ℕ} {z : Table} (hn : 1 < n)
    (hk : ∀ k ∈ S, 0 < k) (cycle : Period n z) (hd : m ∣ n)
    (off : ∀ x, z x ≠ 0 → Nat.gcd x n ∣ m)
    (hs : m.divisors.card ≤ S.card)
    (hz : ∀ k ∈ S, Hidden n k n.primeFactors.toList z) : ∀ x, z x = 0 := by
  have nn : n ≠ 0 := by omega
  have hm := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero nn)).ne'
  apply restricted hn hk cycle hd _ hs hz
  intro p hp he x
  have prime := (Nat.mem_primeFactors.mp hp).1
  have d : p^(m.factorization p+1) ∣ n :=
    dvd_trans (pow_dvd_pow p he) (Nat.ordProj_dvd n p)
  by_contra h
  have bad := dvd_trans (Nat.dvd_gcd (dvd_mul_right _ x) d) (off _ h)
  have le := (Nat.factorization_le_iff_dvd (pow_ne_zero _ prime.ne_zero) hm).mpr bad p
  rw [Nat.factorization_pow_self prime] at le
  omega

end PeriodicTensor
end

theorem Conjectures.ArxivProblems.PrimeRecurrenceZeroDetection :
  (by
  classical
  exact ∀ (n : ℕ) (s : Finset ℕ) (a t : ℕ → ℕ) (r f : ℕ → ℚ),
    1 < n → (∀ k ∈ s, 0 < k) → (∀ ⦃x y : ℕ⦄, Nat.ModEq n x y → f x = f y) →
    (∀ p ∈ n.primeFactors, (t p).Coprime n) →
    (∀ p ∈ n.primeFactors, ∀ x, f (p^(a p+1)*x) = r p * f (p^(a p)*(t p*x))) →
    (∏ p ∈ n.primeFactors, (a p+1)) ≤ s.card →
    (∀ k ∈ s, ∀ ⦃x y : ℕ⦄, n ∣ x+y → f y = (-1:ℚ)^k * f x) →
    (∀ k ∈ s, Filter.Tendsto (fun b : ℕ => ∑ i ∈ Finset.range b,
            (f (i+1) : ℂ) / ((↑(i+1) : ℂ)^k)) Filter.atTop (nhds 0)) → ∀ x, f x = 0) := by
  intro n s a t r f hn hk hf ht stop many refl hz
  exact PeriodicTensor.detect (a:=a) (t:=t) (r:=r) (z:=f) (S:=s) hn hk hf ht stop many
    (fun k he => PeriodicAnalytic.hidden (by omega) (hk k he) hf (refl k he) (hz k he))
