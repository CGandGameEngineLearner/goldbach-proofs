import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
open Finset
namespace SubBias

open Complex

def ep (x : ℝ) : ℂ := Complex.exp (x * (2 * Real.pi * I))
def wave (x : ℝ) (z : ℕ) := ep (x*z)

lemma ep_zero : ep 0 = 1 := by simp [ep]

lemma ep_add (x y : ℝ) : ep (x+y) = ep x * ep y := by
  simp only [ep,ofReal_add,add_mul,Complex.exp_add]

lemma ep_sub (x y : ℝ) : ep (x-y) = ep x / ep y := by
  simp only [ep,ofReal_sub,sub_mul,Complex.exp_sub]

lemma ep_mul_nat (x : ℝ) (n : ℕ) : ep (x*n) = ep x ^ n := by
  induction n with
  | zero => simp [ep_zero]
  | succ n ih => rw [Nat.cast_succ,mul_add, mul_one, ep_add, ih,pow_succ]

lemma ep_norm (x : ℝ) : ‖ep x‖ = 1 := by
  have e : ep x = exp (↑(x * (2 * Real.pi)) * I) := by unfold ep; push_cast; ring_nf
  rw [e,norm_exp_ofReal_mul_I]

lemma ep_int (n : ℤ) : ep n = 1 := by
  unfold ep
  rw [ofReal_intCast,exp_int_mul_two_pi_mul_I]

lemma ep_nat (n : ℕ) : ep n = 1 := by exact_mod_cast ep_int (n:ℤ)

lemma ep_iff (x : ℝ) : ep x = 1 ↔ ∃ i : ℤ, x = i := by
  constructor
  · intro h
    have e := exp_eq_one_iff.mp h
    obtain ⟨i,hi⟩ := e
    have : (2 * (Real.pi:ℂ) * I) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    refine ⟨i,?_⟩
    apply ofReal_injective
    rw [ofReal_intCast]
    exact mul_right_cancel₀ this hi
  · rintro ⟨i,rfl⟩; exact ep_int i

lemma ep_mod {x y : ℝ} (n : ℤ) (h : x-y = n) : ep x = ep y := by
  rw [show x=y+n by linarith,ep_add,ep_int,mul_one]

lemma wave_norm (x : ℝ) (z : ℕ) : ‖wave x z‖ = 1 := ep_norm _

lemma wave_mod (x : ℝ) (n : ℤ) : wave (x+n) = wave x := by
  funext z
  apply ep_mod (n*z)
  push_cast
  ring

lemma ep_cancel {x : ℝ} {n : ℕ} (hn : ep (x*n) = 1) (hx : ep x ≠ 1) :
    ∑ i ∈ range n, ep (x*i) = 0 := by
  simp_rw [ep_mul_nat]
  rw [ep_mul_nat] at hn
  rw [geom_sum_eq hx,hn,sub_self,zero_div]

lemma ep_third (m : ℤ) : ep (m/3) = 1 ↔ 3 ∣ m := by
  rw [ep_iff]
  constructor
  · rintro ⟨i,e⟩
    exact ⟨i, by have h : (m:ℝ) = 3*i := by linarith
                 exact_mod_cast h⟩
  · rintro ⟨i,rfl⟩
    refine ⟨i,?_⟩
    push_cast
    ring

lemma sum_three (x : ℝ) (m : ℤ) :
    (∑ i ∈ range 3, ep (((x+i)/3)*m)) =
      if 3 ∣ m then 3*ep (x*(m/3)) else 0 := by
  have e (i : ℕ) : ep (((x+i)/3)*m) = ep (x*(m/3))*ep ((m/3:ℝ)*i) := by
    rw [← ep_add]
    congr 1
    ring
  simp_rw [e]
  rw [← mul_sum]
  split
  next h =>
    simp_rw [ep_mul_nat, (ep_third m).mpr h,one_pow]
    simp [mul_comm]
  next h =>
    have he : ep ((m/3:ℝ)*(↑(3:ℕ):ℝ)) = 1 := by
      rw [show (m/3:ℝ)*(↑(3:ℕ):ℝ) = m by push_cast; ring, ep_int]
    rw [ep_cancel he (mt (ep_third m).mp h),mul_zero]

lemma sum_flat {R : Type} [AddCommMonoid R] (n m : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (n*m), f i = ∑ i ∈ range n, ∑ j ∈ range m, f (i*m+j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

lemma ep_thirds (x : ℝ) (h z : ℕ) :
    (∑ i ∈ range 3, ep (((x+i)/3)*2^h*(2*z-1:ℝ))) =
      if 2*z % 3 = 1 then 3*ep (x*2^h*(((2*z-1)/3:ℕ):ℝ)) else 0 := by
  let m : ℤ := 2^h*(2*z-1:ℤ)
  have hm : (m:ℝ) = 2^h*(2*z-1:ℝ) := by unfold m; push_cast; rfl
  have hv : 3 ∣ m ↔ 2*z % 3 = 1 := by
    suffices e : ∀ a : ℕ, (3:ℤ) ∣ 2^a*(2*z-1:ℤ) ↔ 2*z % 3 = 1 from e h
    intro a
    induction a with
    | zero => rw [pow_zero, one_mul]; omega
    | succ a ih => rw [pow_succ',mul_assoc]; omega
  simp_rw [mul_assoc _ ((2:ℝ)^h) (2*z-1:ℝ),← hm]
  rw [sum_three]
  simp only [hv]
  split
  next h' =>
    have e : (3:ℝ)*(((2*z-1)/3:ℕ):ℝ) = (2*z-1:ℝ) := by
      have e' : (3:ℝ)*(((2*z-1)/3:ℕ):ℝ)+1=2*z := by
        exact_mod_cast (show 3*((2*z-1)/3)+1=2*z by omega)
      linarith
    rw [hm,←e]
    congr 2
    ring
  · rfl

end SubBias
