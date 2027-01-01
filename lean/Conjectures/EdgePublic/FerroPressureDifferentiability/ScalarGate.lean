import Conjectures.EdgePublic.FerroPressureDifferentiability.Core

noncomputable section
namespace FTOD.Press.Sample
open Finset Complex
open scoped ComplexConjugate

def mass (t : ℝ) (b : Option Bool) : ℝ :=
  match b with
  | none => 1-t
  | some _ => t/2

structure Slot where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Slot

def sum (A : Slot) := A.a + A.b
def prod (A : Slot) := A.a * A.b

def Ok (A : Slot) := |A.a| ≤ 1 ∧ |A.b| ≤ 1 ∧ |A.c| ≤ 1

lemma Ok.sum_le {A : Slot} (ha : A.Ok) : |A.sum| ≤ 2 :=
  (abs_add_le _ _).trans (by linarith only [ha.1, ha.2.1])

lemma Ok.prod_le {A : Slot} (ha : A.Ok) : |A.prod| ≤ 1 := by
  rw [prod,abs_mul]
  exact (mul_le_mul_of_nonneg_right ha.1 (abs_nonneg _)).trans (by simpa using ha.2.1)

def step (A : Slot) (α : ℝ) (i : Option Bool) (z : ℂ) : ℂ :=
  pulse α i z A.a A.b A.c

def core (A : Slot) (α : ℝ) (z : ℂ) : ℂ :=
  1 + α*A.sum + (α:ℂ)^2*z*A.c

def skew (A : Slot) (α : ℝ) : ℝ :=
  α*A.sum + 2*α^2*A.prod

theorem plus (A : Slot) (α : ℝ) (z : ℂ) :
    A.step α (some true) z = A.core α z + I*A.skew α := by
  rw [step,pulse,xi,ite_eq_left rfl,core,skew,sum,prod]
  push_cast
  linear_combination (α:ℂ)^2*A.a*A.b*Complex.I_sq

theorem minus (A : Slot) (α : ℝ) (z : ℂ) :
    A.step α (some false) z = A.core α z - I*A.skew α := by
  simp only [step,pulse,xi,Bool.false_eq_true,↓reduceIte,core,skew,sum,prod]
  push_cast
  linear_combination (α:ℂ)^2*A.a*A.b*Complex.I_sq

def same (t α : ℝ) (A B : Slot) (x : ℝ) : ℝ :=
  1 - t + t * ((1+α*A.sum + α^2*x*A.c)*(1+α*B.sum - α^2*x*B.c) -
    A.skew α * B.skew α)

def mixed (t α : ℝ) (A B : Slot) (z : ℂ) : ℂ :=
  1 - t + t * (A.core α z * B.core α (conj z) + A.skew α * B.skew α)

def base (t α : ℝ) (A B : Slot) : ℝ :=
  1 - t + t * ((1+α*A.sum)*(1+α*B.sum) + A.skew α * B.skew α)

theorem mixed_zero (t α : ℝ) (A B : Slot) :
    mixed t α A B 0 = (base t α A B : ℂ) := by
  simp [mixed,base,core]

private lemma pair_same (t : ℝ) (a b c d : ℂ) :
    (1-t:ℂ) + ((t:ℂ)/2 * ((a-I*b)*(c-I*d)) + (t:ℂ)/2 * ((a+I*b)*(c+I*d))) =
      1-t + t*(a*c-b*d) := by
  linear_combination (t:ℂ)*b*d*Complex.I_sq

private lemma pair_mixed (t : ℝ) (a b c d : ℂ) :
    (1-t:ℂ) + ((t:ℂ)/2 * ((a-I*b)*(c+I*d)) + (t:ℂ)/2 * ((a+I*b)*(c-I*d))) =
      1-t + t*(a*c+b*d) := by
  linear_combination - (t:ℂ)*b*d*Complex.I_sq

theorem same_eq (t α : ℝ) (A B : Slot) (x : ℝ) :
    (∑ i, (mass t i : ℂ) * (A.step α i x * B.step α i (-(x:ℂ)))) =
      (same t α A B x : ℂ) := by
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp only [mass,show ∀ C : Slot, ∀ z : ℂ, C.step α none z = 1 from fun _ _ => rfl,
    mul_one,plus,minus, Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,
    Complex.ofReal_ofNat]
  rw [add_comm (_ * ((_ + _) * (_ + _))),pair_same]
  simp [same,core,sub_eq_add_neg]

theorem mixed_eq (t α : ℝ) (A B : Slot) (z : ℂ) :
    (∑ i, (mass t i : ℂ) * (A.step α i z * conj (B.step α i z))) =
      mixed t α A B z := by
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp only [mass,show ∀ C : Slot, C.step α none z = 1 from fun _ => rfl, map_one,mul_one,
    plus,minus, Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div, Complex.ofReal_ofNat,
    map_add,map_sub,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul,sub_neg_eq_add,
    ← sub_eq_add_neg]
  have h : conj (B.core α z) = B.core α (conj z) := by simp [core]
  rw [add_comm (_ * ((_ + _) * (_ - _))),h,pair_mixed]
  rfl

end Slot
end FTOD.Press.Sample
