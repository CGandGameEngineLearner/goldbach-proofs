module

public import GoldbachCharacters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite projection on the good residues and exact exponent comparisons
for the choice r between N^(1/4) and 2 N^(1/4).  The analytic density
theorem and the lower bound for the main correlation are separate.
-/

@[expose] public section
namespace GoldbachCritical
open Finset

section
variable {ι R : Type*} [Fintype ι] [Nonempty ι] [Field R] [CharZero R]

noncomputable def avg (f : ι → R) : R :=
  (∑ x, f x) / (Fintype.card ι : R)

noncomputable def reflect (e : Equiv.Perm ι) (f : ι → R) (x : ι) : R :=
  f (e x) - avg f

theorem sum_reflect (e : Equiv.Perm ι) (f : ι → R) :
    ∑ x, reflect e f x = 0 := by
  have hc : (Fintype.card ι : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [reflect, Finset.sum_sub_distrib, Equiv.sum_comp, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, avg]
  rw [mul_div_cancel₀ _ hc, sub_self]

theorem reflect_twice (e : Equiv.Perm ι) (he : Function.Involutive e)
    (f : ι → R) (x : ι) : reflect e (reflect e f) x = f x - avg f := by
  have h : avg (reflect e f) = 0 := by
    rw [avg, sum_reflect, zero_div]
  rw [reflect, h, sub_zero, reflect, he x]

theorem reflect_thrice (e : Equiv.Perm ι) (he : Function.Involutive e)
    (f : ι → R) (x : ι) :
    reflect e (reflect e (reflect e f)) x = reflect e f x := by
  rw [reflect_twice e he, avg, sum_reflect, zero_div, sub_zero]

omit [Nonempty ι] [CharZero R] in
theorem correction (e : Equiv.Perm ι) (f g : ι → R) :
    (∑ x, f x * reflect e g x) =
    (∑ x, f x * g (e x)) - (∑ x, f x) * (∑ y, g y) / (Fintype.card ι : R) := by
  simp only [reflect, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, avg,
    mul_div_assoc]
end

theorem density_quad {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    2 * t + 4/3 * t^2 ≤ 3 * t / (3/2 - t) := by
  rw [le_div_iff₀ (by linarith : (0:ℝ) < 3/2 - t)]
  nlinarith [mul_nonneg ht (sq_nonneg t)]

theorem inside (x y : ℝ) : -4/3 * x^2 + 2*x*y ≤ 3/4 * y^2 := by
  nlinarith [sq_nonneg (4*x - 3*y)]

theorem outside {x y : ℝ} (hy : 0 ≤ y) (hxy : 12*y ≤ x) :
    -4/3 * x^2 + 2*x*y ≤ -168 * y^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2*x + 21*y by linarith)]

theorem real_pair {z u v w b r : ℝ}
    (hp : |u - z - b| ≤ r) (hm : |v - z + b| ≤ r) (hw : w = u+v-2*z) :
    |w| ≤ 2*r := by
  rw [hw, show u+v-2*z = (u-z-b)+(v-z+b) by ring]
  exact (abs_add_le _ _).trans (by linarith)

end GoldbachCritical
#print axioms GoldbachCritical.sum_reflect
#print axioms GoldbachCritical.reflect_twice
#print axioms GoldbachCritical.reflect_thrice
#print axioms GoldbachCritical.correction
#print axioms GoldbachCritical.density_quad
#print axioms GoldbachCritical.inside
#print axioms GoldbachCritical.outside
#print axioms GoldbachCritical.real_pair
