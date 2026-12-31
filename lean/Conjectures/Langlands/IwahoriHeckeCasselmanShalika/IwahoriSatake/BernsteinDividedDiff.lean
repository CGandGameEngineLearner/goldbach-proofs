
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Integral divided differences. Regularity comes from a finite support argument,
so no assumption on zero divisors in the coefficient ring is needed. -/


noncomputable section

namespace LFInfra.IwahoriSatake.Bernstein

open AddMonoidAlgebra Finset

/-- The data of a root and integral coroot. -/
structure Datum (L : Type*) [AddCommGroup L] where
  root : L
  pairing : L →ₗ[ℤ] ℤ
  two : pairing root = 2

variable {L : Type*} [AddCommGroup L] (R : Type*) [CommRing R]

abbrev Laurent (R L : Type*) [CommRing R] := AddMonoidAlgebra R L

def X (x : L) : Laurent R L := single x 1

theorem X_mul (x y : L) : X R x * X R y = X R (x + y) := by
  simp only [X, single_mul_single, one_mul]

theorem X_zero : X R (0 : L) = 1 := rfl

namespace Datum
variable (d : Datum L)

def reflect : L →+ L where
  toFun x := x - d.pairing x • d.root
  map_zero' := by simp
  map_add' x y := by rw [map_add, add_smul]; abel

theorem reflect_apply (x : L) : d.reflect x = x - d.pairing x • d.root := rfl

theorem pairing_reflect (x : L) : d.pairing (d.reflect x) = -d.pairing x := by
  rw [reflect_apply, map_sub, map_zsmul, d.two, zsmul_eq_mul, Int.cast_id]
  ring

theorem reflect_reflect (x : L) : d.reflect (d.reflect x) = x := by
  rw [reflect_apply, pairing_reflect, reflect_apply, neg_smul]
  abel

theorem reflect_root : d.reflect d.root = -d.root := by
  rw [reflect_apply, d.two, two_smul]
  abel

def S : Laurent R L →ₐ[R] Laurent R L :=
  mapDomainAlgHom R R d.reflect

theorem S_single (x : L) (r : R) : d.S R (single x r) = single (d.reflect x) r :=
  mapDomain_single (f := d.reflect)

theorem S_X (x : L) : d.S R (X R x) = X R (d.reflect x) := d.S_single R x 1

variable {R}

theorem S_S (f : Laurent R L) : d.S R (d.S R f) = f := by
  induction f using induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add, map_add, h, k]
  | single x r => rw [S_single, S_single, reflect_reflect]

variable (R)

def den : Laurent R L := 1 - X R (-d.root)

/-- A segment of length n, starting at x and running down the root string. -/
def segment (x : L) (n : ℕ) : Laurent R L :=
  ∑ i ∈ range n, X R (x - i • d.root)

theorem den_segment (x : L) (n : ℕ) :
    d.den R * d.segment R x n = X R x - X R (x - n • d.root) := by
  unfold segment
  rw [mul_sum]
  conv => rhs; lhs; rw [← sub_zero x, ← zero_smul ℕ d.root]
  rw [← sum_range_sub' (fun i => X R (x - i • d.root))]
  refine sum_congr rfl fun i _ => ?_
  rw [den, sub_mul, one_mul, X_mul, succ_nsmul]
  congr 2
  abel

/-- For negative pairing the segment starts at the reflected weight.
At pairing zero the empty sum is zero. -/
def string (x : L) : Laurent R L :=
  if d.pairing x < 0 then -d.segment R (d.reflect x) (-d.pairing x).toNat
  else d.segment R x (d.pairing x).toNat

theorem string_zero (x : L) (h : d.pairing x = 0) : d.string R x = 0 := by
  simp [string, h, segment]

theorem den_string (x : L) :
    d.den R * d.string R x = X R x - X R (d.reflect x) := by
  have step (y : L) (hy : 0 ≤ d.pairing y) :
      y - (d.pairing y).toNat • d.root = d.reflect y := by
    rw [← Nat.cast_smul_eq_nsmul ℤ, Int.toNat_of_nonneg hy, reflect_apply]
  unfold string
  split
  · rename_i h
    rw [mul_neg, den_segment, ← pairing_reflect, step _ (by rw [pairing_reflect]; omega),
      reflect_reflect, neg_sub]
  · rename_i h
    rw [den_segment, step _ (le_of_not_gt h)]

def D : Module.End R (Laurent R L) :=
  (Finsupp.linearCombination R (d.string R)).comp (coeffLinearEquiv R).toLinearMap

theorem D_single (x : L) (r : R) : d.D R (single x r) = r • d.string R x := by
  change Finsupp.linearCombination R (d.string R) (Finsupp.single x r) = _
  rw [Finsupp.linearCombination_single]

theorem D_X (x : L) : d.D R (X R x) = d.string R x := by
  rw [X, D_single, one_smul]

theorem D_positive (x : L) (h : 0 < d.pairing x) :
    d.D R (X R x) = ∑ i ∈ range (d.pairing x).toNat, X R (x - i • d.root) := by
  rw [D_X, string, ite_eq_right (not_lt_of_ge h.le)]
  rfl

theorem D_negative (x : L) (h : d.pairing x < 0) :
    d.D R (X R x) =
      -(∑ i ∈ range (-d.pairing x).toNat, X R (d.reflect x - i • d.root)) := by
  rw [D_X, string, ite_eq_left h]
  rfl

variable {R}

theorem fundamental (f : Laurent R L) : d.den R * d.D R f = f - d.S R f := by
  induction f using induction_linear with
  | zero => simp
  | add _ _ h k => rw [map_add, mul_add, h, k, map_add]; abel
  | single x r =>
    rw [D_single, mul_smul_comm, den_string, smul_sub, S_single]
    simp only [X, smul_single, smul_eq_mul, mul_one]

theorem den_kernel (f : Laurent R L) (h : d.den R * f = 0) : f = 0 := by
  classical
  by_contra hf
  have hn := Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hf)
  obtain ⟨x, hx, hmin⟩ := exists_min_image f.coeff.support d.pairing hn
  rw [den, sub_mul, one_mul, sub_eq_zero, X] at h
  have he : f.coeff (-d.root + x) = f.coeff x := by
    calc
      _ = (single (-d.root) 1 * f).coeff (-d.root + x) := congrArg
        (fun g : Laurent R L => g.coeff (-d.root + x)) h
      _ = _ := by rw [coeff_single_mul_add, one_mul]
  have hp := hmin (-d.root + x) (by
    rw [Finsupp.mem_support_iff, he]
    exact Finsupp.mem_support_iff.mp hx)
  rw [map_add, map_neg, d.two] at hp
  omega

theorem regular : IsLeftRegular (d.den R) := by
  intro f g h
  apply sub_eq_zero.mp
  apply d.den_kernel
  rw [mul_sub, sub_eq_zero]
  exact h

theorem cancel_den {f g : Laurent R L} (h : d.den R * f = d.den R * g) : f = g :=
  d.regular h

theorem leibniz (f g : Laurent R L) :
    d.D R (f * g) = d.D R f * g + d.S R f * d.D R g := by
  apply d.cancel_den
  rw [fundamental, map_mul, mul_add, ← mul_assoc, fundamental,
    mul_left_comm (d.den R), fundamental]
  ring

theorem D_S (f : Laurent R L) : d.D R (d.S R f) = -d.D R f := by
  apply d.cancel_den
  rw [fundamental, mul_neg, fundamental, S_S, neg_sub]

theorem S_D (f : Laurent R L) : d.S R (d.D R f) = X R (-d.root) * d.D R f := by
  have h := congrArg (d.S R) (d.fundamental f)
  rw [map_mul, map_sub, S_S, den, map_sub, map_one, S_X, map_neg, reflect_root, neg_neg] at h
  have hi : X R (-d.root) * X R d.root = 1 := by rw [X_mul, neg_add_cancel, X_zero]
  apply d.cancel_den
  rw [mul_left_comm (d.den R) (X R _), fundamental, den]
  linear_combination -X R (-d.root) * h - d.S R (d.D R f) * hi

theorem D_D (f : Laurent R L) : d.D R (d.D R f) = d.D R f := by
  apply d.cancel_den
  rw [fundamental, S_D, den, sub_mul, one_mul]

def T (q : R) : Module.End R (Laurent R L) :=
  q • (d.S R).toLinearMap + (q - 1) • d.D R

theorem T_apply (q : R) (f : Laurent R L) :
    d.T q f = q • d.S R f + (q - 1) • d.D R f := rfl

theorem quadratic (q : R) (f : Laurent R L) :
    d.T q (d.T q f) = (q - 1) • d.T q f + q • f := by
  simp only [T_apply, map_add, map_smul, D_S, D_D, S_S, S_D]
  simp only [Algebra.smul_def, map_sub, map_one]
  have h := d.fundamental f
  rw [den] at h
  linear_combination -(algebraMap R (Laurent R L) q) *
    (algebraMap R (Laurent R L) q - 1) * h

theorem quadratic_end (q : R) :
    d.T q ^ 2 = (q - 1) • d.T q + q • (1 : Module.End R (Laurent R L)) := by
  rw [pow_two]
  apply LinearMap.ext
  exact d.quadratic q

theorem bernstein (q : R) (g f : Laurent R L) :
    d.T q (g * f) - d.S R g * d.T q f = (q - 1) • (d.D R g * f) := by
  rw [T_apply, map_mul, leibniz, T_apply]
  simp only [Algebra.smul_def]
  ring

theorem commutation (q : R) (x : L) (f : Laurent R L) :
    d.T q (X R x * f) - X R (d.reflect x) * d.T q f =
      (q - 1) • (d.string R x * f) := by
  simpa only [S_X, D_X] using d.bernstein q (X R x) f

end Datum
end LFInfra.IwahoriSatake.Bernstein
