
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.SatakeIC.IncidenceBar
import Mathlib.Algebra.Ring.GeomSum


/-! The filtration by interval length, shared by inversion and both IC recursions. -/
noncomputable section
namespace LFInfra.SatakeIC

open Finset IncidenceAlgebra

variable {P : Type*} [PartialOrder P] (w : Grading P)

/-- Agreement on intervals of length strictly less than n. -/
def Agree (n : ℕ) (f g : Table P) : Prop :=
  ∀ x y, x ≤ y → w.rank x y < n → f x y = g x y

inductive Side where
  | right
  | left

variable [LocallyFiniteOrder P]

/-- The side refers to the position of the unknown f. -/
def act (s : Side) (a f : Table P) : Table P :=
  match s with
  | .right => a * f
  | .left => f * a

variable {w} {a f g : Table P} {n : ℕ}

theorem Agree.advance (h : Agree w n f g) (s : Side) (ha : ∀ x, a x x = 0) :
    Agree w (n + 1) (act s a f) (act s a g) := by
  intro x y _ hr
  cases s <;> simp only [act, convolution] <;> refine sum_congr rfl fun z hz => ?_
  · obtain ⟨l, r⟩ := mem_Icc.mp hz
    rcases l.eq_or_lt with rfl | l
    · rw [ha, zero_mul, zero_mul]
    have := w.split l.le r
    have := w.rank_pos l
    rw [h z y r (by omega)]
  · obtain ⟨l, r⟩ := mem_Icc.mp hz
    rcases r.eq_or_lt with rfl | r
    · rw [ha, mul_zero, mul_zero]
    have := w.split l r.le
    have := w.rank_pos r
    rw [h x z l (by omega)]

theorem Bounded.act (s : Side) (ha : Bounded w a) (hf : Bounded w f) :
    Bounded w (act s a f) := by
  cases s
  · exact ha.mul hf
  · exact hf.mul ha

theorem act_zero (s : Side) (a : Table P) : act s a 0 = 0 := by
  cases s <;> simp [act]

variable [DecidableEq P]

theorem act_sub_one (s : Side) (a f : Table P) :
    act s (a - 1) f = act s a f - f := by
  cases s <;> simp [act, sub_mul, mul_sub]

omit [LocallyFiniteOrder P] in
theorem Unitriangular.off (ha : Unitriangular a) (x : P) : (a - 1) x x = 0 := by
  rw [IncidenceAlgebra.sub_apply, ha x, IncidenceAlgebra.one_apply, ite_eq_left rfl, sub_self]

variable [Fintype P] (w)

def Grading.depth : ℕ := univ.sup w.ρ + 1

omit [LocallyFiniteOrder P] [DecidableEq P] in
theorem Grading.lt_depth (x y : P) : w.rank x y < w.depth :=
  Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (Finset.le_sup (f := w.ρ) (mem_univ y)))

variable {w}

omit [LocallyFiniteOrder P] [DecidableEq P] in
theorem Agree.eq (h : Agree w w.depth f g) : f = g :=
  IncidenceAlgebra.ext fun x y l => h x y l (w.lt_depth x y)

variable (w)

/-- Finite geometric series, including the constant term. -/
def unitInv (a : Table P) : Table P := ∑ i ∈ range w.depth, (1 - a) ^ i

theorem Unitriangular.nilpotent (ha : Unitriangular a) : (1 - a) ^ w.depth = 0 := by
  suffices ∀ n, Agree w n ((1 - a) ^ n) 0 from (this _).eq
  intro n
  induction n with
  | zero => exact fun _ _ _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    have H := ih.advance .right (a := 1 - a) (by
      intro x
      rw [IncidenceAlgebra.sub_apply, ha x, IncidenceAlgebra.one_apply, ite_eq_left rfl, sub_self])
    rwa [act_zero, act, ← pow_succ'] at H

theorem unitInv_mul (ha : Unitriangular a) : unitInv w a * a = 1 := by
  simpa only [unitInv, sub_sub_cancel, ha.nilpotent w, sub_zero] using
    geom_sum_mul_neg (1 - a) w.depth

theorem mul_unitInv (ha : Unitriangular a) : a * unitInv w a = 1 := by
  simpa only [unitInv, sub_sub_cancel, ha.nilpotent w, sub_zero] using
    mul_neg_geom_sum (1 - a) w.depth

variable {w}

theorem Bounded.unitInv (ha : Bounded w a) : Bounded w (unitInv w a) := by
  unfold LFInfra.SatakeIC.unitInv
  generalize w.depth = n
  induction n with
  | zero => intro x y _; simp [IncidenceAlgebra.zero_apply]
  | succ n ih =>
    rw [geom_sum_succ]
    exact (((bounded_one w).sub ha).mul ih).add (bounded_one w)

variable (w)

theorem Unitriangular.unitInv (ha : Unitriangular a) : Unitriangular (unitInv w a) := by
  intro x
  have h := congrArg (fun f : Table P => f x x) (mul_unitInv w ha)
  simpa [ha x] using h

end LFInfra.SatakeIC
