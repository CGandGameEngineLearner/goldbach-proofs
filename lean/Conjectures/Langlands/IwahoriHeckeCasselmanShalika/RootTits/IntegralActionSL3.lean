
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.SteinbergSL3
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.TypeA


/-! # The A2 Weyl and torus actions on the integral root subgroups

Here the exponents are the pairings from the integral root datum.
The Weyl representative at one permutes the root subgroups with signs
determined by the elementary matrices.
-/

namespace LFInfra.RootTits.A2

open Matrix

variable {R : Type*} [CommRing R]

/-- The permutation on the six elementary subgroups induced by the reflection. -/
def reflect (a b : A2) : A2 :=
  match a with
  | .r12 | .r21 => match b with
    | .r12 => .r21
    | .r21 => .r12
    | .r13 => .r23
    | .r31 => .r32
    | .r23 => .r13
    | .r32 => .r31
  | .r13 | .r31 => match b with
    | .r12 => .r32
    | .r21 => .r23
    | .r13 => .r31
    | .r31 => .r13
    | .r23 => .r21
    | .r32 => .r12
  | .r23 | .r32 => match b with
    | .r12 => .r13
    | .r21 => .r31
    | .r13 => .r12
    | .r31 => .r21
    | .r23 => .r32
    | .r32 => .r23

theorem index_reflect (a b : A2) :
    index (reflect a b) = (sl 3).datum.reflectionPerm (index a) (index b) := by
  cases a <;> cases b <;> rfl

/-- Tabulate the pairing of `b` with the coroot of `a` for matrix reduction. -/
def exponent (a b : A2) : ℤ :=
  match a with
  | .r12 => match b with
    | .r12 => 2
    | .r21 => -2
    | .r13 | .r32 => 1
    | .r31 | .r23 => -1
  | .r21 => match b with
    | .r12 => -2
    | .r21 => 2
    | .r13 | .r32 => -1
    | .r31 | .r23 => 1
  | .r13 => match b with
    | .r12 | .r23 => 1
    | .r21 | .r32 => -1
    | .r13 => 2
    | .r31 => -2
  | .r31 => match b with
    | .r12 | .r23 => -1
    | .r21 | .r32 => 1
    | .r13 => -2
    | .r31 => 2
  | .r23 => match b with
    | .r12 | .r31 => -1
    | .r21 | .r13 => 1
    | .r23 => 2
    | .r32 => -2
  | .r32 => match b with
    | .r12 | .r31 => 1
    | .r21 | .r13 => -1
    | .r23 => -2
    | .r32 => 2

set_option maxHeartbeats 2000000 in
theorem exponent_eq (a b : A2) : exponent a b = (sl 3).datum.pairing (index b) (index a) := by
  cases a <;> cases b <;> decide

theorem h_inv (a : A2) (u : Rˣ) : (h a u)⁻¹ = h a u⁻¹ :=
  (map_inv (coroot a) u).symm

set_option maxHeartbeats 4000000 in
theorem h_conjugation (a b : A2) (u : Rˣ) (t : R) :
    h a u * x b t * (h a u)⁻¹ = x b (↑(u ^ ((sl 3).datum.pairing (index b) (index a))) * t) := by
  rw [← exponent_eq, h_inv]
  apply Subtype.ext
  cases a <;> cases b <;>
    simp only [val_mul, x_val, mat, h_block, rankOne, exponent, mul_fin_three, zpow_neg, zpow_ofNat,
      pow_one, pow_two, DivisionMonoid.mul_inv_rev, inv_inv, Units.val_mul,
      one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, Units.inv_mul, Units.mul_inv]
  all_goals simp only [mul_comm, mul_left_comm]

/-- The sign on the parameter for the chosen Weyl lifts at one. -/
def signed (a b : A2) (t : R) : R :=
  match a with
  | .r12 => match b with
    | .r12 | .r21 | .r13 | .r31 => -t
    | .r23 | .r32 => t
  | .r21 => match b with
    | .r12 | .r21 | .r23 | .r32 => -t
    | .r13 | .r31 => t
  | .r13 => match b with
    | .r12 | .r21 | .r13 | .r31 => -t
    | .r23 | .r32 => t
  | .r31 => match b with
    | .r12 | .r21 => t
    | .r13 | .r31 | .r23 | .r32 => -t
  | .r23 => match b with
    | .r12 | .r21 | .r23 | .r32 => -t
    | .r13 | .r31 => t
  | .r32 => match b with
    | .r12 | .r21 => t
    | .r13 | .r31 | .r23 | .r32 => -t

set_option maxHeartbeats 3000000 in
theorem w_one_conjugation (a b : A2) (t : R) :
    w a 1 * x b t * (w a 1)⁻¹ = x (reflect a b) (signed a b t) := by
  rw [w_inv]
  apply Subtype.ext
  cases a <;> cases b <;>
    simp only [val_mul, x_val, mat, w_val, rankOne, signed, reflect, mul_fin_three, inv_one, Units.val_one,
      Units.val_neg, inv_neg, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, neg_mul,
      mul_neg, neg_zero, neg_neg]

theorem w_conjugation (a b : A2) (u : Rˣ) (t : R) :
    w a u * x b t * (w a u)⁻¹ =
      x (reflect a b) (↑(u ^ ((sl 3).datum.pairing (index (reflect a b)) (index a))) * signed a b t) := by
  have hw : h a u * w a 1 = w a u := by rw [h, ← w_inv, inv_mul_cancel_right]
  rw [← hw, DivisionMonoid.mul_inv_rev, ← mul_assoc (_ * _ * _), mul_assoc (h a u) (w a 1),
    mul_assoc (h a u) (w a 1 * x b t), w_one_conjugation, h_conjugation]

end LFInfra.RootTits.A2
