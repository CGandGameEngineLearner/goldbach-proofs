
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.SteinbergSp4
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.TypeC


/-! # The C2 Weyl and torus actions on the integral root subgroups

Here the exponents are the pairings from the integral root datum.
The Weyl representative at one permutes the root subgroups with signs
determined by the elementary matrices.
-/

namespace LFInfra.RootTits.C2

open Matrix

variable {R : Type*} [CommRing R]

/-- Tabulate the pairing of `b` with the coroot of `a` for matrix reduction. -/
def exponent (a b : C2) : ℤ :=
  match a with
  | .sub => match b with
    | .sub | .longOne | .negLongTwo => 2
    | .negSub | .negLongOne | .longTwo => -2
    | .add | .negAdd => 0
  | .negSub => match b with
    | .sub | .longOne | .negLongTwo => -2
    | .negSub | .negLongOne | .longTwo => 2
    | .add | .negAdd => 0
  | .add => match b with
    | .sub | .negSub => 0
    | .add | .longOne | .longTwo => 2
    | .negAdd | .negLongOne | .negLongTwo => -2
  | .negAdd => match b with
    | .sub | .negSub => 0
    | .add | .longOne | .longTwo => -2
    | .negAdd | .negLongOne | .negLongTwo => 2
  | .longOne => match b with
    | .sub | .add => 1
    | .negSub | .negAdd => -1
    | .longOne => 2
    | .negLongOne => -2
    | .longTwo | .negLongTwo => 0
  | .negLongOne => match b with
    | .sub | .add => -1
    | .negSub | .negAdd => 1
    | .longOne => -2
    | .negLongOne => 2
    | .longTwo | .negLongTwo => 0
  | .longTwo => match b with
    | .sub | .negAdd => -1
    | .negSub | .add => 1
    | .longOne | .negLongOne => 0
    | .longTwo => 2
    | .negLongTwo => -2
  | .negLongTwo => match b with
    | .sub | .negAdd => 1
    | .negSub | .add => -1
    | .longOne | .negLongOne => 0
    | .longTwo => -2
    | .negLongTwo => 2

set_option maxHeartbeats 2000000 in
theorem exponent_eq (a b : C2) : exponent a b = sp4.datum.pairing b a := by
  cases a <;> cases b <;> decide

theorem h_inv (a : C2) (u : Rˣ) : (h a u)⁻¹ = h a u⁻¹ :=
  (map_inv (coroot a) u).symm

set_option maxHeartbeats 4000000 in
theorem h_conjugation (a b : C2) (u : Rˣ) (t : R) :
    h a u * x b t * (h a u)⁻¹ = x b (↑(u ^ (sp4.datum.pairing b a)) * t) := by
  rw [← exponent_eq, h_inv]
  apply Subtype.ext
  cases a <;> cases b <;>
    simp only [val_mul, x_val, mat, h_block, rankOne, exponent, four_mul, zpow_neg, zpow_ofNat,
      pow_one, pow_two, DivisionMonoid.mul_inv_rev, inv_inv, Units.val_mul, pow_zero, Units.val_one,
      one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, Units.inv_mul, Units.mul_inv, neg_zero, mul_neg, neg_mul]
  all_goals simp only [mul_comm (u : R) t, mul_comm (↑(u⁻¹) : R) t,
    Units.mul_inv_cancel_right, Units.inv_mul_cancel_right]
  all_goals congr 1 <;> ring

/-- The sign on the parameter for the chosen Weyl lifts at one. -/
def signed (a b : C2) (t : R) : R :=
  match a with
  | .sub => match b with
    | .sub | .negSub | .add | .negAdd => -t
    | .longOne | .negLongOne | .longTwo | .negLongTwo => t
  | .negSub => match b with
    | .sub | .negSub | .add | .negAdd => -t
    | .longOne | .negLongOne | .longTwo | .negLongTwo => t
  | .add => match b with
    | .sub | .negSub | .add | .negAdd | .longOne | .negLongOne | .longTwo | .negLongTwo => -t
  | .negAdd => match b with
    | .sub | .negSub | .add | .negAdd | .longOne | .negLongOne | .longTwo | .negLongTwo => -t
  | .longOne => match b with
    | .sub | .negSub | .longOne | .negLongOne => -t
    | .add | .negAdd | .longTwo | .negLongTwo => t
  | .negLongOne => match b with
    | .sub | .negSub | .longTwo | .negLongTwo => t
    | .add | .negAdd | .longOne | .negLongOne => -t
  | .longTwo => match b with
    | .sub | .negSub | .longTwo | .negLongTwo => -t
    | .add | .negAdd | .longOne | .negLongOne => t
  | .negLongTwo => match b with
    | .sub | .negSub | .longOne | .negLongOne => t
    | .add | .negAdd | .longTwo | .negLongTwo => -t

set_option maxHeartbeats 3000000 in
theorem w_one_conjugation (a b : C2) (t : R) :
    w a 1 * x b t * (w a 1)⁻¹ = x (reflect a b) (signed a b t) := by
  rw [w_inv]
  apply Subtype.ext
  cases a <;> cases b <;>
    simp only [val_mul, x_val, mat, w_val, rankOne, signed, reflect, four_mul, inv_one, Units.val_one,
      Units.val_neg, inv_neg, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, neg_mul,
      mul_neg, neg_zero, neg_neg]

theorem w_conjugation (a b : C2) (u : Rˣ) (t : R) :
    w a u * x b t * (w a u)⁻¹ =
      x (reflect a b) (↑(u ^ (sp4.datum.pairing (reflect a b) a)) * signed a b t) := by
  have hw : h a u * w a 1 = w a u := by rw [h, ← w_inv, inv_mul_cancel_right]
  rw [← hw, DivisionMonoid.mul_inv_rev, ← mul_assoc (_ * _ * _), mul_assoc (h a u) (w a 1),
    mul_assoc (h a u) (w a 1 * x b t), w_one_conjugation, h_conjugation]

end LFInfra.RootTits.C2
