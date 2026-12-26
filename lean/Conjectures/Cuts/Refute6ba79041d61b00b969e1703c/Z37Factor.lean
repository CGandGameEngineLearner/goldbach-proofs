import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z36Scalar

section PartFactor
noncomputable section
namespace Shape
open PowerSeries
open scoped Classical
variable {m n : ℕ} {q : ℝ}

structure Placed (m n : ℕ) : Prop where
  size : 10^34 ≤ (m:ℝ)
  left : (m:ℝ) ≤ Real.log n
  right : Real.log n ≤ top m

lemma Placed.nz (h : Placed m n) : m ≠ 0 := big_ne h.size
lemma Placed.start (h : Placed m n) : 10 ≤ n := start_num (by linarith [h.left,h.size])
lemma Placed.small (h : Placed m n) : radius m ≤ 1/24 := radius_small h.size
lemma Placed.unit (h : Placed m n) : Limited thetaA (radius m) (unitMon m n) :=
  Limited.unit h.left h.right
lemma Placed.line (h : Placed m n) (x : ℝ) : Limited thetaA (radius m * |x|) (lineP m n x) :=
  Limited.line h.left h.right x

def bit (b : Bool) : ℝ := if b then 1 else 0
lemma bit_nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]
lemma bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> simp [bit]

def euler (m n : ℕ) : PS := if n.Prime then 1 - unitMon m n else invP (-unitMon m n)
def takeP (m n : ℕ) (b : Bool) : PS := if b then euler m n else 1
def leadP (m n : ℕ) (q : ℝ) := lineP m n (direction n * q)
def cenP (m n : ℕ) (q : ℝ) (b : Bool) := lineP m n (direction n * (bit b-q))
def rising (n : ℕ) (b : Bool) := if n.Prime then (0:ℝ) else bit b
def secondP (m n : ℕ) (b : Bool) := scalar (rising n b) * (unitMon m n)^2
def lateP (m n : ℕ) (b : Bool) := scalar (rising n b) * higher (unitMon m n)
def lossP (m n : ℕ) (q : ℝ) (b : Bool) := mismatch (cenP m n q b) (leadP m n q) + lateP m n b

lemma Placed.cen_zero (h : Placed m n) (q : ℝ) (b : Bool) :
    constantCoeff (cenP m n q b) = 0 := clear_line h.nz _ _
lemma Placed.lead_zero (h : Placed m n) (q : ℝ) :
    constantCoeff (leadP m n q) = 0 := clear_line h.nz _ _
lemma Placed.late_zero (h : Placed m n) (b : Bool) :
    constantCoeff (lateP m n b) = 0 := by
  rw [lateP,map_mul,higher_clear (clear_unit h.nz _),mul_zero]
lemma Placed.second_zero (h : Placed m n) (b : Bool) :
    constantCoeff (secondP m n b) = 0 := by
  simp [secondP,clear_unit h.nz]
lemma Placed.loss_zero (h : Placed m n) (q : ℝ) (b : Bool) :
    constantCoeff (lossP m n q b) = 0 := by
  rw [lossP,map_add,mismatch_clear _ (h.lead_zero q),h.late_zero,add_zero]

lemma Placed.true_id (h : Placed m n) (b : Bool) :
    (1+leadP m n (bit b))*ex (secondP m n b)*ex (lateP m n b) = takeP m n b := by
  by_cases hp : n.Prime
  · cases b <;> simp [leadP,lineP_eq,direction,secondP,lateP,rising,hp,bit,
      scalar_neg,takeP,euler,sub_eq_add_neg]
  cases b
  · simp [leadP,lineP_eq,direction,secondP,lateP,rising,hp,bit,takeP]
  · simpa [leadP,lineP_eq,direction,secondP,lateP,rising,hp,bit,takeP,euler] using
      higher_id (clear_unit h.nz n)

lemma Placed.take_eq (h : Placed m n) (q : ℝ) (b : Bool) :
    takeP m n b = ((1+cenP m n q b)*ex (leadP m n q)*ex (secondP m n b))*ex (lossP m n q b) := by
  have he : cenP m n q b + leadP m n q = leadP m n (bit b) := by
    rw [cenP,leadP,leadP,lineP_eq,lineP_eq,lineP_eq,←add_mul,←scalar_add,
      ←mul_add,sub_add_cancel]
  rw [←h.true_id b,lossP,ex_add (mismatch_clear _ (h.lead_zero q)) (h.late_zero b)]
  have hu := mismatch_id (h.cen_zero q b) (h.lead_zero q)
  rw [add_assoc,he] at hu
  rw [←hu];ring

lemma Placed.lead_norm (h : Placed m n) (hq : 0 ≤ q) :
    Limited thetaA (radius m * q) (leadP m n q) := by
  simpa [leadP,abs_mul,direction_abs,abs_of_nonneg hq] using h.line (direction n * q)
lemma Placed.cen_norm (h : Placed m n) (q : ℝ) (b : Bool) :
    Limited thetaA (radius m * |bit b-q|) (cenP m n q b) := by
  simpa only [cenP,abs_mul,direction_abs,one_mul] using h.line (direction n * (bit b-q))
lemma Placed.late_norm (h : Placed m n) (b : Bool) :
    Limited thetaA (bit b * (2*radius m^4)) (lateP m n b) := by
  have he : |rising n b| ≤ bit b := by
    unfold rising;split
    · rw [abs_zero];exact bit_nonneg b
    exact (abs_of_nonneg (bit_nonneg b)).le
  exact ((Limited.scalar thetaA _).mono he).mul (higher_norm (clear_unit h.nz n)
    h.unit (by linarith [h.small]))
end Shape
end
end PartFactor

section PartTicket
noncomputable section
namespace Shape
open PowerSeries
open scoped Classical
variable {m n : ℕ} {q : ℝ}

def deltaP (m n : ℕ) : PS :=
  if n.Prime then -unitMon m n else unitMon m n * invP (-unitMon m n)
def biasP (m n : ℕ) (q : ℝ) : PS := scalar q * deltaP m n
def tintP (m n : ℕ) (q : ℝ) : PS := lg (biasP m n q) - leadP m n q
def drawP (m n : ℕ) (q : ℝ) : PS := deltaP m n * invP (biasP m n q)

lemma inv_shift {P : PS} (h : constantCoeff P = 0) :
    1 + P*invP (-P) = invP (-P) := by
  have hh := invP_cancel (show constantCoeff (-P) = 0 by simp [h])
  linear_combination -hh

namespace Placed
lemma zero_delta (h : Placed m n) : constantCoeff (deltaP m n) = 0 := by
  rw [deltaP];split <;> simp [clear_unit h.nz]
lemma zero_bias (h : Placed m n) (q : ℝ) : constantCoeff (biasP m n q) = 0 := by
  rw [biasP,map_mul,h.zero_delta,mul_zero]
lemma zero_tint (h : Placed m n) (q : ℝ) : constantCoeff (tintP m n q) = 0 := by
  rw [tintP,map_sub,lg_const (h.zero_bias q),h.lead_zero,sub_zero]
lemma zero_draw (h : Placed m n) (q : ℝ) : constantCoeff (drawP m n q) = 0 := by
  rw [drawP,map_mul,h.zero_delta,zero_mul]

lemma delta_eq (h : Placed m n) (b : Bool) :
    takeP m n b = 1 + scalar (bit b) * deltaP m n := by
  cases b
  · simp [bit,takeP]
  rw [takeP,bit,ite_eq_left rfl,ite_eq_left rfl,scalar_one,one_mul,euler,deltaP]
  split
  · rw [sub_eq_add_neg]
  exact (inv_shift (clear_unit h.nz n)).symm

lemma tint_eq (h : Placed m n) (q : ℝ) :
    ex (leadP m n q)*ex (tintP m n q) = 1+biasP m n q := by
  rw [tintP,exp_minus (h.lead_zero q) (lg_const (h.zero_bias q)),ex_log (h.zero_bias q)]

theorem ticket_eq (h : Placed m n) (q : ℝ) (b : Bool) :
    takeP m n b = (ex (leadP m n q)*ex (tintP m n q)) *
      (1 + scalar (bit b - q)*drawP m n q) := by
  have he : (1+biasP m n q)*drawP m n q = deltaP m n := by
    rw [drawP,mul_left_comm,invP_cancel (h.zero_bias q),mul_one]
  rw [h.delta_eq b,h.tint_eq q,mul_add,mul_one,mul_left_comm (1+biasP m n q),he,
    scalar_sub,biasP]
  ring

lemma delta_norm (h : Placed m n) : Limited thetaA (3*radius m) (deltaP m n) := by
  rw [deltaP];split
  · exact h.unit.neg.mono (by linarith [radius_pos m])
  exact (h.unit.mul (h.unit.neg.inverse (by rw [map_neg,clear_unit h.nz,neg_zero])
    (by linarith [h.small]))).mono (le_of_eq (mul_comm ..))

lemma bias_norm (h : Placed m n) (hq : 0 ≤ q) :
    Limited thetaA (3*radius m*q) (biasP m n q) :=
  ((Limited.scalar thetaA q).mul h.delta_norm).mono (by rw [abs_of_nonneg hq,mul_comm])

lemma bias_small (h : Placed m n) (hq : q ≤ 1) : 3*radius m*q ≤ 1/2 :=
  (mul_le_of_le_one_right (by have := radius_pos m;positivity) hq).trans (by linarith [h.small])

lemma draw_norm (h : Placed m n) (hq : 0 ≤ q ∧ q ≤ 1) :
    Limited thetaA (9*radius m) (drawP m n q) :=
  (h.delta_norm.mul ((h.bias_norm hq.1).inverse (h.zero_bias q) (h.bias_small hq.2))).mono
    (le_of_eq (by ring))

lemma delta_error (h : Placed m n) :
    Limited thetaA (3*radius m^2) (deltaP m n - scalar (direction n)*unitMon m n) := by
  have hp := radius_pos m
  rw [deltaP,direction];split
  · rw [scalar_neg,scalar_one,neg_one_mul,sub_self]
    exact (Limited.zero _).mono (by positivity)
  rw [scalar_one,one_mul]
  have he : unitMon m n * invP (-unitMon m n) - unitMon m n =
      unitMon m n * (unitMon m n * invP (-unitMon m n)) := by
    linear_combination -(unitMon m n) * (inv_shift (clear_unit h.nz n))
  rw [he]
  exact (h.unit.mul (h.unit.mul (h.unit.neg.inverse
    (by rw [map_neg,clear_unit h.nz,neg_zero]) (by linarith [h.small])))).mono (le_of_eq (by ring))

lemma tint_norm (h : Placed m n) (hq : 0 ≤ q ∧ q ≤ 1) :
    Limited thetaA (21 * radius m^2 * q) (tintP m n q) := by
  have he : tintP m n q = (lg (biasP m n q) - biasP m n q) +
      scalar q * (deltaP m n - scalar (direction n)*unitMon m n) := by
    rw [tintP,leadP,lineP_eq,scalar_mul,biasP];ring
  rw [he]
  have hx := (h.bias_norm hq.1).logdiff (h.zero_bias q) (h.bias_small hq.2)
  apply (hx.add ((Limited.scalar thetaA q).mul h.delta_error)).mono
  rw [abs_of_nonneg hq.1]
  linarith only [mul_le_mul_of_nonneg_left (sq_le hq.1 hq.2) (sq_nonneg (radius m))]
end Placed
end Shape
end
end PartTicket
