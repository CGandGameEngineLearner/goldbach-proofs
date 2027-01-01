import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockBase
noncomputable section
namespace FTOD.FixedClock.FinishCost
open Finset Filter
open scoped Classical Topology

variable {l D : ℕ} {β t ε d r q : ℝ}

lemma tangent {B Y W C : ℝ} (hl : Real.exp (-B) ≤ W) (hh : W ≤ Real.exp B)
    (hc : 2*B ≤ r*C) :
    r * (W * (Y - 2*C)) ≤
      Real.exp (-B-r*C) * Real.exp (r*Y) - Real.exp (-B) := by
  have hw := (Real.exp_pos _).trans_le hl
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r*(Y-2*C))) hw.le
  have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_pos (r*(Y-2*C))).le
  rw [← Real.exp_add] at hh'
  rw [← Real.exp_add]
  have he : Real.exp (B+r*(Y-2*C)) ≤ Real.exp (-B-r*C + r*Y) :=
    Real.exp_le_exp.mpr (by linarith only [hc])
  linarith only [ht,hl,hh',he]

lemma back {X C B : ℝ} (q : ℝ) :
    Real.exp (q*X) - Real.exp (q*B) ≤
    (q * Real.exp (-(q*C))) * (Real.exp (q*(X+C)) * (X-B)) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (q*B-q*X)) (Real.exp_pos (q*X)).le
  rw [← Real.exp_add,add_sub_cancel] at h
  rw [mul_assoc q,← mul_assoc (Real.exp _),← Real.exp_add,
    show -(q*C)+q*(X+C)=q*X by ring]
  linarith only [h]

end FTOD.FixedClock.FinishCost
