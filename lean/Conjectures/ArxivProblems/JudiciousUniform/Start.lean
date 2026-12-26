import Conjectures.ArxivProblems.JudiciousUniform.Choice
import Conjectures.ArxivProblems.JudiciousUniform.Product

/-!
Initial weights. The tangent bound at 1/r is sharp for equal positive
weights and total waiting time one.
-/

noncomputable section
namespace UniformPartition
open Finset
open scoped Classical

variable {w q r : ℝ}

lemma initial_arm (hw : 0 ≤ w) (h : w ≤ q) (hu : q ≤ 1) :
    w * arm w q ≤ w*(1-w)/(2-w) := by
  rcases hw.eq_or_lt with e|hw
  · simp [←e]
  have hq : 0 < q := hw.trans_le h
  have n : 0 ≤ 1-q := sub_nonneg.mpr hu
  have p : 0 < w*(1-q)+q := by positivity
  have p' : 0 < 2-w := by linarith
  rw [arm,ite_eq_right hw.ne',←mul_div_assoc,div_le_div_iff₀ p p']
  linarith only [mul_nonneg hw.le (sub_nonneg.mpr h)]

lemma tangent (hw : w ≤ 1) (hr : 1 ≤ r) :
    w*(1-w)/(2-w) ≤ (1-2*r^2/(2*r-1)^2)*w + 1/(2*r-1)^2 := by
  have a : 0 < 2*r-1 := by linarith
  have b : 0 < 2-w := by linarith
  field_simp
  linarith only [sq_nonneg (r*w-1)]

variable {V : Type} [DecidableEq V] {B S : Finset V} {F : V → Finset V → Prop}

def weight (B S : Finset V) (F : V → Finset V → Prop) (i : V) : ℝ :=
  wait (F i) S / ∑ j ∈ B, wait (F j) S

lemma weights (h : ¬Pick F B S) : Weights B (weight B S F) := by
  have p : 0 < ∑ i ∈ B, wait (F i) S := zero_lt_one.trans_le (no_pick h)
  refine ⟨fun i _ => div_nonneg (bounds _ _).1 p.le,?_⟩
  unfold weight
  rw [←sum_div,div_self p.ne']

lemma start (h : ¬Pick F B S) (hr : 1 ≤ r) (hb : (B.card:ℝ) = r) :
    pot B (weight B S F) F S ≤ 1 - r/(2*r-1) := by
  let w := weight B S F
  have hw : Weights B w := weights h
  let a i := arm (w i) (wait (F i) S)
  have nn (i) (hi : i ∈ B) : 0 ≤ a i :=
    arm_nn (hw.nn i hi) (bounds _ _).1 (bounds _ _).2
  have est (i) (hi : i ∈ B) :
      w i * a i ≤ (1-2*r^2/(2*r-1)^2) * w i + 1/(2*r-1)^2 := by
    have t : w i ≤ wait (F i) S :=
      div_le_self (bounds _ _).1 (no_pick h)
    exact (initial_arm (hw.nn i hi) t (bounds _ _).2).trans (tangent (hw.ub i hi) hr)
  refine (Real.geom_mean_le_arith_mean_weighted B w a hw.nn hw.total nn).trans
    ((sum_le_sum est).trans ?_)
  rw [sum_add_distrib,←mul_sum,hw.total,sum_const,nsmul_eq_mul,hb]
  have p : 0 < 2*r-1 := by linarith
  exact le_of_eq (by field_simp; ring)

end UniformPartition

