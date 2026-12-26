import Conjectures.ArxivProblems.JudiciousUniform.Arm

/-!
The weighted geometric mean puts the conditions on one common scale.
-/

noncomputable section
namespace UniformPartition
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V]

structure Weights (B : Finset V) (w : V → ℝ) : Prop where
  nn : ∀ i ∈ B, 0 ≤ w i
  total : ∑ i ∈ B, w i = 1

variable {B S : Finset V} {w : V → ℝ} {F : V → Finset V → Prop}

omit [DecidableEq V] in
lemma Weights.ub (hw : Weights B w) (i : V) (hi : i ∈ B) : w i ≤ 1 :=
  (single_le_sum hw.nn hi).trans_eq hw.total

def pot (B : Finset V) (w : V → ℝ) (F : V → Finset V → Prop) (S : Finset V) : ℝ :=
  ∏ i ∈ B, arm (w i) (wait (F i) S) ^ (w i)

def reveal (F : V → Finset V → Prop) (x i : V) := give (F i) x

lemma pot_nn (hw : Weights B w) (F : V → Finset V → Prop) (S : Finset V) :
    0 ≤ pot B w F S :=
  prod_nonneg fun i hi => Real.rpow_nonneg
    (arm_nn (hw.nn i hi) (bounds (F i) S).1 (bounds (F i) S).2) _

lemma pot_done (w : V → ℝ) (S : Finset V) (up : ∀ i ∈ B, Up (F i))
    (done : ∀ i ∈ B, F i ∅) : pot B w F S = 1 := by
  apply prod_eq_one
  intro i hi
  rw [wait_zero (up i hi) (done i hi),arm_start,Real.one_rpow]

lemma pot_step (hw : Weights B w) (up : ∀ i ∈ B, Up (F i)) {x : V} (hx : x ∈ S) :
    pot B w (reveal F x) (S.erase x) ≤ pot B w F S *
    (1 + ∑ i ∈ B, extra (wait (F i) S) (wait (give (F i) x) (S.erase x))) := by
  let q i := wait (F i) S
  let t i := wait (give (F i) x) (S.erase x)
  let R i := ratio (w i) (q i) (t i)
  have tl (i) : 0 ≤ t i := (bounds _ _).1
  have qu (i) : q i ≤ 1 := (bounds _ _).2
  have dec (i) (hi : i ∈ B) : t i ≤ q i := advance (up i hi) hx
  have nn (i) (hi : i ∈ B) : 0 ≤ R i := ratio_nn (hw.nn i hi) (dec i hi) (qu i)
  have ar (i) (hi : i ∈ B) : 0 ≤ arm (w i) (t i) :=
    arm_nn (hw.nn i hi) (tl i) ((dec i hi).trans (qu i))
  calc
    _ ≤ ∏ i ∈ B, (arm (w i) (q i) * R i) ^ w i := by
      apply prod_le_prod₀
      · intro i hi
        exact Real.rpow_nonneg (ar i hi) _
      intro i hi
      exact Real.rpow_le_rpow (ar i hi) (arm_le (hw.nn i hi) (hw.ub i hi)
        (tl i) (dec i hi) (qu i) (stays (up i hi) hx)) (hw.nn i hi)
    _ = pot B w F S * ∏ i ∈ B, R i ^ w i := by
      rw [pot,←prod_mul_distrib]
      apply prod_congr rfl
      intro i hi
      exact Real.mul_rpow (arm_nn (hw.nn i hi) (bounds _ _).1 (qu i)) (nn i hi)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pot_nn hw F S)
      refine (Real.geom_mean_le_arith_mean_weighted B w R hw.nn hw.total nn).trans ?_
      have v := sum_le_sum (s:=B) fun i hi => pay (w:=w i) (dec i hi) (qu i)
      rw [sum_add_distrib,hw.total] at v
      exact v

lemma extra_sum {G : Finset V → Prop} (u : Up G) (S : Finset V) :
    ∑ x ∈ S, extra (wait G S) (wait (give G x) (S.erase x)) ≤ loss (G ∅) := by
  unfold extra
  rw [←sum_div,budget]
  by_cases h : G ∅
  · simp [wait_zero u h,loss,h]
  rw [show loss (G ∅) = 1 by simp [loss,h]]
  by_cases e : 1-wait G S = 0
  · simp [e]
  exact (div_self e).le

lemma outside (S : Finset V) (hw : Weights B w) (up : ∀ i ∈ B, Up (F i)) :
    ∑ x ∈ S, pot B w (reveal F x) (S.erase x) ≤
      pot B w F S * (S.card + ∑ i ∈ B, loss (F i ∅)) := by
  refine (sum_le_sum (s:=S) fun _ hx => pot_step hw up hx).trans ?_
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_comm]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (sum_le_sum fun i hi => extra_sum (up i hi) S) _) (pot_nn hw F S)

end UniformPartition
