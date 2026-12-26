import Conjectures.TriangleLogSaving.Ra01.Board

namespace RAOne.LB
noncomputable section
open Finset Table
variable {k m s : ℕ} (u : Ports k s ≃ Fin m) (E : Fin k → Fin m → Bool)

lemma imbalance_sq (Q : Fin m → Fin m → ℝ) :
    (∑ i, imbalance Q i ^ 2) =
    (∑ j, ∑ l, dotCol Q j l) + ∑ j, (1-2*(∑ i, Q i j)) := by
  have hs : (∑ j, ∑ l, dotCol Q j l) = ∑ i, rowsum Q i ^ 2 := by
    have hj (j : Fin m) : ∑ l, dotCol Q j l = ∑ i, Q i j * rowsum Q i := by
      unfold dotCol
      rw [sum_comm]
      simp only [← mul_sum,rowsum]
    simp_rw [hj]
    rw [sum_comm]
    simp only [← sum_mul,rowsum,sq]
  rw [hs,sum_sub_distrib, ← mul_sum, sum_comm (f:=fun j i => Q i j), mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold imbalance rowsum
  ring

namespace Rule
variable (R : Rule ℝ k m s)

lemma variance_eq : (∑ i, imbalance (R.normalized u E) i ^ 2) =
    R.variance (colDeg E) (shared E) := by
  rw [imbalance_sq, variance]
  congr 1
  · refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    rw [← dot_eq u E R j l]
    simp only [dotCol, normalized, div_mul_div_comm, ← sum_div]
  · refine sum_congr rfl fun j _ => ?_
    simp only [normalized, ← sum_div, mass_eq,T]

def deviationCost (v r w : ℝ) := R.intercept v r + R.slope v r * w

lemma penalty_eq (v r w : ℝ) : penalty R.z (v-R.a) (w-1) r =
    (w-1)^2 / R.z + R.deviationCost v r w := by
  unfold penalty deviationCost intercept slope factor
  ring

lemma sum_blockCost (hm : 0 < m) :
    (∑ j, R.blockCost (colDeg E j)) = R.deviationCost (m*R.p) R.dummy
      (∑ j, R.p / R.mass (colDeg E j)) := by
  simp only [blockCost,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  rfl

def activeJ (i : Fin k) := R.centerJ (activeDeg E i) (∑ j, (bit (E i j):ℝ) / R.mass (colDeg E j))
def allJ := R.outsideJ (colDeg E) (shared E) + 2 * ∑ i, R.activeJ E i

lemma budget_eq (hm : 0 < m) :
    budget R.z R.a (R.scaled u E) (R.normalized u E) (R.adjust u E) = R.allJ E := by
  let cost i := R.deviationCost (rowsum (R.scaled u E) i) (R.adjust u E i)
    (rowsum (R.normalized u E) i)
  have h : (∑ i, cost i) = 2 * (∑ i, R.activeJ E i) + s * ∑ j, R.blockCost (colDeg E j) := by
    rw [sum_blockCost E R hm]
    refine sum_copy u _ _ _ ?_ ?_ ?_
    · intro i
      unfold cost
      rw [(scaled_deg u E R i).1]
      simp only [activeJ,centerJ,deviationCost,adjust,onRows,normalized,rowsum,left,scaled,
        Equiv.symm_apply_apply]
    · intro i
      unfold cost
      rw [(scaled_deg u E R i).2]
      simp only [activeJ,centerJ,deviationCost,adjust,onRows,normalized,rowsum,right,scaled,
        Equiv.symm_apply_apply]
    · intro i
      unfold cost
      rw [free_deg]
      simp only [adjust,onRows,normalized,rowsum,free,scaled,Equiv.symm_apply_apply]
  simp only [budget,imbalance,penalty_eq,sum_add_distrib, ← sum_div]
  rw [show (∑ i, (rowsum (R.normalized u E) i - 1)^2) = _ from variance_eq u E R,h,
    allJ,outsideJ]
  ring

end Rule
end
end RAOne.LB
