import Conjectures.TriangleLogSaving.Of03.Sums
import Conjectures.TriangleLogSaving.On01.Arms
import Conjectures.TriangleLogSaving.On01.Regional
import Conjectures.TriangleLogSaving.On01.Count

namespace ON01
open Finset OF04
open scoped Classical

noncomputable def loc : Finset Family := (solutions false).filter LocalFailure
noncomputable def same : Finset Family := (solutions false).filter SameFailure

theorem result :
    loc.card = 17845 ∧ same.card = 1589 ∧ (same.filter joint) = arms.powersetCard 2 := by
  have total := (OF03.from_counts OF03.summaryPos_ok OF03.summaryGood_ok).2.1
  have split (t : Bool) :
      ((solutions false).filter (Common t)).card + (if t then 1181386 else 1165130) =
        1182975 := by
    rw [← no_common_count t,card_filter_add_card_filter_not,total]
  have l : loc = (solutions false).filter (Common false) :=
    filter_congr fun _ h => local_common h
  have s : same = (solutions false).filter (Common true) :=
    filter_congr fun _ h => same_common h
  rw [l,s]
  have a := split false
  have b := split true
  simp only [Bool.false_eq_true,ite_false,ite_true] at a b
  exact ⟨Nat.add_right_cancel (show _ + 1165130 = 17845 + 1165130 from a),
    Nat.add_right_cancel (show _ + 1181386 = 1589 + 1181386 from b),arm_classification⟩

end ON01
