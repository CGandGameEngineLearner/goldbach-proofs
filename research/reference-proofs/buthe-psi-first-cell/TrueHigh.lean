import CanonicalTable
import HighWindow
import TrueMu

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace ButheAnchor.Seven

theorem high_weights {i : ℕ} (h : i < R) : Table.supplied i=coeff i := by
  refine (Table.identity i (h.trans (by decide : R < 1999999))).trans ?_
  simpa only [candidate,coeff,ite_eq_left h] using
    muValue_correct (i+1) (by omega) (by dsimp [R] at h; omega)

theorem exact_high_window :
    let S := ∑ i ∈ range R, (μ (i+1):ℝ)*Real.log (A/(i+1)).factorial
    1002556926560 ≤ S ∧ S ≤ 1002557071649 := by
  have same : highLog Table.t0_32=∑ i ∈ range R, (μ (i+1):ℝ)*Real.log (A/(i+1)).factorial := by
    unfold highLog
    apply sum_congr rfl
    intro i hi
    have ltR := mem_range.mp hi
    have eq := high_weights ltR
    simpa only [Table.supplied,Table.t0_64,splitAt,ite_eq_left ltR,coeff,arg] using
      congrArg (fun n : ℤ => (n:ℝ)*Real.log (arg i).factorial) eq
  have bound := supplied_high_window
  rw [same] at bound
  exact bound

end ButheAnchor.Seven
