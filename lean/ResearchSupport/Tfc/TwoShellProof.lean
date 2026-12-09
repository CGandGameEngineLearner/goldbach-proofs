import Mathlib

set_option maxHeartbeats 1000000 in
theorem Conjectures.Tfc.RedRadiusTwoShellTest :
  (by
    classical
    exact ∀ j : Fin 10,
      let t : ℚ := 1 + ((j.val : ℚ)+1)/1000;
      let z := t^6 - 1;
      let a := 1 + (t^2-1)/8;
      let b := 1 + (t^10-1)/8;
      let d := 1 + (7/24 : ℚ)*z + z^2/16;
      a * b^7 < d^6) := by
  intro j
  fin_cases j <;> norm_num

#print axioms Conjectures.Tfc.RedRadiusTwoShellTest
