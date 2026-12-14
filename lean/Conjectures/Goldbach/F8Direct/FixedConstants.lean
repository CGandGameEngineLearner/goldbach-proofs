import Conjectures.Goldbach.F8Direct.FixedPointIntervals

namespace F8Direct.FixedConstants

def scale : Int := 281474976710656
def logTwo : FixedPoint.Bounds := ⟨195103586476397,195103586532693⟩
def pi : FixedPoint.Bounds := ⟨884279719003555,884279719003556⟩

theorem scale_pos : 0 < scale := by decide

theorem log_two_contains : FixedPoint.Contains scale logTwo (Real.log 2) := by
  have h := abs_le.mp Real.log_two_near_10
  change (195103586476397:ℝ) ≤ 281474976710656*Real.log 2 ∧ 281474976710656*Real.log 2 ≤ 195103586532693
  constructor <;> linarith [h.1,h.2]

theorem pi_contains : FixedPoint.Contains scale pi Real.pi := by
  change (884279719003555:ℝ) ≤ 281474976710656*Real.pi ∧ 281474976710656*Real.pi ≤ 884279719003556
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

end F8Direct.FixedConstants
