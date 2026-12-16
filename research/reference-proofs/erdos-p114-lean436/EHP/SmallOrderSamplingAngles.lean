module

public import EHP.Certificates.RadialSamplingData
public import EHP.Certificates.TrigTaylor
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
namespace EHP
open Certificates

/-- Certified trigonometric intervals at all four derivative orders.
The rational Taylor center and the error in the angle are independent
of the roots and of the contour radii. -/
theorem small_order_sampling_angles (k : ℕ) (hk : 2≤k) (hk' : k≤5) :
    let b := samplingTrigBounds k
    let x := Real.pi/(2*(k:ℝ))
    Real.sin x ∈ Set.Icc (b.sinLow:ℝ) (b.sinHigh:ℝ) ∧ (b.cosLow:ℝ)≤Real.cos x := by
  let x := Real.pi/(2*(k:ℝ))
  let y := (31415926/10000000:ℝ)/(2*(k:ℝ))
  have hnear : |x-y|≤1/20000000 := by
    rw [abs_le]
    dsimp only [x,y]
    interval_cases k <;> constructor <;> norm_num <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]
  have hrem : |y|^13/(Nat.factorial 13:ℝ)≤1/1000000000 := by
    dsimp only [y]
    interval_cases k <;> norm_num [Nat.factorial]
  constructor
  · apply sin_mem_of_taylor_center 12 x y _ _ (1/1000000000) (1/20000000) _ _ hrem hnear
    all_goals dsimp only [y]
    all_goals interval_cases k <;> norm_num [samplingTrigBounds,sinTaylor,
      Finset.sum_range_succ,trigZeroCoeff,Nat.factorial]
  · apply (cos_mem_of_taylor_center 12 x y _ 1 (1/1000000000) (1/20000000) _ _ hrem hnear).1
    all_goals dsimp only [y]
    all_goals interval_cases k <;> norm_num [samplingTrigBounds,cosTaylor,
      Finset.sum_range_succ,trigZeroCoeff,Nat.factorial]

end EHP
