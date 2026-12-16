module

public import EHP.Certificates.QuinticHalfIntegral
public import EHP.Certificates.Generated.QuinticHalf.Cover

@[expose] public section
noncomputable section
open Set
open scoped ENNReal
namespace EHP.Certificates.QuinticHalf

/-- The sum of the sixty-four certified radial contributions gives this
explicit lower bound for every pair of phases. -/
theorem area_small_half_lower (α β f : ℝ) (hf : f ∈ Icc (0:ℝ) (1/2)) :
    ENNReal.ofReal ((52789/512 : ℝ) * (Real.pi/128)) ≤ quinticPhaseArea α β f 1 := by
  simpa only [total_units, Nat.cast_ofNat] using area_from_rows units all_rows α β f hf

/-- The second phase area is strictly greater than 5/2 on the entire
closed coefficient interval [0,1/2], independently of the two phases. -/
theorem area_small_half (α β f : ℝ) (hf : f ∈ Icc (0:ℝ) (1/2)) :
    ENNReal.ofReal (5/2) < quinticPhaseArea α β f 1 := by
  apply lt_of_lt_of_le _ (area_small_half_lower α β f hf)
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr
  linarith only [Real.pi_gt_d2]

end EHP.Certificates.QuinticHalf
