module

public import EHP.SexticSmallThirdReduction
public import EHP.Certificates.Generated.SexticSmallThird.SmallFourth.Cover
public import EHP.Certificates.Generated.SexticSmallThird.MiddleFourthSharp.Cover

@[expose] public section
noncomputable section
open Polynomial Metric
open EHP.Certificates.SexticSmallThird

namespace EHP

/-- At critical-value diameter two, the first critical-pair certificate
bounds the linear coefficient when the three higher coefficients are small. -/
theorem sextic_linear_of_small_coefficients (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 6) (hc : IsCentered p) (diameter : diam (criticalValues p) = 2)
    (quadratic : ‖p.coeff 2‖ ≤ 715/1000) (cubic : ‖p.coeff 3‖ ≤ 3/5)
    (quartic : ‖p.coeff 4‖ ≤ 3/5) : 670/1000 < ‖p.coeff 1‖ := by
  have nonnegative (j : ℕ) : 0 ≤ SmallFourth.caps j := by
    unfold SmallFourth.caps
    split <;> norm_num
  have lower := sextic_linear_of_critical_pair_cover _ nonnegative SmallFourth.disk p hp hd hc
    diameter (by norm_num [SmallFourth.caps]; linarith only [quadratic])
    (by norm_num [SmallFourth.caps]; linarith only [cubic])
    (by norm_num [SmallFourth.caps]; linarith only [quartic])
  norm_num [SmallFourth.caps] at lower ⊢
  exact lower

/-- The second critical-pair certificate permits quartic coefficient
magnitude up to 3/4 and quadratic coefficient magnitude up to 786/1000. -/
theorem sextic_linear_of_middle_coefficients (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 6) (hc : IsCentered p) (diameter : diam (criticalValues p) = 2)
    (quadratic : ‖p.coeff 2‖ ≤ 786/1000) (cubic : ‖p.coeff 3‖ ≤ 3/5)
    (quartic : ‖p.coeff 4‖ ≤ 3/4) : 575/1000 < ‖p.coeff 1‖ := by
  have nonnegative (j : ℕ) : 0 ≤ MiddleFourthSharp.caps j := by
    unfold MiddleFourthSharp.caps
    split <;> norm_num
  have lower := sextic_linear_of_critical_pair_cover _ nonnegative MiddleFourthSharp.disk p hp hd hc
    diameter (by norm_num [MiddleFourthSharp.caps]; linarith only [quadratic])
    (by norm_num [MiddleFourthSharp.caps]; linarith only [cubic])
    (by norm_num [MiddleFourthSharp.caps]; linarith only [quartic])
  norm_num [MiddleFourthSharp.caps] at lower ⊢
  exact lower

end EHP
