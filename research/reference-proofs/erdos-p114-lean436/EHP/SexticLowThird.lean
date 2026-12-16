module

public import EHP.SexticLowThirdTransfer
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.All
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.All

@[expose] public section
noncomputable section
open Polynomial Metric

namespace EHP

/-- The low cubic-coefficient range on every affine target line. -/
theorem sextic_affine_deficit_of_small_third
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6) (hc : IsCentered p)
    (diameter : diam (criticalValues p) = 2)
    (fourth : ‖p.coeff 4‖ ≤ 3/4) (third : ‖p.coeff 3‖ ≤ 3/5)
    (w u : ℂ) (hu : ‖u‖ = 1) : 73/100 < affineLineDeficit p w u :=
  sextic_low_third_of_strip_covers
    Certificates.SexticLinearStrips.SmallFourth.heights Certificates.SexticLinearStrips.SmallFourth.cover
    Certificates.SexticLinearStrips.MiddleFourth.heights Certificates.SexticLinearStrips.MiddleFourth.cover
    p hp hd hc diameter fourth third w u hu

end EHP
