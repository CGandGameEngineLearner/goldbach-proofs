module

public import EHP.SepticCriticalPairComparison
public import EHP.Certificates.Generated.SepticCriticalPairs.SmallTop.Cover

@[expose] public section
noncomputable section
open Polynomial Metric Set
open EHP.Certificates
namespace EHP

theorem septic_linear_gt_fortyseven_hundredths (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7)
    (hc : IsCentered p) (diameter : diam (criticalValues p)=2)
    (a₂ : ‖p.coeff 2‖≤425/1000) (a₃ : ‖p.coeff 3‖≤271/1000)
    (a₄ : ‖p.coeff 4‖≤660/1000) (a₅ : ‖p.coeff 5‖≤755/1000) : 47/100<‖p.coeff 1‖ := by
  have C : CriticalPair.Covered 7 (septicCriticalCaps (470/1000) (755/1000))
      (1999/1000) CriticalPair.root := Certificates.SepticCriticalPairs.SmallTop.disk
  have lower := critical_pair_forces_linear _ _ (by norm_num) (by norm_num) C p hp hd hc
    diameter a₂ a₃ a₄ (by simpa using a₅)
  norm_num at lower ⊢
  exact lower

end EHP

