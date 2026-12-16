module

public import EHP.Certificates.Generated.SexticProjectedPhase.F000_200.TableA000W043

@[expose] public section
namespace EHP.Certificates.SexticProjectedPhase.F000_200
open EHP.Certificates.SexticPhase

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

theorem massA000W043I00 : 7615 ≤ phaseMass grid tA000W043 0 8 := by
  decide +kernel

theorem massA000W043I01 : 7615 ≤ phaseMass grid tA000W043 8 8 := by
  decide +kernel

theorem massA000W043I02 : 7615 ≤ phaseMass grid tA000W043 16 8 := by
  decide +kernel

theorem massA000W043I03 : 7615 ≤ phaseMass grid tA000W043 24 8 := by
  decide +kernel

end EHP.Certificates.SexticProjectedPhase.F000_200
