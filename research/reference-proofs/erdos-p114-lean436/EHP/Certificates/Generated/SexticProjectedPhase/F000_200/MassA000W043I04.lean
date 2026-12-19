module

public import EHP.Certificates.Generated.SexticProjectedPhase.F000_200.TableA000W043

@[expose] public section
namespace EHP.Certificates.SexticProjectedPhase.F000_200
open EHP.Certificates.SexticPhase

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

theorem massA000W043I04 : 7615 ≤ phaseMass grid tA000W043 32 8 := by
  decide +kernel

theorem massA000W043I05 : 7615 ≤ phaseMass grid tA000W043 40 8 := by
  decide +kernel

theorem massA000W043I06 : 7615 ≤ phaseMass grid tA000W043 48 8 := by
  decide +kernel

theorem massA000W043I07 : 7615 ≤ phaseMass grid tA000W043 56 8 := by
  decide +kernel

end EHP.Certificates.SexticProjectedPhase.F000_200
