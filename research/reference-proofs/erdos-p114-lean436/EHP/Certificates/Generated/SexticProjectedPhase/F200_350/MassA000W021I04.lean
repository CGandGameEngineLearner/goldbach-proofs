module

public import EHP.Certificates.Generated.SexticProjectedPhase.F200_350.TableA000W021

@[expose] public section
namespace EHP.Certificates.SexticProjectedPhase.F200_350
open EHP.Certificates.SexticPhase

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

theorem massA000W021I04 : 7615 ≤ phaseMass grid tA000W021 32 8 := by
  decide +kernel

theorem massA000W021I05 : 7615 ≤ phaseMass grid tA000W021 40 8 := by
  decide +kernel

theorem massA000W021I06 : 7615 ≤ phaseMass grid tA000W021 48 8 := by
  decide +kernel

theorem massA000W021I07 : 7615 ≤ phaseMass grid tA000W021 56 8 := by
  decide +kernel

end EHP.Certificates.SexticProjectedPhase.F200_350
