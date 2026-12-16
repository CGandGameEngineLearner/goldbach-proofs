module

public import EHP.Certificates.Generated.SexticProjectedPhase.F200_350.TableA000W021

@[expose] public section
namespace EHP.Certificates.SexticProjectedPhase.F200_350
open EHP.Certificates.SexticPhase

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

theorem massA000W021I00 : 7615 ≤ phaseMass grid tA000W021 0 8 := by
  decide +kernel

theorem massA000W021I01 : 7615 ≤ phaseMass grid tA000W021 8 8 := by
  decide +kernel

theorem massA000W021I02 : 7615 ≤ phaseMass grid tA000W021 16 8 := by
  decide +kernel

theorem massA000W021I03 : 7615 ≤ phaseMass grid tA000W021 24 8 := by
  decide +kernel

end EHP.Certificates.SexticProjectedPhase.F200_350
