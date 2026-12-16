module

public import EHP.Certificates.Generated.SexticProjectedPhase.F200_350.TableA021W022

@[expose] public section
namespace EHP.Certificates.SexticProjectedPhase.F200_350
open EHP.Certificates.SexticPhase

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

theorem massA021W022I00 : 7615 ≤ phaseMass grid tA021W022 0 8 := by
  decide +kernel

theorem massA021W022I01 : 7615 ≤ phaseMass grid tA021W022 8 8 := by
  decide +kernel

theorem massA021W022I02 : 7615 ≤ phaseMass grid tA021W022 16 8 := by
  decide +kernel

theorem massA021W022I03 : 7615 ≤ phaseMass grid tA021W022 24 8 := by
  decide +kernel

end EHP.Certificates.SexticProjectedPhase.F200_350
