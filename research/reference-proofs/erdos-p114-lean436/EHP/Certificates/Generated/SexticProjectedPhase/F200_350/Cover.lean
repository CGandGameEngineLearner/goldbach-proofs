module

public import EHP.Certificates.Generated.SexticProjectedPhase.F200_350.LeafA000W021
public import EHP.Certificates.Generated.SexticProjectedPhase.F200_350.LeafA021W022

@[expose] public section
namespace EHP.Certificates.SexticProjectedPhase.F200_350
open EHP.Certificates.SexticPhase

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

private theorem through043 : Covered grid 7615 0 43 :=
  .join 0 21 22 leafA000W021 leafA021W022

theorem cover : Covered grid 7615 0 43 := through043

end EHP.Certificates.SexticProjectedPhase.F200_350
