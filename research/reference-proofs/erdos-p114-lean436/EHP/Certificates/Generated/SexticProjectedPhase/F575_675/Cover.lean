module

public import EHP.Certificates.Generated.SexticProjectedPhase.F575_675.LeafA000W010
public import EHP.Certificates.Generated.SexticProjectedPhase.F575_675.LeafA010W005
public import EHP.Certificates.Generated.SexticProjectedPhase.F575_675.LeafA015W006
public import EHP.Certificates.Generated.SexticProjectedPhase.F575_675.LeafA021W005
public import EHP.Certificates.Generated.SexticProjectedPhase.F575_675.LeafA026W006
public import EHP.Certificates.Generated.SexticProjectedPhase.F575_675.LeafA032W005
public import EHP.Certificates.Generated.SexticProjectedPhase.F575_675.LeafA037W006

@[expose] public section
namespace EHP.Certificates.SexticProjectedPhase.F575_675
open EHP.Certificates.SexticPhase

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

private theorem through015 : Covered grid 7615 0 15 :=
  .join 0 10 5 leafA000W010 leafA010W005

private theorem through021 : Covered grid 7615 0 21 :=
  .join 0 15 6 through015 leafA015W006

private theorem through026 : Covered grid 7615 0 26 :=
  .join 0 21 5 through021 leafA021W005

private theorem through032 : Covered grid 7615 0 32 :=
  .join 0 26 6 through026 leafA026W006

private theorem through037 : Covered grid 7615 0 37 :=
  .join 0 32 5 through032 leafA032W005

private theorem through043 : Covered grid 7615 0 43 :=
  .join 0 37 6 through037 leafA037W006

theorem cover : Covered grid 7615 0 43 := through043

end EHP.Certificates.SexticProjectedPhase.F575_675
