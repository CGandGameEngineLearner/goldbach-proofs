module

public import EHP.Certificates.Generated.SexticProjectedPhase.F350_475.LeafA000W010
public import EHP.Certificates.Generated.SexticProjectedPhase.F350_475.LeafA010W011
public import EHP.Certificates.Generated.SexticProjectedPhase.F350_475.LeafA021W011
public import EHP.Certificates.Generated.SexticProjectedPhase.F350_475.LeafA032W011

@[expose] public section
namespace EHP.Certificates.SexticProjectedPhase.F350_475
open EHP.Certificates.SexticPhase

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

private theorem through021 : Covered grid 7615 0 21 :=
  .join 0 10 11 leafA000W010 leafA010W011

private theorem through032 : Covered grid 7615 0 32 :=
  .join 0 21 11 through021 leafA021W011

private theorem through043 : Covered grid 7615 0 43 :=
  .join 0 32 11 through032 leafA032W011

theorem cover : Covered grid 7615 0 43 := through043

end EHP.Certificates.SexticProjectedPhase.F350_475
