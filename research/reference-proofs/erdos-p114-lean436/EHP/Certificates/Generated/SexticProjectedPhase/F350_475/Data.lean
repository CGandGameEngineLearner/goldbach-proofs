module

public import EHP.Certificates.SexticProjectedPhaseArea

@[expose] public section
namespace EHP.Certificates.SexticProjectedPhase.F350_475
open EHP.Certificates.SexticPhase

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

def grid : SexticBands.Grid := ⟨256,128,10240000,64,⟨350,475⟩,600⟩

end EHP.Certificates.SexticProjectedPhase.F350_475
