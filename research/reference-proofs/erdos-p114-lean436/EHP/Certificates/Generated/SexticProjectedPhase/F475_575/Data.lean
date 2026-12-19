module

public import EHP.Certificates.SexticProjectedPhaseArea

@[expose] public section
namespace EHP.Certificates.SexticProjectedPhase.F475_575
open EHP.Certificates.SexticPhase

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 60000

def grid : SexticBands.Grid := ⟨256,128,10240000,64,⟨475,575⟩,600⟩

end EHP.Certificates.SexticProjectedPhase.F475_575
