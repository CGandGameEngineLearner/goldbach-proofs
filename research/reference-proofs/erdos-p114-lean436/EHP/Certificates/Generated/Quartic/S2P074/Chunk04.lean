module

public import EHP.Certificates.Generated.Quartic.S2P074.Chunk03
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P074

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle256 : GridRectangle := ⟨54, 56, 118, 120⟩

theorem checked256 : quarticRectangleCheck TrigTable.entry input rectangle256 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P074
