module

public import EHP.Certificates.Generated.Quartic.S2P008To016.Chunk03
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P008To016

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle256 : GridRectangle := ⟨130, 132, 152, 156⟩

theorem checked256 : quarticRectangleCheck TrigTable.entry input rectangle256 = true := by
  decide +kernel

def rectangle257 : GridRectangle := ⟨136, 138, 156, 160⟩

theorem checked257 : quarticRectangleCheck TrigTable.entry input rectangle257 = true := by
  decide +kernel

def rectangle258 : GridRectangle := ⟨138, 140, 156, 160⟩

theorem checked258 : quarticRectangleCheck TrigTable.entry input rectangle258 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P008To016
