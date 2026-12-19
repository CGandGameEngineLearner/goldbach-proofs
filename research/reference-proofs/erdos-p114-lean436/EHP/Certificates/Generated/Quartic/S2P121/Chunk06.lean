module

public import EHP.Certificates.Generated.Quartic.S2P121.Chunk05
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P121

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle384 : GridRectangle := ⟨186, 187, 118, 120⟩

theorem checked384 : quarticRectangleCheck TrigTable.entry input rectangle384 = true := by
  decide +kernel

def rectangle385 : GridRectangle := ⟨188, 189, 122, 124⟩

theorem checked385 : quarticRectangleCheck TrigTable.entry input rectangle385 = true := by
  decide +kernel

def rectangle386 : GridRectangle := ⟨188, 189, 124, 126⟩

theorem checked386 : quarticRectangleCheck TrigTable.entry input rectangle386 = true := by
  decide +kernel

def rectangle387 : GridRectangle := ⟨188, 189, 126, 128⟩

theorem checked387 : quarticRectangleCheck TrigTable.entry input rectangle387 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P121
