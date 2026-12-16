module

public import EHP.Certificates.Generated.Quartic.S0P032To048.Chunk03
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S0P032To048

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle256 : GridRectangle := ⟨96, 98, 108, 112⟩

theorem checked256 : quarticRectangleCheck TrigTable.entry input rectangle256 = true := by
  decide +kernel

def rectangle257 : GridRectangle := ⟨104, 106, 96, 100⟩

theorem checked257 : quarticRectangleCheck TrigTable.entry input rectangle257 = true := by
  decide +kernel

def rectangle258 : GridRectangle := ⟨106, 108, 96, 100⟩

theorem checked258 : quarticRectangleCheck TrigTable.entry input rectangle258 = true := by
  decide +kernel

def rectangle259 : GridRectangle := ⟨108, 110, 96, 100⟩

theorem checked259 : quarticRectangleCheck TrigTable.entry input rectangle259 = true := by
  decide +kernel

end EHP.QuarticCertificates.S0P032To048
