module

public import EHP.Certificates.Generated.Quartic.S2P116.Chunk05
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P116

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle384 : GridRectangle := ⟨129, 130, 128, 130⟩

theorem checked384 : quarticRectangleCheck TrigTable.entry input rectangle384 = true := by
  decide +kernel

def rectangle385 : GridRectangle := ⟨128, 129, 130, 132⟩

theorem checked385 : quarticRectangleCheck TrigTable.entry input rectangle385 = true := by
  decide +kernel

def rectangle386 : GridRectangle := ⟨129, 130, 130, 132⟩

theorem checked386 : quarticRectangleCheck TrigTable.entry input rectangle386 = true := by
  decide +kernel

def rectangle387 : GridRectangle := ⟨129, 130, 132, 134⟩

theorem checked387 : quarticRectangleCheck TrigTable.entry input rectangle387 = true := by
  decide +kernel

def rectangle388 : GridRectangle := ⟨131, 132, 134, 136⟩

theorem checked388 : quarticRectangleCheck TrigTable.entry input rectangle388 = true := by
  decide +kernel

def rectangle389 : GridRectangle := ⟨133, 134, 136, 138⟩

theorem checked389 : quarticRectangleCheck TrigTable.entry input rectangle389 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P116
