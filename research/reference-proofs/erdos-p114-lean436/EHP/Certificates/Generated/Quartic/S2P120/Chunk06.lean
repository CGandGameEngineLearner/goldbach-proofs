module

public import EHP.Certificates.Generated.Quartic.S2P120.Chunk05
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P120

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle384 : GridRectangle := ⟨188, 189, 124, 126⟩

theorem checked384 : quarticRectangleCheck TrigTable.entry input rectangle384 = true := by
  decide +kernel

def rectangle385 : GridRectangle := ⟨188, 189, 126, 128⟩

theorem checked385 : quarticRectangleCheck TrigTable.entry input rectangle385 = true := by
  decide +kernel

def rectangle386 : GridRectangle := ⟨129, 130, 128, 130⟩

theorem checked386 : quarticRectangleCheck TrigTable.entry input rectangle386 = true := by
  decide +kernel

def rectangle387 : GridRectangle := ⟨129, 130, 130, 132⟩

theorem checked387 : quarticRectangleCheck TrigTable.entry input rectangle387 = true := by
  decide +kernel

def rectangle388 : GridRectangle := ⟨131, 132, 132, 134⟩

theorem checked388 : quarticRectangleCheck TrigTable.entry input rectangle388 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P120
