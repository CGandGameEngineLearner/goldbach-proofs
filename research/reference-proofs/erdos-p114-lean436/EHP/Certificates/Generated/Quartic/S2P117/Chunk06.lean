module

public import EHP.Certificates.Generated.Quartic.S2P117.Chunk05
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P117

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle384 : GridRectangle := ⟨129, 130, 130, 132⟩

theorem checked384 : quarticRectangleCheck TrigTable.entry input rectangle384 = true := by
  decide +kernel

def rectangle385 : GridRectangle := ⟨130, 131, 132, 134⟩

theorem checked385 : quarticRectangleCheck TrigTable.entry input rectangle385 = true := by
  decide +kernel

def rectangle386 : GridRectangle := ⟨131, 132, 132, 134⟩

theorem checked386 : quarticRectangleCheck TrigTable.entry input rectangle386 = true := by
  decide +kernel

def rectangle387 : GridRectangle := ⟨131, 132, 134, 136⟩

theorem checked387 : quarticRectangleCheck TrigTable.entry input rectangle387 = true := by
  decide +kernel

def rectangle388 : GridRectangle := ⟨134, 135, 136, 138⟩

theorem checked388 : quarticRectangleCheck TrigTable.entry input rectangle388 = true := by
  decide +kernel

def rectangle389 : GridRectangle := ⟨135, 136, 136, 138⟩

theorem checked389 : quarticRectangleCheck TrigTable.entry input rectangle389 = true := by
  decide +kernel

def rectangle390 : GridRectangle := ⟨136, 137, 138, 140⟩

theorem checked390 : quarticRectangleCheck TrigTable.entry input rectangle390 = true := by
  decide +kernel

def rectangle391 : GridRectangle := ⟨137, 138, 138, 140⟩

theorem checked391 : quarticRectangleCheck TrigTable.entry input rectangle391 = true := by
  decide +kernel

def rectangle392 : GridRectangle := ⟨140, 141, 140, 142⟩

theorem checked392 : quarticRectangleCheck TrigTable.entry input rectangle392 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P117
