module

public import EHP.Certificates.Generated.Quartic.S2P119.Chunk05
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P119

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle384 : GridRectangle := ⟨184, 185, 114, 116⟩

theorem checked384 : quarticRectangleCheck TrigTable.entry input rectangle384 = true := by
  decide +kernel

def rectangle385 : GridRectangle := ⟨186, 187, 118, 120⟩

theorem checked385 : quarticRectangleCheck TrigTable.entry input rectangle385 = true := by
  decide +kernel

def rectangle386 : GridRectangle := ⟨186, 187, 120, 122⟩

theorem checked386 : quarticRectangleCheck TrigTable.entry input rectangle386 = true := by
  decide +kernel

def rectangle387 : GridRectangle := ⟨188, 189, 124, 126⟩

theorem checked387 : quarticRectangleCheck TrigTable.entry input rectangle387 = true := by
  decide +kernel

def rectangle388 : GridRectangle := ⟨188, 189, 126, 128⟩

theorem checked388 : quarticRectangleCheck TrigTable.entry input rectangle388 = true := by
  decide +kernel

def rectangle389 : GridRectangle := ⟨128, 129, 128, 130⟩

theorem checked389 : quarticRectangleCheck TrigTable.entry input rectangle389 = true := by
  decide +kernel

def rectangle390 : GridRectangle := ⟨129, 130, 128, 130⟩

theorem checked390 : quarticRectangleCheck TrigTable.entry input rectangle390 = true := by
  decide +kernel

def rectangle391 : GridRectangle := ⟨129, 130, 130, 132⟩

theorem checked391 : quarticRectangleCheck TrigTable.entry input rectangle391 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P119
