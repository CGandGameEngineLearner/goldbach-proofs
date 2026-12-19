module

public import EHP.Certificates.Generated.Quartic.S2P118.Chunk05
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P118

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle384 : GridRectangle := ⟨178, 179, 106, 108⟩

theorem checked384 : quarticRectangleCheck TrigTable.entry input rectangle384 = true := by
  decide +kernel

def rectangle385 : GridRectangle := ⟨179, 180, 106, 108⟩

theorem checked385 : quarticRectangleCheck TrigTable.entry input rectangle385 = true := by
  decide +kernel

def rectangle386 : GridRectangle := ⟨180, 181, 108, 110⟩

theorem checked386 : quarticRectangleCheck TrigTable.entry input rectangle386 = true := by
  decide +kernel

def rectangle387 : GridRectangle := ⟨182, 183, 112, 114⟩

theorem checked387 : quarticRectangleCheck TrigTable.entry input rectangle387 = true := by
  decide +kernel

def rectangle388 : GridRectangle := ⟨183, 184, 112, 114⟩

theorem checked388 : quarticRectangleCheck TrigTable.entry input rectangle388 = true := by
  decide +kernel

def rectangle389 : GridRectangle := ⟨184, 185, 114, 116⟩

theorem checked389 : quarticRectangleCheck TrigTable.entry input rectangle389 = true := by
  decide +kernel

def rectangle390 : GridRectangle := ⟨184, 185, 116, 118⟩

theorem checked390 : quarticRectangleCheck TrigTable.entry input rectangle390 = true := by
  decide +kernel

def rectangle391 : GridRectangle := ⟨185, 186, 116, 118⟩

theorem checked391 : quarticRectangleCheck TrigTable.entry input rectangle391 = true := by
  decide +kernel

def rectangle392 : GridRectangle := ⟨186, 187, 120, 122⟩

theorem checked392 : quarticRectangleCheck TrigTable.entry input rectangle392 = true := by
  decide +kernel

def rectangle393 : GridRectangle := ⟨128, 129, 128, 130⟩

theorem checked393 : quarticRectangleCheck TrigTable.entry input rectangle393 = true := by
  decide +kernel

def rectangle394 : GridRectangle := ⟨129, 130, 128, 130⟩

theorem checked394 : quarticRectangleCheck TrigTable.entry input rectangle394 = true := by
  decide +kernel

def rectangle395 : GridRectangle := ⟨129, 130, 130, 132⟩

theorem checked395 : quarticRectangleCheck TrigTable.entry input rectangle395 = true := by
  decide +kernel

def rectangle396 : GridRectangle := ⟨130, 131, 132, 134⟩

theorem checked396 : quarticRectangleCheck TrigTable.entry input rectangle396 = true := by
  decide +kernel

def rectangle397 : GridRectangle := ⟨131, 132, 132, 134⟩

theorem checked397 : quarticRectangleCheck TrigTable.entry input rectangle397 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P118
