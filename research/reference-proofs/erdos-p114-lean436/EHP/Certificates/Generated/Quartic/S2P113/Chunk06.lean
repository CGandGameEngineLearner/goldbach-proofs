module

public import EHP.Certificates.Generated.Quartic.S2P113.Chunk05
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P113

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle384 : GridRectangle := ⟨129, 130, 132, 134⟩

theorem checked384 : quarticRectangleCheck TrigTable.entry input rectangle384 = true := by
  decide +kernel

def rectangle385 : GridRectangle := ⟨130, 131, 134, 136⟩

theorem checked385 : quarticRectangleCheck TrigTable.entry input rectangle385 = true := by
  decide +kernel

def rectangle386 : GridRectangle := ⟨131, 132, 134, 136⟩

theorem checked386 : quarticRectangleCheck TrigTable.entry input rectangle386 = true := by
  decide +kernel

def rectangle387 : GridRectangle := ⟨133, 134, 136, 138⟩

theorem checked387 : quarticRectangleCheck TrigTable.entry input rectangle387 = true := by
  decide +kernel

def rectangle388 : GridRectangle := ⟨135, 136, 138, 140⟩

theorem checked388 : quarticRectangleCheck TrigTable.entry input rectangle388 = true := by
  decide +kernel

def rectangle389 : GridRectangle := ⟨139, 140, 140, 142⟩

theorem checked389 : quarticRectangleCheck TrigTable.entry input rectangle389 = true := by
  decide +kernel

def rectangle390 : GridRectangle := ⟨144, 145, 142, 144⟩

theorem checked390 : quarticRectangleCheck TrigTable.entry input rectangle390 = true := by
  decide +kernel

def rectangle391 : GridRectangle := ⟨145, 146, 142, 144⟩

theorem checked391 : quarticRectangleCheck TrigTable.entry input rectangle391 = true := by
  decide +kernel

def rectangle392 : GridRectangle := ⟨164, 165, 142, 144⟩

theorem checked392 : quarticRectangleCheck TrigTable.entry input rectangle392 = true := by
  decide +kernel

def rectangle393 : GridRectangle := ⟨165, 166, 142, 144⟩

theorem checked393 : quarticRectangleCheck TrigTable.entry input rectangle393 = true := by
  decide +kernel

def rectangle394 : GridRectangle := ⟨166, 167, 142, 144⟩

theorem checked394 : quarticRectangleCheck TrigTable.entry input rectangle394 = true := by
  decide +kernel

def rectangle395 : GridRectangle := ⟨172, 173, 140, 142⟩

theorem checked395 : quarticRectangleCheck TrigTable.entry input rectangle395 = true := by
  decide +kernel

def rectangle396 : GridRectangle := ⟨173, 174, 140, 142⟩

theorem checked396 : quarticRectangleCheck TrigTable.entry input rectangle396 = true := by
  decide +kernel

def rectangle397 : GridRectangle := ⟨182, 183, 134, 136⟩

theorem checked397 : quarticRectangleCheck TrigTable.entry input rectangle397 = true := by
  decide +kernel

def rectangle398 : GridRectangle := ⟨183, 184, 134, 136⟩

theorem checked398 : quarticRectangleCheck TrigTable.entry input rectangle398 = true := by
  decide +kernel

def rectangle399 : GridRectangle := ⟨176, 177, 138, 140⟩

theorem checked399 : quarticRectangleCheck TrigTable.entry input rectangle399 = true := by
  decide +kernel

def rectangle400 : GridRectangle := ⟨177, 178, 138, 140⟩

theorem checked400 : quarticRectangleCheck TrigTable.entry input rectangle400 = true := by
  decide +kernel

def rectangle401 : GridRectangle := ⟨180, 181, 136, 138⟩

theorem checked401 : quarticRectangleCheck TrigTable.entry input rectangle401 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P113
