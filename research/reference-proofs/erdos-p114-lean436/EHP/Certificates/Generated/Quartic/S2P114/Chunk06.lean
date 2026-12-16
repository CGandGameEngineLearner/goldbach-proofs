module

public import EHP.Certificates.Generated.Quartic.S2P114.Chunk05
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P114

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle384 : GridRectangle := ⟨186, 187, 122, 124⟩

theorem checked384 : quarticRectangleCheck TrigTable.entry input rectangle384 = true := by
  decide +kernel

def rectangle385 : GridRectangle := ⟨186, 187, 124, 126⟩

theorem checked385 : quarticRectangleCheck TrigTable.entry input rectangle385 = true := by
  decide +kernel

def rectangle386 : GridRectangle := ⟨186, 187, 126, 128⟩

theorem checked386 : quarticRectangleCheck TrigTable.entry input rectangle386 = true := by
  decide +kernel

def rectangle387 : GridRectangle := ⟨128, 129, 130, 132⟩

theorem checked387 : quarticRectangleCheck TrigTable.entry input rectangle387 = true := by
  decide +kernel

def rectangle388 : GridRectangle := ⟨129, 130, 130, 132⟩

theorem checked388 : quarticRectangleCheck TrigTable.entry input rectangle388 = true := by
  decide +kernel

def rectangle389 : GridRectangle := ⟨129, 130, 132, 134⟩

theorem checked389 : quarticRectangleCheck TrigTable.entry input rectangle389 = true := by
  decide +kernel

def rectangle390 : GridRectangle := ⟨131, 132, 134, 136⟩

theorem checked390 : quarticRectangleCheck TrigTable.entry input rectangle390 = true := by
  decide +kernel

def rectangle391 : GridRectangle := ⟨133, 134, 136, 138⟩

theorem checked391 : quarticRectangleCheck TrigTable.entry input rectangle391 = true := by
  decide +kernel

def rectangle392 : GridRectangle := ⟨136, 137, 138, 140⟩

theorem checked392 : quarticRectangleCheck TrigTable.entry input rectangle392 = true := by
  decide +kernel

def rectangle393 : GridRectangle := ⟨137, 138, 138, 140⟩

theorem checked393 : quarticRectangleCheck TrigTable.entry input rectangle393 = true := by
  decide +kernel

def rectangle394 : GridRectangle := ⟨139, 140, 140, 142⟩

theorem checked394 : quarticRectangleCheck TrigTable.entry input rectangle394 = true := by
  decide +kernel

def rectangle395 : GridRectangle := ⟨145, 146, 142, 144⟩

theorem checked395 : quarticRectangleCheck TrigTable.entry input rectangle395 = true := by
  decide +kernel

def rectangle396 : GridRectangle := ⟨146, 147, 142, 144⟩

theorem checked396 : quarticRectangleCheck TrigTable.entry input rectangle396 = true := by
  decide +kernel

def rectangle397 : GridRectangle := ⟨147, 148, 142, 144⟩

theorem checked397 : quarticRectangleCheck TrigTable.entry input rectangle397 = true := by
  decide +kernel

def rectangle398 : GridRectangle := ⟨166, 167, 142, 144⟩

theorem checked398 : quarticRectangleCheck TrigTable.entry input rectangle398 = true := by
  decide +kernel

def rectangle399 : GridRectangle := ⟨167, 168, 142, 144⟩

theorem checked399 : quarticRectangleCheck TrigTable.entry input rectangle399 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P114
