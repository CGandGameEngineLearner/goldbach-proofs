module

public import EHP.Certificates.Generated.Quartic.S2P050To052.Chunk03
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P050To052

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle256 : GridRectangle := ⟨204, 206, 148, 152⟩

theorem checked256 : quarticRectangleCheck TrigTable.entry input rectangle256 = true := by
  decide +kernel

def rectangle257 : GridRectangle := ⟨216, 218, 128, 132⟩

theorem checked257 : quarticRectangleCheck TrigTable.entry input rectangle257 = true := by
  decide +kernel

def rectangle258 : GridRectangle := ⟨218, 220, 128, 132⟩

theorem checked258 : quarticRectangleCheck TrigTable.entry input rectangle258 = true := by
  decide +kernel

def rectangle259 : GridRectangle := ⟨220, 222, 128, 132⟩

theorem checked259 : quarticRectangleCheck TrigTable.entry input rectangle259 = true := by
  decide +kernel

def rectangle260 : GridRectangle := ⟨220, 222, 132, 136⟩

theorem checked260 : quarticRectangleCheck TrigTable.entry input rectangle260 = true := by
  decide +kernel

def rectangle261 : GridRectangle := ⟨222, 224, 132, 136⟩

theorem checked261 : quarticRectangleCheck TrigTable.entry input rectangle261 = true := by
  decide +kernel

def rectangle262 : GridRectangle := ⟨216, 218, 140, 144⟩

theorem checked262 : quarticRectangleCheck TrigTable.entry input rectangle262 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P050To052
