module

public import EHP.Certificates.Generated.Quartic.S2P028To032.Chunk03
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P028To032

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle256 : GridRectangle := ⟨148, 150, 152, 156⟩

theorem checked256 : quarticRectangleCheck TrigTable.entry input rectangle256 = true := by
  decide +kernel

def rectangle257 : GridRectangle := ⟨150, 152, 152, 156⟩

theorem checked257 : quarticRectangleCheck TrigTable.entry input rectangle257 = true := by
  decide +kernel

def rectangle258 : GridRectangle := ⟨148, 150, 156, 160⟩

theorem checked258 : quarticRectangleCheck TrigTable.entry input rectangle258 = true := by
  decide +kernel

def rectangle259 : GridRectangle := ⟨150, 152, 156, 160⟩

theorem checked259 : quarticRectangleCheck TrigTable.entry input rectangle259 = true := by
  decide +kernel

def rectangle260 : GridRectangle := ⟨160, 162, 128, 132⟩

theorem checked260 : quarticRectangleCheck TrigTable.entry input rectangle260 = true := by
  decide +kernel

def rectangle261 : GridRectangle := ⟨170, 172, 140, 144⟩

theorem checked261 : quarticRectangleCheck TrigTable.entry input rectangle261 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P028To032
