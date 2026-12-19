module

public import EHP.Certificates.Generated.Quartic.S2P076.Chunk03
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P076

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle256 : GridRectangle := ⟨92, 94, 82, 84⟩

theorem checked256 : quarticRectangleCheck TrigTable.entry input rectangle256 = true := by
  decide +kernel

def rectangle257 : GridRectangle := ⟨94, 96, 82, 84⟩

theorem checked257 : quarticRectangleCheck TrigTable.entry input rectangle257 = true := by
  decide +kernel

def rectangle258 : GridRectangle := ⟨66, 68, 102, 104⟩

theorem checked258 : quarticRectangleCheck TrigTable.entry input rectangle258 = true := by
  decide +kernel

def rectangle259 : GridRectangle := ⟨70, 72, 98, 100⟩

theorem checked259 : quarticRectangleCheck TrigTable.entry input rectangle259 = true := by
  decide +kernel

def rectangle260 : GridRectangle := ⟨104, 106, 78, 80⟩

theorem checked260 : quarticRectangleCheck TrigTable.entry input rectangle260 = true := by
  decide +kernel

def rectangle261 : GridRectangle := ⟨106, 108, 78, 80⟩

theorem checked261 : quarticRectangleCheck TrigTable.entry input rectangle261 = true := by
  decide +kernel

def rectangle262 : GridRectangle := ⟨108, 110, 78, 80⟩

theorem checked262 : quarticRectangleCheck TrigTable.entry input rectangle262 = true := by
  decide +kernel

def rectangle263 : GridRectangle := ⟨110, 112, 78, 80⟩

theorem checked263 : quarticRectangleCheck TrigTable.entry input rectangle263 = true := by
  decide +kernel

def rectangle264 : GridRectangle := ⟨96, 98, 82, 84⟩

theorem checked264 : quarticRectangleCheck TrigTable.entry input rectangle264 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P076
