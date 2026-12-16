module

public import EHP.Certificates.Generated.Quartic.S2P077.Chunk03
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P077

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle256 : GridRectangle := ⟨80, 82, 90, 92⟩

theorem checked256 : quarticRectangleCheck TrigTable.entry input rectangle256 = true := by
  decide +kernel

def rectangle257 : GridRectangle := ⟨92, 94, 82, 84⟩

theorem checked257 : quarticRectangleCheck TrigTable.entry input rectangle257 = true := by
  decide +kernel

def rectangle258 : GridRectangle := ⟨94, 96, 82, 84⟩

theorem checked258 : quarticRectangleCheck TrigTable.entry input rectangle258 = true := by
  decide +kernel

def rectangle259 : GridRectangle := ⟨66, 68, 102, 104⟩

theorem checked259 : quarticRectangleCheck TrigTable.entry input rectangle259 = true := by
  decide +kernel

def rectangle260 : GridRectangle := ⟨70, 72, 98, 100⟩

theorem checked260 : quarticRectangleCheck TrigTable.entry input rectangle260 = true := by
  decide +kernel

def rectangle261 : GridRectangle := ⟨104, 106, 78, 80⟩

theorem checked261 : quarticRectangleCheck TrigTable.entry input rectangle261 = true := by
  decide +kernel

def rectangle262 : GridRectangle := ⟨106, 108, 78, 80⟩

theorem checked262 : quarticRectangleCheck TrigTable.entry input rectangle262 = true := by
  decide +kernel

def rectangle263 : GridRectangle := ⟨108, 110, 78, 80⟩

theorem checked263 : quarticRectangleCheck TrigTable.entry input rectangle263 = true := by
  decide +kernel

def rectangle264 : GridRectangle := ⟨110, 112, 78, 80⟩

theorem checked264 : quarticRectangleCheck TrigTable.entry input rectangle264 = true := by
  decide +kernel

def rectangle265 : GridRectangle := ⟨96, 98, 82, 84⟩

theorem checked265 : quarticRectangleCheck TrigTable.entry input rectangle265 = true := by
  decide +kernel

def rectangle266 : GridRectangle := ⟨112, 114, 78, 80⟩

theorem checked266 : quarticRectangleCheck TrigTable.entry input rectangle266 = true := by
  decide +kernel

def rectangle267 : GridRectangle := ⟨114, 116, 78, 80⟩

theorem checked267 : quarticRectangleCheck TrigTable.entry input rectangle267 = true := by
  decide +kernel

def rectangle268 : GridRectangle := ⟨116, 118, 78, 80⟩

theorem checked268 : quarticRectangleCheck TrigTable.entry input rectangle268 = true := by
  decide +kernel

def rectangle269 : GridRectangle := ⟨118, 120, 78, 80⟩

theorem checked269 : quarticRectangleCheck TrigTable.entry input rectangle269 = true := by
  decide +kernel

def rectangle270 : GridRectangle := ⟨120, 122, 78, 80⟩

theorem checked270 : quarticRectangleCheck TrigTable.entry input rectangle270 = true := by
  decide +kernel

def rectangle271 : GridRectangle := ⟨122, 124, 78, 80⟩

theorem checked271 : quarticRectangleCheck TrigTable.entry input rectangle271 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P077
