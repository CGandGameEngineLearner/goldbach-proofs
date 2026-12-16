module

public import EHP.Certificates.Generated.Quartic.S2P052To054.Chunk03
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P052To054

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle256 : GridRectangle := ⟨222, 224, 136, 140⟩

theorem checked256 : quarticRectangleCheck TrigTable.entry input rectangle256 = true := by
  decide +kernel

def rectangle257 : GridRectangle := ⟨224, 226, 132, 136⟩

theorem checked257 : quarticRectangleCheck TrigTable.entry input rectangle257 = true := by
  decide +kernel

def rectangle258 : GridRectangle := ⟨46, 48, 126, 128⟩

theorem checked258 : quarticRectangleCheck TrigTable.entry input rectangle258 = true := by
  decide +kernel

def rectangle259 : GridRectangle := ⟨62, 64, 102, 104⟩

theorem checked259 : quarticRectangleCheck TrigTable.entry input rectangle259 = true := by
  decide +kernel

def rectangle260 : GridRectangle := ⟨58, 60, 106, 108⟩

theorem checked260 : quarticRectangleCheck TrigTable.entry input rectangle260 = true := by
  decide +kernel

def rectangle261 : GridRectangle := ⟨56, 58, 108, 110⟩

theorem checked261 : quarticRectangleCheck TrigTable.entry input rectangle261 = true := by
  decide +kernel

def rectangle262 : GridRectangle := ⟨56, 58, 110, 112⟩

theorem checked262 : quarticRectangleCheck TrigTable.entry input rectangle262 = true := by
  decide +kernel

def rectangle263 : GridRectangle := ⟨50, 52, 116, 118⟩

theorem checked263 : quarticRectangleCheck TrigTable.entry input rectangle263 = true := by
  decide +kernel

def rectangle264 : GridRectangle := ⟨50, 52, 118, 120⟩

theorem checked264 : quarticRectangleCheck TrigTable.entry input rectangle264 = true := by
  decide +kernel

def rectangle265 : GridRectangle := ⟨52, 54, 114, 116⟩

theorem checked265 : quarticRectangleCheck TrigTable.entry input rectangle265 = true := by
  decide +kernel

def rectangle266 : GridRectangle := ⟨48, 50, 120, 122⟩

theorem checked266 : quarticRectangleCheck TrigTable.entry input rectangle266 = true := by
  decide +kernel

def rectangle267 : GridRectangle := ⟨48, 50, 122, 124⟩

theorem checked267 : quarticRectangleCheck TrigTable.entry input rectangle267 = true := by
  decide +kernel

def rectangle268 : GridRectangle := ⟨72, 74, 94, 96⟩

theorem checked268 : quarticRectangleCheck TrigTable.entry input rectangle268 = true := by
  decide +kernel

def rectangle269 : GridRectangle := ⟨76, 78, 90, 92⟩

theorem checked269 : quarticRectangleCheck TrigTable.entry input rectangle269 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P052To054
