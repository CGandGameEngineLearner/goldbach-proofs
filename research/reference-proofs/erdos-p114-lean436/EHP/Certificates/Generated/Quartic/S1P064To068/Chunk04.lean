module

public import EHP.Certificates.Generated.Quartic.S1P064To068.Chunk03
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P064To068

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle256 : GridRectangle := ⟨138, 140, 124, 128⟩

theorem checked256 : quarticRectangleCheck TrigTable.entry input rectangle256 = true := by
  decide +kernel

def rectangle257 : GridRectangle := ⟨160, 162, 76, 80⟩

theorem checked257 : quarticRectangleCheck TrigTable.entry input rectangle257 = true := by
  decide +kernel

def rectangle258 : GridRectangle := ⟨164, 166, 80, 84⟩

theorem checked258 : quarticRectangleCheck TrigTable.entry input rectangle258 = true := by
  decide +kernel

def rectangle259 : GridRectangle := ⟨172, 174, 92, 96⟩

theorem checked259 : quarticRectangleCheck TrigTable.entry input rectangle259 = true := by
  decide +kernel

def rectangle260 : GridRectangle := ⟨176, 178, 96, 100⟩

theorem checked260 : quarticRectangleCheck TrigTable.entry input rectangle260 = true := by
  decide +kernel

def rectangle261 : GridRectangle := ⟨180, 182, 104, 108⟩

theorem checked261 : quarticRectangleCheck TrigTable.entry input rectangle261 = true := by
  decide +kernel

def rectangle262 : GridRectangle := ⟨184, 186, 112, 116⟩

theorem checked262 : quarticRectangleCheck TrigTable.entry input rectangle262 = true := by
  decide +kernel

def rectangle263 : GridRectangle := ⟨188, 190, 120, 124⟩

theorem checked263 : quarticRectangleCheck TrigTable.entry input rectangle263 = true := by
  decide +kernel

def rectangle264 : GridRectangle := ⟨188, 190, 124, 128⟩

theorem checked264 : quarticRectangleCheck TrigTable.entry input rectangle264 = true := by
  decide +kernel

def rectangle265 : GridRectangle := ⟨136, 138, 128, 132⟩

theorem checked265 : quarticRectangleCheck TrigTable.entry input rectangle265 = true := by
  decide +kernel

def rectangle266 : GridRectangle := ⟨138, 140, 128, 132⟩

theorem checked266 : quarticRectangleCheck TrigTable.entry input rectangle266 = true := by
  decide +kernel

def rectangle267 : GridRectangle := ⟨140, 142, 132, 136⟩

theorem checked267 : quarticRectangleCheck TrigTable.entry input rectangle267 = true := by
  decide +kernel

def rectangle268 : GridRectangle := ⟨142, 144, 132, 136⟩

theorem checked268 : quarticRectangleCheck TrigTable.entry input rectangle268 = true := by
  decide +kernel

def rectangle269 : GridRectangle := ⟨128, 130, 152, 156⟩

theorem checked269 : quarticRectangleCheck TrigTable.entry input rectangle269 = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P064To068
