module

public import EHP.Certificates.Generated.Quartic.S1P084To086.Chunk03
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P084To086

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle256 : GridRectangle := ⟨142, 144, 160, 164⟩

theorem checked256 : quarticRectangleCheck TrigTable.entry input rectangle256 = true := by
  decide +kernel

def rectangle257 : GridRectangle := ⟨144, 146, 160, 164⟩

theorem checked257 : quarticRectangleCheck TrigTable.entry input rectangle257 = true := by
  decide +kernel

def rectangle258 : GridRectangle := ⟨146, 148, 160, 164⟩

theorem checked258 : quarticRectangleCheck TrigTable.entry input rectangle258 = true := by
  decide +kernel

def rectangle259 : GridRectangle := ⟨144, 146, 164, 168⟩

theorem checked259 : quarticRectangleCheck TrigTable.entry input rectangle259 = true := by
  decide +kernel

def rectangle260 : GridRectangle := ⟨146, 148, 164, 168⟩

theorem checked260 : quarticRectangleCheck TrigTable.entry input rectangle260 = true := by
  decide +kernel

def rectangle261 : GridRectangle := ⟨160, 162, 140, 144⟩

theorem checked261 : quarticRectangleCheck TrigTable.entry input rectangle261 = true := by
  decide +kernel

def rectangle262 : GridRectangle := ⟨162, 164, 140, 144⟩

theorem checked262 : quarticRectangleCheck TrigTable.entry input rectangle262 = true := by
  decide +kernel

def rectangle263 : GridRectangle := ⟨172, 174, 140, 144⟩

theorem checked263 : quarticRectangleCheck TrigTable.entry input rectangle263 = true := by
  decide +kernel

def rectangle264 : GridRectangle := ⟨174, 176, 140, 144⟩

theorem checked264 : quarticRectangleCheck TrigTable.entry input rectangle264 = true := by
  decide +kernel

def rectangle265 : GridRectangle := ⟨176, 178, 140, 144⟩

theorem checked265 : quarticRectangleCheck TrigTable.entry input rectangle265 = true := by
  decide +kernel

def rectangle266 : GridRectangle := ⟨180, 182, 136, 140⟩

theorem checked266 : quarticRectangleCheck TrigTable.entry input rectangle266 = true := by
  decide +kernel

def rectangle267 : GridRectangle := ⟨182, 184, 136, 140⟩

theorem checked267 : quarticRectangleCheck TrigTable.entry input rectangle267 = true := by
  decide +kernel

def rectangle268 : GridRectangle := ⟨184, 186, 132, 136⟩

theorem checked268 : quarticRectangleCheck TrigTable.entry input rectangle268 = true := by
  decide +kernel

def rectangle269 : GridRectangle := ⟨186, 188, 132, 136⟩

theorem checked269 : quarticRectangleCheck TrigTable.entry input rectangle269 = true := by
  decide +kernel

def rectangle270 : GridRectangle := ⟨188, 190, 128, 132⟩

theorem checked270 : quarticRectangleCheck TrigTable.entry input rectangle270 = true := by
  decide +kernel

def rectangle271 : GridRectangle := ⟨184, 186, 136, 140⟩

theorem checked271 : quarticRectangleCheck TrigTable.entry input rectangle271 = true := by
  decide +kernel

def rectangle272 : GridRectangle := ⟨94, 96, 78, 80⟩

theorem checked272 : quarticRectangleCheck TrigTable.entry input rectangle272 = true := by
  decide +kernel

def rectangle273 : GridRectangle := ⟨86, 88, 86, 88⟩

theorem checked273 : quarticRectangleCheck TrigTable.entry input rectangle273 = true := by
  decide +kernel

def rectangle274 : GridRectangle := ⟨80, 82, 94, 96⟩

theorem checked274 : quarticRectangleCheck TrigTable.entry input rectangle274 = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P084To086
