module

public import EHP.Certificates.Generated.Quartic.S2P032To036.Chunk03
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P032To036

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle256 : GridRectangle := ⟨168, 170, 144, 148⟩

theorem checked256 : quarticRectangleCheck TrigTable.entry input rectangle256 = true := by
  decide +kernel

def rectangle257 : GridRectangle := ⟨170, 172, 144, 148⟩

theorem checked257 : quarticRectangleCheck TrigTable.entry input rectangle257 = true := by
  decide +kernel

def rectangle258 : GridRectangle := ⟨178, 180, 132, 136⟩

theorem checked258 : quarticRectangleCheck TrigTable.entry input rectangle258 = true := by
  decide +kernel

def rectangle259 : GridRectangle := ⟨182, 184, 128, 132⟩

theorem checked259 : quarticRectangleCheck TrigTable.entry input rectangle259 = true := by
  decide +kernel

def rectangle260 : GridRectangle := ⟨196, 198, 152, 156⟩

theorem checked260 : quarticRectangleCheck TrigTable.entry input rectangle260 = true := by
  decide +kernel

def rectangle261 : GridRectangle := ⟨204, 206, 148, 152⟩

theorem checked261 : quarticRectangleCheck TrigTable.entry input rectangle261 = true := by
  decide +kernel

def rectangle262 : GridRectangle := ⟨212, 214, 128, 132⟩

theorem checked262 : quarticRectangleCheck TrigTable.entry input rectangle262 = true := by
  decide +kernel

def rectangle263 : GridRectangle := ⟨214, 216, 128, 132⟩

theorem checked263 : quarticRectangleCheck TrigTable.entry input rectangle263 = true := by
  decide +kernel

def rectangle264 : GridRectangle := ⟨216, 218, 128, 132⟩

theorem checked264 : quarticRectangleCheck TrigTable.entry input rectangle264 = true := by
  decide +kernel

def rectangle265 : GridRectangle := ⟨216, 218, 132, 136⟩

theorem checked265 : quarticRectangleCheck TrigTable.entry input rectangle265 = true := by
  decide +kernel

def rectangle266 : GridRectangle := ⟨218, 220, 132, 136⟩

theorem checked266 : quarticRectangleCheck TrigTable.entry input rectangle266 = true := by
  decide +kernel

def rectangle267 : GridRectangle := ⟨220, 222, 132, 136⟩

theorem checked267 : quarticRectangleCheck TrigTable.entry input rectangle267 = true := by
  decide +kernel

def rectangle268 : GridRectangle := ⟨216, 218, 136, 140⟩

theorem checked268 : quarticRectangleCheck TrigTable.entry input rectangle268 = true := by
  decide +kernel

def rectangle269 : GridRectangle := ⟨218, 220, 136, 140⟩

theorem checked269 : quarticRectangleCheck TrigTable.entry input rectangle269 = true := by
  decide +kernel

def rectangle270 : GridRectangle := ⟨208, 210, 144, 148⟩

theorem checked270 : quarticRectangleCheck TrigTable.entry input rectangle270 = true := by
  decide +kernel

def rectangle271 : GridRectangle := ⟨210, 212, 144, 148⟩

theorem checked271 : quarticRectangleCheck TrigTable.entry input rectangle271 = true := by
  decide +kernel

def rectangle272 : GridRectangle := ⟨46, 48, 118, 120⟩

theorem checked272 : quarticRectangleCheck TrigTable.entry input rectangle272 = true := by
  decide +kernel

def rectangle273 : GridRectangle := ⟨42, 44, 126, 128⟩

theorem checked273 : quarticRectangleCheck TrigTable.entry input rectangle273 = true := by
  decide +kernel

def rectangle274 : GridRectangle := ⟨44, 46, 122, 124⟩

theorem checked274 : quarticRectangleCheck TrigTable.entry input rectangle274 = true := by
  decide +kernel

def rectangle275 : GridRectangle := ⟨52, 54, 110, 112⟩

theorem checked275 : quarticRectangleCheck TrigTable.entry input rectangle275 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P032To036
