module

public import EHP.Certificates.Generated.Quartic.S1P110.Chunk04
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P110

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle320 : GridRectangle := ⟨75, 76, 102, 104⟩

theorem checked320 : quarticRectangleCheck TrigTable.entry input rectangle320 = true := by
  decide +kernel

def rectangle321 : GridRectangle := ⟨76, 77, 100, 102⟩

theorem checked321 : quarticRectangleCheck TrigTable.entry input rectangle321 = true := by
  decide +kernel

def rectangle322 : GridRectangle := ⟨77, 78, 100, 102⟩

theorem checked322 : quarticRectangleCheck TrigTable.entry input rectangle322 = true := by
  decide +kernel

def rectangle323 : GridRectangle := ⟨67, 68, 116, 118⟩

theorem checked323 : quarticRectangleCheck TrigTable.entry input rectangle323 = true := by
  decide +kernel

def rectangle324 : GridRectangle := ⟨66, 67, 118, 120⟩

theorem checked324 : quarticRectangleCheck TrigTable.entry input rectangle324 = true := by
  decide +kernel

def rectangle325 : GridRectangle := ⟨67, 68, 118, 120⟩

theorem checked325 : quarticRectangleCheck TrigTable.entry input rectangle325 = true := by
  decide +kernel

def rectangle326 : GridRectangle := ⟨69, 70, 112, 114⟩

theorem checked326 : quarticRectangleCheck TrigTable.entry input rectangle326 = true := by
  decide +kernel

def rectangle327 : GridRectangle := ⟨65, 66, 122, 124⟩

theorem checked327 : quarticRectangleCheck TrigTable.entry input rectangle327 = true := by
  decide +kernel

def rectangle328 : GridRectangle := ⟨65, 66, 124, 126⟩

theorem checked328 : quarticRectangleCheck TrigTable.entry input rectangle328 = true := by
  decide +kernel

def rectangle329 : GridRectangle := ⟨65, 66, 126, 128⟩

theorem checked329 : quarticRectangleCheck TrigTable.entry input rectangle329 = true := by
  decide +kernel

def rectangle330 : GridRectangle := ⟨101, 102, 76, 78⟩

theorem checked330 : quarticRectangleCheck TrigTable.entry input rectangle330 = true := by
  decide +kernel

def rectangle331 : GridRectangle := ⟨105, 106, 74, 76⟩

theorem checked331 : quarticRectangleCheck TrigTable.entry input rectangle331 = true := by
  decide +kernel

def rectangle332 : GridRectangle := ⟨109, 110, 72, 74⟩

theorem checked332 : quarticRectangleCheck TrigTable.entry input rectangle332 = true := by
  decide +kernel

def rectangle333 : GridRectangle := ⟨123, 124, 68, 70⟩

theorem checked333 : quarticRectangleCheck TrigTable.entry input rectangle333 = true := by
  decide +kernel

def rectangle334 : GridRectangle := ⟨124, 125, 122, 124⟩

theorem checked334 : quarticRectangleCheck TrigTable.entry input rectangle334 = true := by
  decide +kernel

def rectangle335 : GridRectangle := ⟨125, 126, 122, 124⟩

theorem checked335 : quarticRectangleCheck TrigTable.entry input rectangle335 = true := by
  decide +kernel

def rectangle336 : GridRectangle := ⟨126, 127, 120, 122⟩

theorem checked336 : quarticRectangleCheck TrigTable.entry input rectangle336 = true := by
  decide +kernel

def rectangle337 : GridRectangle := ⟨127, 128, 120, 122⟩

theorem checked337 : quarticRectangleCheck TrigTable.entry input rectangle337 = true := by
  decide +kernel

def rectangle338 : GridRectangle := ⟨124, 125, 124, 126⟩

theorem checked338 : quarticRectangleCheck TrigTable.entry input rectangle338 = true := by
  decide +kernel

def rectangle339 : GridRectangle := ⟨125, 126, 124, 126⟩

theorem checked339 : quarticRectangleCheck TrigTable.entry input rectangle339 = true := by
  decide +kernel

def rectangle340 : GridRectangle := ⟨124, 125, 126, 128⟩

theorem checked340 : quarticRectangleCheck TrigTable.entry input rectangle340 = true := by
  decide +kernel

def rectangle341 : GridRectangle := ⟨125, 126, 126, 128⟩

theorem checked341 : quarticRectangleCheck TrigTable.entry input rectangle341 = true := by
  decide +kernel

def rectangle342 : GridRectangle := ⟨65, 66, 128, 130⟩

theorem checked342 : quarticRectangleCheck TrigTable.entry input rectangle342 = true := by
  decide +kernel

def rectangle343 : GridRectangle := ⟨65, 66, 130, 132⟩

theorem checked343 : quarticRectangleCheck TrigTable.entry input rectangle343 = true := by
  decide +kernel

def rectangle344 : GridRectangle := ⟨67, 68, 134, 136⟩

theorem checked344 : quarticRectangleCheck TrigTable.entry input rectangle344 = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P110
