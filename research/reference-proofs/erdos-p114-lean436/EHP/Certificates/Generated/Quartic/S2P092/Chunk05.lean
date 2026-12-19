module

public import EHP.Certificates.Generated.Quartic.S2P092.Chunk04
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P092

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle320 : GridRectangle := ⟨168, 170, 138, 140⟩

theorem checked320 : quarticRectangleCheck TrigTable.entry input rectangle320 = true := by
  decide +kernel

def rectangle321 : GridRectangle := ⟨170, 172, 136, 138⟩

theorem checked321 : quarticRectangleCheck TrigTable.entry input rectangle321 = true := by
  decide +kernel

def rectangle322 : GridRectangle := ⟨172, 174, 136, 138⟩

theorem checked322 : quarticRectangleCheck TrigTable.entry input rectangle322 = true := by
  decide +kernel

def rectangle323 : GridRectangle := ⟨176, 178, 132, 134⟩

theorem checked323 : quarticRectangleCheck TrigTable.entry input rectangle323 = true := by
  decide +kernel

def rectangle324 : GridRectangle := ⟨190, 192, 142, 144⟩

theorem checked324 : quarticRectangleCheck TrigTable.entry input rectangle324 = true := by
  decide +kernel

def rectangle325 : GridRectangle := ⟨186, 188, 146, 148⟩

theorem checked325 : quarticRectangleCheck TrigTable.entry input rectangle325 = true := by
  decide +kernel

def rectangle326 : GridRectangle := ⟨186, 188, 148, 150⟩

theorem checked326 : quarticRectangleCheck TrigTable.entry input rectangle326 = true := by
  decide +kernel

def rectangle327 : GridRectangle := ⟨188, 190, 144, 146⟩

theorem checked327 : quarticRectangleCheck TrigTable.entry input rectangle327 = true := by
  decide +kernel

def rectangle328 : GridRectangle := ⟨188, 190, 146, 148⟩

theorem checked328 : quarticRectangleCheck TrigTable.entry input rectangle328 = true := by
  decide +kernel

def rectangle329 : GridRectangle := ⟨190, 192, 144, 146⟩

theorem checked329 : quarticRectangleCheck TrigTable.entry input rectangle329 = true := by
  decide +kernel

def rectangle330 : GridRectangle := ⟨190, 192, 146, 148⟩

theorem checked330 : quarticRectangleCheck TrigTable.entry input rectangle330 = true := by
  decide +kernel

def rectangle331 : GridRectangle := ⟨188, 190, 148, 150⟩

theorem checked331 : quarticRectangleCheck TrigTable.entry input rectangle331 = true := by
  decide +kernel

def rectangle332 : GridRectangle := ⟨190, 192, 148, 150⟩

theorem checked332 : quarticRectangleCheck TrigTable.entry input rectangle332 = true := by
  decide +kernel

def rectangle333 : GridRectangle := ⟨192, 194, 140, 142⟩

theorem checked333 : quarticRectangleCheck TrigTable.entry input rectangle333 = true := by
  decide +kernel

def rectangle334 : GridRectangle := ⟨192, 194, 142, 144⟩

theorem checked334 : quarticRectangleCheck TrigTable.entry input rectangle334 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P092
