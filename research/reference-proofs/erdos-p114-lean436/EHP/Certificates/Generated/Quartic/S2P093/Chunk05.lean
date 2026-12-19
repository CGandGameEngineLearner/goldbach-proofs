module

public import EHP.Certificates.Generated.Quartic.S2P093.Chunk04
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P093

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle320 : GridRectangle := ⟨190, 192, 148, 150⟩

theorem checked320 : quarticRectangleCheck TrigTable.entry input rectangle320 = true := by
  decide +kernel

def rectangle321 : GridRectangle := ⟨192, 194, 142, 144⟩

theorem checked321 : quarticRectangleCheck TrigTable.entry input rectangle321 = true := by
  decide +kernel

def rectangle322 : GridRectangle := ⟨194, 196, 140, 142⟩

theorem checked322 : quarticRectangleCheck TrigTable.entry input rectangle322 = true := by
  decide +kernel

def rectangle323 : GridRectangle := ⟨194, 196, 142, 144⟩

theorem checked323 : quarticRectangleCheck TrigTable.entry input rectangle323 = true := by
  decide +kernel

def rectangle324 : GridRectangle := ⟨198, 200, 138, 140⟩

theorem checked324 : quarticRectangleCheck TrigTable.entry input rectangle324 = true := by
  decide +kernel

def rectangle325 : GridRectangle := ⟨196, 198, 140, 142⟩

theorem checked325 : quarticRectangleCheck TrigTable.entry input rectangle325 = true := by
  decide +kernel

def rectangle326 : GridRectangle := ⟨196, 198, 142, 144⟩

theorem checked326 : quarticRectangleCheck TrigTable.entry input rectangle326 = true := by
  decide +kernel

def rectangle327 : GridRectangle := ⟨200, 202, 138, 140⟩

theorem checked327 : quarticRectangleCheck TrigTable.entry input rectangle327 = true := by
  decide +kernel

def rectangle328 : GridRectangle := ⟨202, 204, 136, 138⟩

theorem checked328 : quarticRectangleCheck TrigTable.entry input rectangle328 = true := by
  decide +kernel

def rectangle329 : GridRectangle := ⟨202, 204, 138, 140⟩

theorem checked329 : quarticRectangleCheck TrigTable.entry input rectangle329 = true := by
  decide +kernel

def rectangle330 : GridRectangle := ⟨204, 206, 136, 138⟩

theorem checked330 : quarticRectangleCheck TrigTable.entry input rectangle330 = true := by
  decide +kernel

def rectangle331 : GridRectangle := ⟨204, 206, 138, 140⟩

theorem checked331 : quarticRectangleCheck TrigTable.entry input rectangle331 = true := by
  decide +kernel

def rectangle332 : GridRectangle := ⟨192, 194, 148, 150⟩

theorem checked332 : quarticRectangleCheck TrigTable.entry input rectangle332 = true := by
  decide +kernel

def rectangle333 : GridRectangle := ⟨194, 196, 148, 150⟩

theorem checked333 : quarticRectangleCheck TrigTable.entry input rectangle333 = true := by
  decide +kernel

def rectangle334 : GridRectangle := ⟨196, 198, 148, 150⟩

theorem checked334 : quarticRectangleCheck TrigTable.entry input rectangle334 = true := by
  decide +kernel

def rectangle335 : GridRectangle := ⟨202, 204, 144, 146⟩

theorem checked335 : quarticRectangleCheck TrigTable.entry input rectangle335 = true := by
  decide +kernel

def rectangle336 : GridRectangle := ⟨202, 204, 146, 148⟩

theorem checked336 : quarticRectangleCheck TrigTable.entry input rectangle336 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P093
