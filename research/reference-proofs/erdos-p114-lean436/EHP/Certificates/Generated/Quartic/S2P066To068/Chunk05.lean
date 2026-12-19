module

public import EHP.Certificates.Generated.Quartic.S2P066To068.Chunk04
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P066To068

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle320 : GridRectangle := ⟨160, 162, 106, 108⟩

theorem checked320 : quarticRectangleCheck TrigTable.entry input rectangle320 = true := by
  decide +kernel

def rectangle321 : GridRectangle := ⟨164, 166, 110, 112⟩

theorem checked321 : quarticRectangleCheck TrigTable.entry input rectangle321 = true := by
  decide +kernel

def rectangle322 : GridRectangle := ⟨166, 168, 114, 116⟩

theorem checked322 : quarticRectangleCheck TrigTable.entry input rectangle322 = true := by
  decide +kernel

def rectangle323 : GridRectangle := ⟨216, 218, 126, 128⟩

theorem checked323 : quarticRectangleCheck TrigTable.entry input rectangle323 = true := by
  decide +kernel

def rectangle324 : GridRectangle := ⟨218, 220, 126, 128⟩

theorem checked324 : quarticRectangleCheck TrigTable.entry input rectangle324 = true := by
  decide +kernel

def rectangle325 : GridRectangle := ⟨128, 130, 140, 142⟩

theorem checked325 : quarticRectangleCheck TrigTable.entry input rectangle325 = true := by
  decide +kernel

def rectangle326 : GridRectangle := ⟨130, 132, 140, 142⟩

theorem checked326 : quarticRectangleCheck TrigTable.entry input rectangle326 = true := by
  decide +kernel

def rectangle327 : GridRectangle := ⟨130, 132, 142, 144⟩

theorem checked327 : quarticRectangleCheck TrigTable.entry input rectangle327 = true := by
  decide +kernel

def rectangle328 : GridRectangle := ⟨132, 134, 140, 142⟩

theorem checked328 : quarticRectangleCheck TrigTable.entry input rectangle328 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P066To068
