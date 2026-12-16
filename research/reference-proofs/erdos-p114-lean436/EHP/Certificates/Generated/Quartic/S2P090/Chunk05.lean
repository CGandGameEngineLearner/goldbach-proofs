module

public import EHP.Certificates.Generated.Quartic.S2P090.Chunk04
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P090

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle320 : GridRectangle := ⟨170, 172, 136, 138⟩

theorem checked320 : quarticRectangleCheck TrigTable.entry input rectangle320 = true := by
  decide +kernel

def rectangle321 : GridRectangle := ⟨178, 180, 128, 130⟩

theorem checked321 : quarticRectangleCheck TrigTable.entry input rectangle321 = true := by
  decide +kernel

def rectangle322 : GridRectangle := ⟨178, 180, 130, 132⟩

theorem checked322 : quarticRectangleCheck TrigTable.entry input rectangle322 = true := by
  decide +kernel

def rectangle323 : GridRectangle := ⟨176, 178, 132, 134⟩

theorem checked323 : quarticRectangleCheck TrigTable.entry input rectangle323 = true := by
  decide +kernel

def rectangle324 : GridRectangle := ⟨188, 190, 142, 144⟩

theorem checked324 : quarticRectangleCheck TrigTable.entry input rectangle324 = true := by
  decide +kernel

def rectangle325 : GridRectangle := ⟨190, 192, 142, 144⟩

theorem checked325 : quarticRectangleCheck TrigTable.entry input rectangle325 = true := by
  decide +kernel

def rectangle326 : GridRectangle := ⟨186, 188, 144, 146⟩

theorem checked326 : quarticRectangleCheck TrigTable.entry input rectangle326 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P090
