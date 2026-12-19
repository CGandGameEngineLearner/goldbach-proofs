module

public import EHP.Certificates.Generated.Quartic.S1P107.Chunk04
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P107

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle320 : GridRectangle := ⟨93, 94, 82, 84⟩

theorem checked320 : quarticRectangleCheck TrigTable.entry input rectangle320 = true := by
  decide +kernel

def rectangle321 : GridRectangle := ⟨95, 96, 80, 82⟩

theorem checked321 : quarticRectangleCheck TrigTable.entry input rectangle321 = true := by
  decide +kernel

def rectangle322 : GridRectangle := ⟨71, 72, 108, 110⟩

theorem checked322 : quarticRectangleCheck TrigTable.entry input rectangle322 = true := by
  decide +kernel

def rectangle323 : GridRectangle := ⟨75, 76, 102, 104⟩

theorem checked323 : quarticRectangleCheck TrigTable.entry input rectangle323 = true := by
  decide +kernel

def rectangle324 : GridRectangle := ⟨79, 80, 96, 98⟩

theorem checked324 : quarticRectangleCheck TrigTable.entry input rectangle324 = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P107
