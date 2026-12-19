module

public import EHP.Certificates.Generated.Quartic.S2P101.Chunk05
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P101

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle384 : GridRectangle := ⟨138, 139, 78, 80⟩

theorem checked384 : quarticRectangleCheck TrigTable.entry input rectangle384 = true := by
  decide +kernel

def rectangle385 : GridRectangle := ⟨146, 147, 82, 84⟩

theorem checked385 : quarticRectangleCheck TrigTable.entry input rectangle385 = true := by
  decide +kernel

def rectangle386 : GridRectangle := ⟨147, 148, 82, 84⟩

theorem checked386 : quarticRectangleCheck TrigTable.entry input rectangle386 = true := by
  decide +kernel

def rectangle387 : GridRectangle := ⟨150, 151, 84, 86⟩

theorem checked387 : quarticRectangleCheck TrigTable.entry input rectangle387 = true := by
  decide +kernel

def rectangle388 : GridRectangle := ⟨158, 159, 90, 92⟩

theorem checked388 : quarticRectangleCheck TrigTable.entry input rectangle388 = true := by
  decide +kernel

def rectangle389 : GridRectangle := ⟨160, 161, 92, 94⟩

theorem checked389 : quarticRectangleCheck TrigTable.entry input rectangle389 = true := by
  decide +kernel

def rectangle390 : GridRectangle := ⟨162, 163, 94, 96⟩

theorem checked390 : quarticRectangleCheck TrigTable.entry input rectangle390 = true := by
  decide +kernel

def rectangle391 : GridRectangle := ⟨164, 165, 96, 98⟩

theorem checked391 : quarticRectangleCheck TrigTable.entry input rectangle391 = true := by
  decide +kernel

def rectangle392 : GridRectangle := ⟨166, 167, 98, 100⟩

theorem checked392 : quarticRectangleCheck TrigTable.entry input rectangle392 = true := by
  decide +kernel

def rectangle393 : GridRectangle := ⟨168, 169, 100, 102⟩

theorem checked393 : quarticRectangleCheck TrigTable.entry input rectangle393 = true := by
  decide +kernel

def rectangle394 : GridRectangle := ⟨170, 171, 102, 104⟩

theorem checked394 : quarticRectangleCheck TrigTable.entry input rectangle394 = true := by
  decide +kernel

def rectangle395 : GridRectangle := ⟨172, 173, 104, 106⟩

theorem checked395 : quarticRectangleCheck TrigTable.entry input rectangle395 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P101
