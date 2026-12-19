module

public import EHP.Certificates.Generated.Quartic.S1P090To092.Chunk04
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P090To092

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle320 : GridRectangle := ⟨118, 120, 158, 160⟩

theorem checked320 : quarticRectangleCheck TrigTable.entry input rectangle320 = true := by
  decide +kernel

def rectangle321 : GridRectangle := ⟨120, 122, 154, 156⟩

theorem checked321 : quarticRectangleCheck TrigTable.entry input rectangle321 = true := by
  decide +kernel

def rectangle322 : GridRectangle := ⟨122, 124, 154, 156⟩

theorem checked322 : quarticRectangleCheck TrigTable.entry input rectangle322 = true := by
  decide +kernel

def rectangle323 : GridRectangle := ⟨124, 126, 154, 156⟩

theorem checked323 : quarticRectangleCheck TrigTable.entry input rectangle323 = true := by
  decide +kernel

def rectangle324 : GridRectangle := ⟨126, 128, 154, 156⟩

theorem checked324 : quarticRectangleCheck TrigTable.entry input rectangle324 = true := by
  decide +kernel

def rectangle325 : GridRectangle := ⟨108, 110, 160, 162⟩

theorem checked325 : quarticRectangleCheck TrigTable.entry input rectangle325 = true := by
  decide +kernel

def rectangle326 : GridRectangle := ⟨108, 110, 162, 164⟩

theorem checked326 : quarticRectangleCheck TrigTable.entry input rectangle326 = true := by
  decide +kernel

def rectangle327 : GridRectangle := ⟨110, 112, 160, 162⟩

theorem checked327 : quarticRectangleCheck TrigTable.entry input rectangle327 = true := by
  decide +kernel

def rectangle328 : GridRectangle := ⟨110, 112, 162, 164⟩

theorem checked328 : quarticRectangleCheck TrigTable.entry input rectangle328 = true := by
  decide +kernel

def rectangle329 : GridRectangle := ⟨110, 112, 164, 166⟩

theorem checked329 : quarticRectangleCheck TrigTable.entry input rectangle329 = true := by
  decide +kernel

def rectangle330 : GridRectangle := ⟨112, 114, 164, 166⟩

theorem checked330 : quarticRectangleCheck TrigTable.entry input rectangle330 = true := by
  decide +kernel

def rectangle331 : GridRectangle := ⟨114, 116, 164, 166⟩

theorem checked331 : quarticRectangleCheck TrigTable.entry input rectangle331 = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P090To092
