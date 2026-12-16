module

public import EHP.Certificates.Generated.Quartic.S1P016To024.Chunk02
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P016To024

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle192 : GridRectangle := ⟨140, 144, 116, 120⟩

theorem checked192 : quarticRectangleCheck TrigTable.entry input rectangle192 = true := by
  decide +kernel

def rectangle193 : GridRectangle := ⟨144, 148, 120, 124⟩

theorem checked193 : quarticRectangleCheck TrigTable.entry input rectangle193 = true := by
  decide +kernel

def rectangle194 : GridRectangle := ⟨144, 148, 124, 128⟩

theorem checked194 : quarticRectangleCheck TrigTable.entry input rectangle194 = true := by
  decide +kernel

def rectangle195 : GridRectangle := ⟨160, 164, 76, 80⟩

theorem checked195 : quarticRectangleCheck TrigTable.entry input rectangle195 = true := by
  decide +kernel

def rectangle196 : GridRectangle := ⟨164, 168, 80, 84⟩

theorem checked196 : quarticRectangleCheck TrigTable.entry input rectangle196 = true := by
  decide +kernel

def rectangle197 : GridRectangle := ⟨164, 168, 84, 88⟩

theorem checked197 : quarticRectangleCheck TrigTable.entry input rectangle197 = true := by
  decide +kernel

def rectangle198 : GridRectangle := ⟨176, 180, 100, 104⟩

theorem checked198 : quarticRectangleCheck TrigTable.entry input rectangle198 = true := by
  decide +kernel

def rectangle199 : GridRectangle := ⟨180, 184, 108, 112⟩

theorem checked199 : quarticRectangleCheck TrigTable.entry input rectangle199 = true := by
  decide +kernel

def rectangle200 : GridRectangle := ⟨184, 188, 116, 120⟩

theorem checked200 : quarticRectangleCheck TrigTable.entry input rectangle200 = true := by
  decide +kernel

def rectangle201 : GridRectangle := ⟨128, 132, 152, 156⟩

theorem checked201 : quarticRectangleCheck TrigTable.entry input rectangle201 = true := by
  decide +kernel

def rectangle202 : GridRectangle := ⟨128, 132, 156, 160⟩

theorem checked202 : quarticRectangleCheck TrigTable.entry input rectangle202 = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P016To024
