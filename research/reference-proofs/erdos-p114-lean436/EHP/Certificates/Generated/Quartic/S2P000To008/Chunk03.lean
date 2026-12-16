module

public import EHP.Certificates.Generated.Quartic.S2P000To008.Chunk02
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P000To008

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle192 : GridRectangle := ⟨172, 176, 160, 164⟩

theorem checked192 : quarticRectangleCheck TrigTable.entry input rectangle192 = true := by
  decide +kernel

def rectangle193 : GridRectangle := ⟨176, 180, 160, 164⟩

theorem checked193 : quarticRectangleCheck TrigTable.entry input rectangle193 = true := by
  decide +kernel

def rectangle194 : GridRectangle := ⟨180, 184, 160, 164⟩

theorem checked194 : quarticRectangleCheck TrigTable.entry input rectangle194 = true := by
  decide +kernel

def rectangle195 : GridRectangle := ⟨204, 208, 128, 132⟩

theorem checked195 : quarticRectangleCheck TrigTable.entry input rectangle195 = true := by
  decide +kernel

def rectangle196 : GridRectangle := ⟨204, 208, 132, 136⟩

theorem checked196 : quarticRectangleCheck TrigTable.entry input rectangle196 = true := by
  decide +kernel

def rectangle197 : GridRectangle := ⟨192, 196, 152, 156⟩

theorem checked197 : quarticRectangleCheck TrigTable.entry input rectangle197 = true := by
  decide +kernel

def rectangle198 : GridRectangle := ⟨200, 204, 144, 148⟩

theorem checked198 : quarticRectangleCheck TrigTable.entry input rectangle198 = true := by
  decide +kernel

def rectangle199 : GridRectangle := ⟨204, 208, 144, 148⟩

theorem checked199 : quarticRectangleCheck TrigTable.entry input rectangle199 = true := by
  decide +kernel

def rectangle200 : GridRectangle := ⟨208, 212, 128, 132⟩

theorem checked200 : quarticRectangleCheck TrigTable.entry input rectangle200 = true := by
  decide +kernel

def rectangle201 : GridRectangle := ⟨208, 212, 132, 136⟩

theorem checked201 : quarticRectangleCheck TrigTable.entry input rectangle201 = true := by
  decide +kernel

def rectangle202 : GridRectangle := ⟨208, 212, 136, 140⟩

theorem checked202 : quarticRectangleCheck TrigTable.entry input rectangle202 = true := by
  decide +kernel

def rectangle203 : GridRectangle := ⟨42, 44, 116, 120⟩

theorem checked203 : quarticRectangleCheck TrigTable.entry input rectangle203 = true := by
  decide +kernel

def rectangle204 : GridRectangle := ⟨46, 48, 112, 116⟩

theorem checked204 : quarticRectangleCheck TrigTable.entry input rectangle204 = true := by
  decide +kernel

def rectangle205 : GridRectangle := ⟨40, 42, 120, 124⟩

theorem checked205 : quarticRectangleCheck TrigTable.entry input rectangle205 = true := by
  decide +kernel

def rectangle206 : GridRectangle := ⟨42, 44, 120, 124⟩

theorem checked206 : quarticRectangleCheck TrigTable.entry input rectangle206 = true := by
  decide +kernel

def rectangle207 : GridRectangle := ⟨40, 42, 124, 128⟩

theorem checked207 : quarticRectangleCheck TrigTable.entry input rectangle207 = true := by
  decide +kernel

def rectangle208 : GridRectangle := ⟨42, 44, 124, 128⟩

theorem checked208 : quarticRectangleCheck TrigTable.entry input rectangle208 = true := by
  decide +kernel

def rectangle209 : GridRectangle := ⟨44, 46, 124, 128⟩

theorem checked209 : quarticRectangleCheck TrigTable.entry input rectangle209 = true := by
  decide +kernel

def rectangle210 : GridRectangle := ⟨46, 48, 124, 128⟩

theorem checked210 : quarticRectangleCheck TrigTable.entry input rectangle210 = true := by
  decide +kernel

def rectangle211 : GridRectangle := ⟨50, 52, 108, 112⟩

theorem checked211 : quarticRectangleCheck TrigTable.entry input rectangle211 = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P000To008
