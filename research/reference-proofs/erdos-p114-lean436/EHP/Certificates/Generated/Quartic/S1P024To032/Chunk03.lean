module

public import EHP.Certificates.Generated.Quartic.S1P024To032.Chunk02
public import EHP.Certificates.Generated.Trig.Table

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P024To032

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rectangle192 : GridRectangle := ⟨184, 188, 116, 120⟩

theorem checked192 : quarticRectangleCheck TrigTable.entry input rectangle192 = true := by
  decide +kernel

def rectangle193 : GridRectangle := ⟨128, 132, 152, 156⟩

theorem checked193 : quarticRectangleCheck TrigTable.entry input rectangle193 = true := by
  decide +kernel

def rectangle194 : GridRectangle := ⟨128, 132, 156, 160⟩

theorem checked194 : quarticRectangleCheck TrigTable.entry input rectangle194 = true := by
  decide +kernel

def rectangle195 : GridRectangle := ⟨132, 136, 152, 156⟩

theorem checked195 : quarticRectangleCheck TrigTable.entry input rectangle195 = true := by
  decide +kernel

def rectangle196 : GridRectangle := ⟨132, 136, 156, 160⟩

theorem checked196 : quarticRectangleCheck TrigTable.entry input rectangle196 = true := by
  decide +kernel

def rectangle197 : GridRectangle := ⟨136, 140, 156, 160⟩

theorem checked197 : quarticRectangleCheck TrigTable.entry input rectangle197 = true := by
  decide +kernel

def rectangle198 : GridRectangle := ⟨140, 144, 156, 160⟩

theorem checked198 : quarticRectangleCheck TrigTable.entry input rectangle198 = true := by
  decide +kernel

def rectangle199 : GridRectangle := ⟨144, 148, 128, 132⟩

theorem checked199 : quarticRectangleCheck TrigTable.entry input rectangle199 = true := by
  decide +kernel

def rectangle200 : GridRectangle := ⟨148, 152, 128, 132⟩

theorem checked200 : quarticRectangleCheck TrigTable.entry input rectangle200 = true := by
  decide +kernel

def rectangle201 : GridRectangle := ⟨148, 152, 132, 136⟩

theorem checked201 : quarticRectangleCheck TrigTable.entry input rectangle201 = true := by
  decide +kernel

def rectangle202 : GridRectangle := ⟨156, 160, 136, 140⟩

theorem checked202 : quarticRectangleCheck TrigTable.entry input rectangle202 = true := by
  decide +kernel

def rectangle203 : GridRectangle := ⟨128, 132, 184, 188⟩

theorem checked203 : quarticRectangleCheck TrigTable.entry input rectangle203 = true := by
  decide +kernel

def rectangle204 : GridRectangle := ⟨132, 136, 184, 188⟩

theorem checked204 : quarticRectangleCheck TrigTable.entry input rectangle204 = true := by
  decide +kernel

def rectangle205 : GridRectangle := ⟨136, 140, 184, 188⟩

theorem checked205 : quarticRectangleCheck TrigTable.entry input rectangle205 = true := by
  decide +kernel

def rectangle206 : GridRectangle := ⟨144, 148, 160, 164⟩

theorem checked206 : quarticRectangleCheck TrigTable.entry input rectangle206 = true := by
  decide +kernel

def rectangle207 : GridRectangle := ⟨144, 148, 164, 168⟩

theorem checked207 : quarticRectangleCheck TrigTable.entry input rectangle207 = true := by
  decide +kernel

def rectangle208 : GridRectangle := ⟨148, 152, 164, 168⟩

theorem checked208 : quarticRectangleCheck TrigTable.entry input rectangle208 = true := by
  decide +kernel

def rectangle209 : GridRectangle := ⟨152, 156, 164, 168⟩

theorem checked209 : quarticRectangleCheck TrigTable.entry input rectangle209 = true := by
  decide +kernel

def rectangle210 : GridRectangle := ⟨152, 156, 168, 172⟩

theorem checked210 : quarticRectangleCheck TrigTable.entry input rectangle210 = true := by
  decide +kernel

def rectangle211 : GridRectangle := ⟨152, 156, 172, 176⟩

theorem checked211 : quarticRectangleCheck TrigTable.entry input rectangle211 = true := by
  decide +kernel

def rectangle212 : GridRectangle := ⟨148, 152, 176, 180⟩

theorem checked212 : quarticRectangleCheck TrigTable.entry input rectangle212 = true := by
  decide +kernel

def rectangle213 : GridRectangle := ⟨160, 164, 136, 140⟩

theorem checked213 : quarticRectangleCheck TrigTable.entry input rectangle213 = true := by
  decide +kernel

def rectangle214 : GridRectangle := ⟨160, 164, 140, 144⟩

theorem checked214 : quarticRectangleCheck TrigTable.entry input rectangle214 = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P024To032
