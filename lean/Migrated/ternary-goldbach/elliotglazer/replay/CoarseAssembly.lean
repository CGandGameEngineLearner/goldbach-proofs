import MinorOnly
import PracticalRoute
import FlexibleRows
open TernaryGoldbach GoldbachEnergy GoldbachBoxes
namespace GoldbachFinite

def slab00Numbers : Prop :=
  ∀ i, i<Coarse.Slab00.rows.size → Box.withMesh Coarse.Slab00.desc (Coarse.Slab00.rows[i]!) (Coarse.Slab00.meshSize[i]!)

def slab01Numbers : Prop :=
  ∀ i, i<Coarse.Slab01.rows.size → Box.withMesh Coarse.Slab01.desc (Coarse.Slab01.rows[i]!) (Coarse.Slab01.meshSize[i]!)

def slab02Numbers : Prop :=
  ∀ i, i<Coarse.Slab02.rows.size → Box.withMesh Coarse.Slab02.desc (Coarse.Slab02.rows[i]!) (Coarse.Slab02.meshSize[i]!)

def slab03Numbers : Prop :=
  ∀ i, i<Coarse.Slab03.rows.size → Box.withMesh Coarse.Slab03.desc (Coarse.Slab03.rows[i]!) (Coarse.Slab03.meshSize[i]!)

def slab04Numbers : Prop :=
  ∀ i, i<Coarse.Slab04.rows.size → Box.withMesh Coarse.Slab04.desc (Coarse.Slab04.rows[i]!) (Coarse.Slab04.meshSize[i]!)

def slab05Numbers : Prop :=
  ∀ i, i<Coarse.Slab05.rows.size → Box.withMesh Coarse.Slab05.desc (Coarse.Slab05.rows[i]!) (Coarse.Slab05.meshSize[i]!)

def slab06Numbers : Prop :=
  ∀ i, i<Coarse.Slab06.rows.size → Box.withMesh Coarse.Slab06.desc (Coarse.Slab06.rows[i]!) (Coarse.Slab06.meshSize[i]!)

def slab07Numbers : Prop :=
  ∀ i, i<Coarse.Slab07.rows.size → Box.withMesh Coarse.Slab07.desc (Coarse.Slab07.rows[i]!) (Coarse.Slab07.meshSize[i]!)

def slab08Numbers : Prop :=
  ∀ i, i<Coarse.Slab08.rows.size → Box.withMesh Coarse.Slab08.desc (Coarse.Slab08.rows[i]!) (Coarse.Slab08.meshSize[i]!)

def slab09Numbers : Prop :=
  ∀ i, i<Coarse.Slab09.rows.size → Box.withMesh Coarse.Slab09.desc (Coarse.Slab09.rows[i]!) (Coarse.Slab09.meshSize[i]!)

def slab10Numbers : Prop :=
  ∀ i, i<Coarse.Slab10.rows.size → Box.withMesh Coarse.Slab10.desc (Coarse.Slab10.rows[i]!) (Coarse.Slab10.meshSize[i]!)

def slab11Numbers : Prop :=
  ∀ i, i<Coarse.Slab11.rows.size → Box.withMesh Coarse.Slab11.desc (Coarse.Slab11.rows[i]!) (Coarse.Slab11.meshSize[i]!)

def slab12Numbers : Prop :=
  ∀ i, i<Coarse.Slab12.rows.size → Box.withMesh Coarse.Slab12.desc (Coarse.Slab12.rows[i]!) (Coarse.Slab12.meshSize[i]!)

def slab13Numbers : Prop :=
  ∀ i, i<Coarse.Slab13.rows.size → Box.withMesh Coarse.Slab13.desc (Coarse.Slab13.rows[i]!) (Coarse.Slab13.meshSize[i]!)

def slab14Numbers : Prop :=
  ∀ i, i<Coarse.Slab14.rows.size → Box.withMesh Coarse.Slab14.desc (Coarse.Slab14.rows[i]!) (Coarse.Slab14.meshSize[i]!)

def slab15Numbers : Prop :=
  ∀ i, i<Coarse.Slab15.rows.size → Box.withMesh Coarse.Slab15.desc (Coarse.Slab15.rows[i]!) (Coarse.Slab15.meshSize[i]!)

def slab16Numbers : Prop :=
  ∀ i, i<Coarse.Slab16.rows.size → Box.withMesh Coarse.Slab16.desc (Coarse.Slab16.rows[i]!) (Coarse.Slab16.meshSize[i]!)

theorem ternary_of_priced_rows (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2)
    (bg : BinaryGoldbachUpTo 564383557524)
    (r00 : slab00Numbers)
    (r01 : slab01Numbers)
    (r02 : slab02Numbers)
    (r03 : slab03Numbers)
    (r04 : slab04Numbers)
    (r05 : slab05Numbers)
    (r06 : slab06Numbers)
    (r07 : slab07Numbers)
    (r08 : slab08Numbers)
    (r09 : slab09Numbers)
    (r10 : slab10Numbers)
    (r11 : slab11Numbers)
    (r12 : slab12Numbers)
    (r13 : slab13Numbers)
    (r14 : slab14Numbers)
    (r15 : slab15Numbers)
    (r16 : slab16Numbers)
    : Statement := by
  apply ternary_of_bounded_minor rh grh bg
  intro n _ hn hl
  apply Coarse.bounded_minor_of_rows _ (by exact_mod_cast hn) hl.le
  intro s hs
  simp only [Coarse.allSlabs,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slab_of_meshes Coarse.Slab00.desc (fun j => Coarse.Slab00.meshSize[j]!) r00
  · exact slab_of_meshes Coarse.Slab01.desc (fun j => Coarse.Slab01.meshSize[j]!) r01
  · exact slab_of_meshes Coarse.Slab02.desc (fun j => Coarse.Slab02.meshSize[j]!) r02
  · exact slab_of_meshes Coarse.Slab03.desc (fun j => Coarse.Slab03.meshSize[j]!) r03
  · exact slab_of_meshes Coarse.Slab04.desc (fun j => Coarse.Slab04.meshSize[j]!) r04
  · exact slab_of_meshes Coarse.Slab05.desc (fun j => Coarse.Slab05.meshSize[j]!) r05
  · exact slab_of_meshes Coarse.Slab06.desc (fun j => Coarse.Slab06.meshSize[j]!) r06
  · exact slab_of_meshes Coarse.Slab07.desc (fun j => Coarse.Slab07.meshSize[j]!) r07
  · exact slab_of_meshes Coarse.Slab08.desc (fun j => Coarse.Slab08.meshSize[j]!) r08
  · exact slab_of_meshes Coarse.Slab09.desc (fun j => Coarse.Slab09.meshSize[j]!) r09
  · exact slab_of_meshes Coarse.Slab10.desc (fun j => Coarse.Slab10.meshSize[j]!) r10
  · exact slab_of_meshes Coarse.Slab11.desc (fun j => Coarse.Slab11.meshSize[j]!) r11
  · exact slab_of_meshes Coarse.Slab12.desc (fun j => Coarse.Slab12.meshSize[j]!) r12
  · exact slab_of_meshes Coarse.Slab13.desc (fun j => Coarse.Slab13.meshSize[j]!) r13
  · exact slab_of_meshes Coarse.Slab14.desc (fun j => Coarse.Slab14.meshSize[j]!) r14
  · exact slab_of_meshes Coarse.Slab15.desc (fun j => Coarse.Slab15.meshSize[j]!) r15
  · exact slab_of_meshes Coarse.Slab16.desc (fun j => Coarse.Slab16.meshSize[j]!) r16

#print axioms ternary_of_priced_rows
end GoldbachFinite
