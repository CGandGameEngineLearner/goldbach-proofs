import Fibers180
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {W Δ : Type} [Group W] [Group Δ] [TopologicalSpace W] {n : ℕ}
  {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  (D : WeilFrame W) (φ : W →* Δ)
  (A : (Fin n → W) →* End ℂ V) (B : (Fin n → Δ) →* End ℂ U)

variable {E K : Type} [Field E] [NormedField K] [IsAlgClosed K] [IsUltrametricDist K]
  [CompleteSpace K]

structure GeometricWindow (E K : Type) [Field E] [NormedField K] [IsAlgClosed K]
    [IsUltrametricDist K] [CompleteSpace K] where
  X : Type
  diagonal : X
  overlap : X → X → Prop
  matrix : X → V →ₗ[ℂ] U
  piece : ∀ x y, overlap x y → Annulus.Family E K
  path : ∀ x y (h : overlap x y), (piece x y h).Space → X
  ends : ∀ x y (h : overlap x y), ∃ a b, path x y h a = x ∧ path x y h b = y
  sections : ∀ x y (h : overlap x y) (v : V) (l : U →ₗ[ℂ] ℂ),
    (piece x y h).Section (fun z => l (matrix (path x y h z) v))
  inertia : ∀ (j : Fin n) (a : D.degree.ker), ∃ x, Relation.EqvGen overlap diagonal x ∧
    ∀ v, matrix x (A (atSlot j a.val) v) = B (atSlot j (φ a.val)) (matrix x v)
  rotation : ∀ j : Fin n, ∃ x, Relation.EqvGen overlap diagonal x ∧
    ∀ v, matrix x (A (atSlot j D.frob) v) = B (atSlot j (φ D.frob)) (matrix x v)

variable {D φ A B} (c : GeometricWindow D φ A B E K)


def GeometricWindow.window : SlotWindow D φ A B where
  X := c.X
  diagonal := c.diagonal
  overlap := c.overlap
  matrix := c.matrix
  inertia := c.inertia
  rotation := c.rotation
  constant := by
    intro x y h v l
    obtain ⟨a,b,ha,hb⟩ := c.ends x y h
    have hh := Annulus.Family.Section.constant _ (c.sections x y h v l) a b
    simpa only [ha,hb] using hh

theorem GeometricWindow.compare (g : Fin n → W) (v : V) :
    c.matrix c.diagonal (A g v) = B (φ ∘ g) (c.matrix c.diagonal v) :=
  c.window.compare g v
#print axioms GeometricWindow.compare
