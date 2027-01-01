import SlotIntertwining
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {W Δ : Type} [Group W] [Group Δ] [TopologicalSpace W] {n : ℕ}
  {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  (D : WeilFrame W) (φ : W →* Δ)
  (A : (Fin n → W) →* End ℂ V) (B : (Fin n → Δ) →* End ℂ U)

structure SlotWindow where
  X : Type
  diagonal : X
  overlap : X → X → Prop
  matrix : X → V →ₗ[ℂ] U
  constant : ∀ x y, overlap x y → ∀ v, ∀ l : U →ₗ[ℂ] ℂ, l (matrix x v) = l (matrix y v)
  inertia : ∀ (j : Fin n) (a : D.degree.ker), ∃ x, Relation.EqvGen overlap diagonal x ∧
    ∀ v, matrix x (A (atSlot j a.val) v) = B (atSlot j (φ a.val)) (matrix x v)
  rotation : ∀ j : Fin n, ∃ x, Relation.EqvGen overlap diagonal x ∧
    ∀ v, matrix x (A (atSlot j D.frob) v) = B (atSlot j (φ D.frob)) (matrix x v)

variable {D φ A B} (c : SlotWindow D φ A B)

theorem SlotWindow.equal {x y : c.X} (h : Relation.EqvGen c.overlap x y) :
    c.matrix x = c.matrix y := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jk => exact ih.trans jk
  | rel x y hxy =>
    apply LinearMap.ext
    intro v
    by_contra hne
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ (sub_ne_zero.mpr hne)
    rw [map_sub,c.constant x y hxy v l,sub_self] at hl
    exact zero_ne_one hl

theorem SlotWindow.compare (g : Fin n → W) (v : V) :
    c.matrix c.diagonal (A g v) = B (φ ∘ g) (c.matrix c.diagonal v) := by
  apply slots_intertwine D A (B.comp (onTuple φ)) (c.matrix c.diagonal) _ _ g v
  · intro j a u
    obtain ⟨x,hx,e⟩ := c.inertia j a
    rw [c.equal hx,MonoidHom.comp_apply,tuple_slot]
    exact e u
  · intro j u
    obtain ⟨x,hx,e⟩ := c.rotation j
    rw [c.equal hx,MonoidHom.comp_apply,tuple_slot]
    exact e u
