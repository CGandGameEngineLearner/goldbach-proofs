import RootPhase141
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)



open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm


open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

def RootRelations (H : Square m) : Prop :=
  H.PosDef ∧ ∀ (a : Weight r) (x : ℂ → GLPoints m ℂ), RootMap D.target (neutral B) a x →
    ∃ y : ℂ → GLPoints m ℂ, RootMap D.target (neutral B) (-a) y ∧
      ∀ g, (move (outer C g) (velocity x))ᴴ * H = H * move (outer C g) (velocity y)

theorem pos_add (H : Square m) (h : H.PosDef) (U : GLPoints m ℂ) :
    (H + U.valᴴ * H * U.val).PosDef := by
  apply h.add
  apply h.conjTranspose_mul_mul_same
  intro x y e
  simpa [Matrix.mulVec_mulVec] using congrArg (fun z => (U⁻¹).val *ᵥ z) e

theorem root_average (h : ∃ H, RootRelations C H) :
    ∃ H, RootRelations C H ∧ ∀ t, Phase t → D.target.t t ∈ isometries H := by
  refine phase_fixed D.target (RootRelations C) h ?_
  intro H t hh ht
  refine ⟨pos_add H hh.1 (D.target.t t),?_⟩
  intro a x hx
  obtain ⟨y,hy,he⟩ := hh.2 a x hx
  refine ⟨y,hy,fun g => ?_⟩
  rw [Matrix.mul_add,Matrix.add_mul,he g,phase_moved C hx hy t ht g H (he g)]

theorem compact_of_relations (h : ∃ H, RootRelations C H) : CompactPinning C := by
  obtain ⟨H,hH,ht⟩ := root_average C h
  apply compact_of_form Matrix.toLinAlgEquiv'.symm C H
  refine ⟨hH.1,fun t => ?_,?_⟩
  · rw [standard_matrix,standard_matrix]
    exact torus_hermitian H ht t
  intro a x hx z
  obtain ⟨y,hy,he⟩ := hH.2 a x hx
  refine ⟨y,star z,hy,fun g => ?_⟩
  rw [standard_matrix,standard_matrix]
  exact moved_pair hx hy (outer C g) H (he g) z

#print axioms compact_of_relations
