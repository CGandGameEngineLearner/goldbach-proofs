import FinalRotation142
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

variable (A : TangentForm C)

include A in
theorem compact_of_tangent : CompactPinning C := by
  obtain ⟨H,h,ht⟩ := simple_average A
  let E : End ℂ (Fin m → ℂ) ≃ₐ[ℂ] Square m := Matrix.toLinAlgEquiv'.symm
  have hpos : (finalGram C H).PosDef := pulled_pos E C H h.1
  obtain ⟨P,hp⟩ := hpos.isUnit
  obtain ⟨Q,hq⟩ := gram_factor _ hpos
  refine ⟨E.trans (coordChange Q),?_,?_,?_⟩
  · intro g
    exact change_pair _ _ _ _ hq (pulled_lift E C H g)
  · intro t
    refine ⟨barT t,?_⟩
    have e := final_torus C H ht t
    rw [← standard_matrix,← standard_matrix (D.target.t (barT t))] at e
    exact change_pair _ _ _ _ hq e
  intro a x hx z
  refine ⟨adjRoot P x,star z,all_roots A H h ht P hp hx,?_⟩
  have e := adjRoot_eq P x (star z)
  rw [star_star,hp,← standard_matrix (x z),← standard_matrix (adjRoot P x (star z))] at e
  exact change_pair _ _ _ _ hq e

theorem compact_of_simple (h : Nonempty (CompactPin C)) (hi : IndependentSimple D) :
    CompactPinning C := by
  obtain ⟨X⟩ := h
  exact compact_of_tangent (X.simultaneous hi)

#print axioms compact_of_tangent
#print axioms compact_of_simple
