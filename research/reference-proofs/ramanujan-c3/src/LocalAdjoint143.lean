import LocalRoot143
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

attribute [local instance] analytic analytic_group analytic_t2

theorem fixed_local_adjoint (align : SimpleAlignment C) (form : SimpleVelocity C)
    (L : DualLeviAt C p R) : AdjointBasis L.frame := by
  obtain ⟨H,h,ht⟩ := fixed_average C form
  let E : End ℂ (Fin m → ℂ) ≃ₐ[ℂ] Square m := Matrix.toLinAlgEquiv'.symm
  have hpos : (finalGram C H).PosDef := pulled_pos E C H h.1
  obtain ⟨P,hp⟩ := hpos.isUnit
  obtain ⟨Q,hq⟩ := gram_factor _ hpos
  let E' := E.trans (coordChange Q)
  refine ⟨E',adjoint_image _ _ ?_⟩
  let U := adjointSource (coords140 E') L.frame.G
  have hn : L.frame.J ≤ U := by
    rw [L.generated,Subgroup.map_le_iff_le_comap,Subgroup.closure_le]
    intro x hx
    refine ⟨asGL m (dag P x),?_,?_⟩
    · apply L.frame.sub
      rw [L.generated]
      exact ⟨_,Subgroup.subset_closure (dag_generators C align H h ht P hp L x hx),rfl⟩
    have e : x.valᴴ * finalGram C H = finalGram C H * (dag P x).val := by
      rw [← hp]
      exact adjRoot_eq P (fun _ => x) 0
    rw [← standard_matrix x,← standard_matrix (dag P x)] at e
    exact change_pair _ _ _ _ hq e
  intro x hx
  obtain ⟨w,l,rfl⟩ := (L.extended x).mp hx
  apply U.mul_mem (hn l.property)
  refine ⟨(C.lift (p.toGlobal w)⁻¹).val,?_,change_pair _ _ _ _ hq (pulled_lift E C H (p.toGlobal w))⟩
  rw [L.extended]
  exact ⟨w⁻¹,1,by rw [map_inv];simp⟩

theorem aligned_polar (align : SimpleAlignment C) (form : SimpleVelocity C)
    (q : PlaceLift v) : LeviPolar C q :=
  fun _ L => polar_of_adjoint _ (fixed_local_adjoint C align form L)

#print axioms aligned_polar
