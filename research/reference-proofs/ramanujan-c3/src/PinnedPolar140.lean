import PinnedAdjoint140
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)


open AmbientModels
attribute [local instance] analytic analytic_group analytic_t2



def CompactPinning (C : PinnedAction D) : Prop :=
  ∃ E, PinnedAdjoint E C

theorem local_adjoint (h : CompactPinning C) : AdjointBasis K.frame := by
  obtain ⟨E,he⟩ := h
  refine ⟨E,adjoint_image _ _ ?_⟩
  let H := adjointSource (coords140 E) K.frame.G
  have hn : K.frame.J ≤ H := by
    rw [K.generated,Subgroup.map_le_iff_le_comap,Subgroup.closure_le]
    exact fun x hx => on_generators K he x hx
  intro x hx
  obtain ⟨w,l,rfl⟩ := (K.extended x).mp hx
  apply H.mul_mem (hn l.property)
  refine ⟨(C.lift (p.toGlobal w)⁻¹).val,?_,he.lift _⟩
  rw [K.extended]
  exact ⟨w⁻¹,1,by rw [map_inv];simp⟩

theorem pinning_polar (h : CompactPinning C) (p : PlaceLift v) : LeviPolar C p :=
  fun _ L => polar_of_adjoint _ (local_adjoint L h)

#print axioms pinning_polar
