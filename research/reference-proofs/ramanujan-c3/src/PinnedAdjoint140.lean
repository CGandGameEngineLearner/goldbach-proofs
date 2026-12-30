import AdjointSubgroup140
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


open Matrix
variable (E : End ℂ (Fin m → ℂ) ≃ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ)

def coords140 : (End ℂ (Fin m → ℂ))ˣ →* Matrix (Fin m) (Fin m) ℂ :=
  E.toAlgHom.toMonoidHom.comp (Units.coeHom _)

structure PinnedAdjoint (C : PinnedAction D) : Prop where
  lift : ∀ g, coords140 E (C.lift g⁻¹).val = (coords140 E (C.lift g).val)ᴴ
  torus : ∀ t, ∃ s, coords140 E (asGL m (D.target.t s)) = (coords140 E (asGL m (D.target.t t)))ᴴ
  roots : ∀ (b : Weight r) (u : ℂ → GLPoints m ℂ), RootMap D.target (neutral B) b u →
    ∀ z, ∃ (w : ℂ → GLPoints m ℂ) (y : ℂ), RootMap D.target (neutral B) (-b) w ∧
      coords140 E (asGL m (w y)) = (coords140 E (asGL m (u z)))ᴴ

variable {E}
theorem on_generators (h : PinnedAdjoint E C) (x : GLPoints m ℂ) (hx : x ∈ DualLeviGenerators R D) :
    asGL m x ∈ adjointSource (coords140 E) K.frame.G := by
  have hin (u : GLPoints m ℂ) (hu : u ∈ DualLeviGenerators R D) :
      asGL m u ∈ K.frame.G := by
    apply K.frame.sub
    rw [K.generated]
    exact ⟨u,Subgroup.subset_closure hu,rfl⟩
  rcases hx with ⟨t,rfl⟩|⟨a,b,u,z,hs,hp,hc,hr,rfl⟩
  · obtain ⟨s,he⟩ := h.torus t
    exact ⟨_,hin _ (Or.inl ⟨s,rfl⟩),he⟩
  rcases hr with hu|hu
  · obtain ⟨w,y,hw,he⟩ := h.roots _ _ hu z
    exact ⟨_,hin _ (Or.inr ⟨a,b,w,y,hs,hp,hc,Or.inr hw,rfl⟩),he⟩
  obtain ⟨w,y,hw,he⟩ := h.roots _ _ hu z
  rw [neg_neg] at hw
  exact ⟨_,hin _ (Or.inr ⟨a,b,w,y,hs,hp,hc,Or.inl hw,rfl⟩),he⟩

#print axioms on_generators
