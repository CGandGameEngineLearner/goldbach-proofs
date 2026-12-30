import Pure147
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}


variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)


theorem kernel_project (D : BasedDual G B r) (Y : Square m)
    (h : ∀ x ∈ neutral B, ∀ v, Y *ᵥ v = 0 → Y *ᵥ (x.val *ᵥ v) = 0) :
    ∃ P, KernelProjection Y P ∧ ∀ x ∈ neutral B, P * x.val = x.val * P := by
  let E : Square m ≃ₐ[ℂ] End ℂ (Fin m → ℂ) := Matrix.toLinAlgEquiv'
  let W := LinearMap.ker (E Y)
  have hs (g : B.J) (x : Fin m → ℂ) (hx : x ∈ W) : g.val.val x ∈ W := by
    let a := (asGL m).symm g.val
    have ha : asGL m a = g.val := (asGL m).apply_symm_apply _
    have hb : a ∈ neutral B := by change asGL m a ∈ B.J;rw [ha];exact g.property
    rw [← ha]
    exact h a hb x hx
  obtain ⟨P,hp,hf,hc⟩ := algebraic_split (pure_split D) W hs
  refine ⟨E.symm P,⟨?_,?_⟩,?_⟩
  · apply E.injective
    rw [map_mul,E.apply_symm_apply,map_zero]
    exact LinearMap.ext hp
  · intro v hv
    change E (E.symm P) v = v
    rw [E.apply_symm_apply]
    exact hf v hv
  intro x hx
  apply E.injective
  rw [map_mul,map_mul,E.apply_symm_apply]
  exact hc ⟨asGL m x,hx⟩

theorem mixed_sub : mixed C ≤ neutral B := by
  rw [mixed,Subgroup.closure_le]
  rintro _ ⟨i,s,hs,rfl⟩
  have h : ∀ z, rankLift C i (negative z) = (lines C).v i z :=
    (integrated C i).choose_spec.2
  exact pair_range (rankLift C i) (rank_upper C i) h (neutral B)
    ((pinned_positive (C := C) i).2.2.2.1) (((lines C).root i).2.2.2.1) ⟨s,rfl⟩

#print axioms kernel_project
#print axioms mixed_sub
