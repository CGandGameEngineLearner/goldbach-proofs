import FiberIndex
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]



theorem trace_index (Γ Ξ : Subgroup A) (hz : Ξ ≤ Subgroup.center A)
    (K L : BundleLevel A) (hl : L.group ≤ K.group) :
    let B := cellStab Γ Ξ K.group
    let m := (L.group.comap B.subtype).index
    0 < m ∧ ∃ (d : ℕ) (t : Fin d → A), (∀ i, t i ∈ K.group) ∧
      (∀ i j, (t i)⁻¹*t j ∈ L.group → i = j) ∧
      (∀ u ∈ K.group, ∃ i, (t i)⁻¹*u ∈ L.group) ∧
      ∀ g : A, ∑ i, deltaCell Γ Ξ L.group 1 (g*t i) = (m : ℂ) * deltaCell Γ Ξ K.group 1 g := by
  obtain ⟨d,t,ht,hi,he,hp⟩ := distinct_reps K L
  dsimp only
  rw [← fiber_index Γ Ξ K.group L.group t hz hl ht hi he]
  refine ⟨fiber_pos _ _ _ _ ?_,d,t,ht,hi,he,trace_cell Γ Ξ K.group L.group t hz hl ht hp⟩
  obtain ⟨i,h⟩ := he 1 K.group.one_mem
  exact ⟨i,by simpa using L.group.inv_mem h⟩
