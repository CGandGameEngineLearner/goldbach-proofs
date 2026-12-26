import Mathlib

theorem Conjectures.GeneralizedRamanujan.CompactConjugator : (by
  classical
  exact ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (I : Type) (a b : I → G) (K : Set G), IsCompact K → (∀ s : Finset I, ∃ g ∈ K, ∀ i ∈ s, g*a i*g⁻¹=b i) → ∃ g ∈ K, ∀ i, g*a i*g⁻¹=b i) := by
  classical
  intro G _ _ _ _ I a b K hK hfin
  let F : I → Set G := fun i => {g | g * a i * g⁻¹ = b i}
  have hFclosed : ∀ i, IsClosed (F i) := by
    intro i
    exact isClosed_eq (IsTopologicalGroup.continuous_conj' (a i)) continuous_const
  have hfinite : ∀ s : Finset I, (K ∩ ⋂ i ∈ s, F i).Nonempty := by
    intro s
    rcases hfin s with ⟨g, hgK, hgi⟩
    refine ⟨g, hgK, ?_⟩
    exact Set.mem_iInter₂.mpr fun i hi => hgi i hi
  rcases hK.inter_iInter_nonempty F hFclosed hfinite with ⟨g, hgK, hgall⟩
  refine ⟨g, hgK, ?_⟩
  intro i
  exact Set.mem_iInter.mp hgall i
