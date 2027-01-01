import Conjectures.LanglandsBridges.Assembly.ConstantTerm.Support

namespace LiuAssembly
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G} {P : Type} (D : P → Period Γ)

/-- A compact set of left classes meets only finitely many double cosets at
any open level, with no local compactness assumption on the ambient group. -/
theorem finiteDoubleCosetsOfCompact (M : Subgroup G) (ho : IsOpen (M : Set G))
    (T : Set (G ⧸ Γ)) (ht : IsCompact T) :
    ∃ S : Finset G, ∀ g : G, ((g⁻¹ : G) : G ⧸ Γ) ∈ T →
      ∃ s ∈ S, g ∈ DoubleCoset.doubleCoset s Γ M := by
  let pr (g : G) : G ⧸ Γ := ↑(g⁻¹)
  have hpr : IsOpenMap pr := QuotientGroup.isOpenMap_coe.comp (isOpenMap_inv G)
  let V (s : G) := pr '' {x : G | s⁻¹ * x ∈ M}
  have hV (s : G) : IsOpen (V s) :=
    hpr _ (ho.preimage (continuous_const.mul continuous_id))
  have hcov : T ⊆ ⋃ s, V s := by
    intro q _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    refine Set.mem_iUnion.mpr ⟨x⁻¹,x⁻¹,?_,?_⟩
    · change (x⁻¹)⁻¹ * x⁻¹ ∈ M
      rw [inv_mul_cancel]
      exact M.one_mem
    · simp [pr]
  obtain ⟨S,hS⟩ := ht.elim_finite_subcover V hV hcov
  refine ⟨S,?_⟩
  intro g hg
  obtain ⟨s,hs,x,hx,hxg⟩ := Set.mem_iUnion₂.mp (hS hg)
  have hγ : g * x⁻¹ ∈ Γ := by simpa [pr] using QuotientGroup.eq.mp hxg.symm
  refine ⟨s,hs,DoubleCoset.mem_doubleCoset.mpr ⟨_,hγ,s⁻¹ * x,hx,?_⟩⟩
  rw [mul_assoc,mul_inv_cancel_left,inv_mul_cancel_right]

/-- It suffices to control unipotent orbits outside one compact set on the
arithmetic quotient per level. No support or vanishing assertion is assumed. -/
theorem reductionOfExteriorOrbits
    (hr : ∀ M : Subgroup G, IsOpen (M : Set G) → IsCompact (M : Set G) →
      ∃ T : Set (G ⧸ Γ), IsCompact T ∧ ∀ g : G, ((g⁻¹ : G) : G ⧸ Γ) ∉ T →
        ∃ p, ∀ u : (D p).N, u.val * g ∈ DoubleCoset.doubleCoset g Γ M) :
    ReductionBound D := by
  intro M ho hc
  obtain ⟨T,ht,h⟩ := hr M ho hc
  obtain ⟨S,hS⟩ := finiteDoubleCosetsOfCompact M ho T ht
  refine ⟨S,?_⟩
  intro g
  by_cases hg : ((g⁻¹ : G) : G ⧸ Γ) ∈ T
  · exact Or.inl (hS g hg)
  exact Or.inr (h g hg)

theorem reductionOfCompactQuotient [CompactSpace (G ⧸ Γ)] : ReductionBound D :=
  reductionOfExteriorOrbits D fun _ _ _ =>
    ⟨Set.univ,isCompact_univ,fun _ hg => (hg (Set.mem_univ _)).elim⟩

theorem kernel_eq_cuspSpace_of_compact [WeaklyLocallyCompactSpace G]
    [CompactSpace (G ⧸ Γ)] : periodKernel D = cuspSpace D := by
  obtain ⟨C,hc,h⟩ := LiuSynthesis.compactLiftLeft Γ Set.univ isCompact_univ
  exact le_antisymm (fun _ hf => ⟨hf,C,hc,fun g _ => h g (Set.mem_univ _)⟩)
    (fun _ hf => hf.1)

end LiuAssembly

#print axioms LiuAssembly.finiteDoubleCosetsOfCompact
#print axioms LiuAssembly.reductionOfExteriorOrbits
#print axioms LiuAssembly.reductionOfCompactQuotient
#print axioms LiuAssembly.kernel_eq_cuspSpace_of_compact
