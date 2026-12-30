import Mathlib

theorem Conjectures.LanglandsBridges.AdelicSmoothJointTail : (by
  classical
  exact
    ∀ (I : Type) (G : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
      [∀ i, IsTopologicalGroup (G i)] (K : ∀ i, Subgroup (G i))
      (V : Type) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite) V),
      (∀ i, IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i))) →
      (∀ x : V, IsLocallyConstant (fun a => ρ a x)) →
      ∀ E : Submodule ℂ V, FiniteDimensional ℂ E →
        ∃ S : Finset I, ∀ a : RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite,
          (∀ i ∈ S, a i = 1) → (∀ i ∉ S, a i ∈ K i) →
          ∀ x ∈ E, ρ a x = x) := by
  classical
  intro I G _ _ _ K V _ _ ρ ho hl E hE
  let P := RestrictedProduct.structureMap G (fun i => (K i : Set (G i))) Filter.cofinite
  have hP : Continuous P := RestrictedProduct.isEmbedding_structureMap.continuous
  let b := Module.finBasis ℂ E
  have hh (i) : ∀ᶠ a in nhds (1 : ∀ i, K i), ρ (P a) (b i).val = (b i).val := by
    have h := (IsLocallyConstant.iff_eventually_eq _).mp ((hl (b i)).comp_continuous hP) 1
    have he : P 1 = 1 := rfl
    simpa [Function.comp_def,he] using h
  have hall := Filter.eventually_all.mpr hh
  change {a | ∀ i, ρ (P a) (b i).val = (b i).val} ∈ nhds (1 : ∀ i, K i) at hall
  simp only [nhds_pi, Filter.mem_pi'] at hall
  obtain ⟨S,t,ht,hs⟩ := hall
  refine ⟨S,fun a ha hk x hx => ?_⟩
  have hka (i) : a i ∈ K i := by
    by_cases hi : i ∈ S
    · rw [ha i hi]; exact (K i).one_mem
    · exact hk i hi
  let y : ∀ i, K i := fun i => ⟨a i,hka i⟩
  have hy : ∀ i, ρ (P y) (b i).val = (b i).val := by
    apply hs
    intro i hi
    rw [show y i = (1 : ∀ i, K i) i from Subtype.ext (ha i hi)]
    exact mem_of_mem_nhds (ht i)
  have he : (ρ a).comp E.subtype = E.subtype := b.ext (fun i => hy i)
  exact DFunLike.congr_fun he ⟨x,hx⟩
