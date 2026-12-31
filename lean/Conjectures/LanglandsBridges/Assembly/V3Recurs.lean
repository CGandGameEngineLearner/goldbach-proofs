import Conjectures.LanglandsBridges.Assembly.Core.Forms
open LiuAssembly
namespace LiuEisenstein

theorem v3Recurs {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G} (d : P → RadicalData Γ) (Z : P → Subgroup G) (f : G → ℂ)
    (h : ∀ p, ∃ D : Submodule ℂ (G → ℂ), FiniteDimensional ℂ D ∧
      ∀ z : ↥(Z p), (fun x => (d p).period.term f (z.val*x)) ∈ D) :
    ∃ (m : P → ℕ) (t : ∀ p, Fin (m p) → ↥(Z p))
      (w : ∀ p, ↥(Z p) → Fin (m p) → ℂ), (Directions.mk d Z m t).recurs w f := by
  classical
  let F := fun p (z : ↥(Z p)) (x : G) => (d p).period.term f (z.val*x)
  have finite (p : P) : ∃ (n : ℕ) (t : Fin n → ↥(Z p)), ∀ z,
      ∃ w : Fin n → ℂ, ∑ i, w i • F p (t i) = F p z := by
    obtain ⟨D,hD,hF⟩ := h p
    have le : Submodule.span ℂ (Set.range (F p)) ≤ D := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨z,rfl⟩
      exact hF z
    let : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (F p))) :=
      FiniteDimensional.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)
    obtain ⟨s,sub,_,eq,_⟩ :=
      Submodule.exists_finset_span_eq_linearIndepOn ℂ (Set.range (F p))
    let e := (Fintype.equivFin ↥s).symm
    have hs (i : Fin (Fintype.card ↥s)) : ∃ z, F p z = (e i).val := sub (e i).property
    choose t ht using hs
    have ran : Set.range (fun i => F p (t i)) = (s : Set (G → ℂ)) := by
      ext u
      constructor
      · rintro ⟨i,rfl⟩
        change F p (t i) ∈ s
        rw [ht]
        exact (e i).property
      · intro hu
        obtain ⟨i,hi⟩ := e.surjective ⟨u,hu⟩
        exact ⟨i,(ht i).trans (congrArg Subtype.val hi)⟩
    refine ⟨_,t,fun z => (Submodule.mem_span_range_iff_exists_fun ℂ).mp ?_⟩
    rw [ran,eq]
    exact Submodule.subset_span (Set.mem_range_self z)
  choose m t ht using finite
  choose w hw using ht
  refine ⟨m,t,w,?_⟩
  intro p z g
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun (hw p z).symm g

#print axioms v3Recurs
end LiuEisenstein
