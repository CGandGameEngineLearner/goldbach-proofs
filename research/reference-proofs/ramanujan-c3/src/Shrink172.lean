import GramConsequence171
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open MeasureTheory Set Filter Topology
open scoped Pointwise InnerProductSpace ComplexConjugate Classical
noncomputable section
variable {A B : Type} [Group A] [Group B]

variable [TopologicalSpace A] [IsTopologicalGroup A]
  [TopologicalSpace B] [NonarchimedeanGroup B] [T2Space B]

theorem shrink_fourth (Γ : Subgroup A) (hd : IsDiscrete (Γ : Set A))
    (p : A →* B) (hp : ∀ g ∈ Γ, p g = 1 → g = 1)
    (C : Set A) (hc : IsCompact C) (U : Set B) (hu : U ∈ 𝓝 1) (hcu : IsCompact U) :
    ∃ K : OpenSubgroup B, (K : Set B) ⊆ U ∧ IsCompact (K : Set B) ∧
      ∀ x ∈ C, p x ∈ K → ∀ y ∈ C, p y ∈ K → x / y ∈ Γ → x = y := by
  let D := (fun z : A × A => z.1 / z.2) '' (C ×ˢ C)
  have hD : IsCompact D := (hc.prod hc).image (by fun_prop)
  let S := {g : Γ | g.val ∈ D}
  have hs : S.Finite := by
    have e := mem_cofinite.mp ((Γ.tendsto_coe_cofinite_of_isDiscrete hd) hD.compl_mem_cocompact)
    exact e.subset (fun _ h h' => h' h)
  let T := (fun g : Γ => p g.val) '' S \ {1}
  have ht : T.Finite := (hs.image _).sdiff
  have he : (1 : B) ∈ Tᶜ := fun h => h.2 rfl
  obtain ⟨K,hK⟩ := NonarchimedeanGroup.is_nonarchimedean (U ∩ Tᶜ)
    (inter_mem hu (ht.isClosed.isOpen_compl.mem_nhds he))
  have sub : (K : Set B) ⊆ U := fun _ h => (hK h).1
  refine ⟨K,sub,hcu.of_isClosed_subset K.isClosed sub,?_⟩
  intro x hx kx y hy ky h
  apply div_eq_one.mp
  apply hp _ h
  by_contra ne
  have hk : p (x / y) ∈ K := by rw [map_div]; exact K.div_mem kx ky
  exact (hK hk).2 ⟨⟨⟨x/y,h⟩,⟨(x,y),⟨hx,hy⟩,rfl⟩,rfl⟩,ne⟩
#print axioms shrink_fourth
