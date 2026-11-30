import Lib.Shimura.AbelianScheme.Basic

/-! # Constructible subgroups are closed for the Zariski topology on points -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace New.WeakNeron.ProperTorsion

open Topology

section Constructible

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

theorem interior_frontier_preimage_of_isConstructible {f : Y → Z} (hf : Continuous f)
    {C : Set Z} (hC : IsConstructible C) : interior (frontier (f ⁻¹' C)) = ∅ := by
  induction hC using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    rw [← frontier_compl]
    exact interior_frontier (hU.preimage hf).isClosed_compl
  | union s _ t _ hs ht =>
    rw [Set.preimage_union]
    have h1 : frontier (f ⁻¹' s ∪ f ⁻¹' t) ⊆ frontier (f ⁻¹' s) ∪ frontier (f ⁻¹' t) :=
      (frontier_union_subset _ _).trans
        (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right)
    have h2 : interior (frontier (f ⁻¹' s) ∪ frontier (f ⁻¹' t)) = ∅ := by
      rw [interior_union_isClosed_of_interior_empty isClosed_frontier ht, hs]
    exact Set.eq_empty_of_subset_empty (h2 ▸ interior_mono h1)
  | compl s _ hs => rw [Set.preimage_compl, frontier_compl, hs]

theorem dense_interior_of_interior_frontier_eq_empty {S : Set Y} (hS : Dense S)
    (h : interior (frontier S) = ∅) : Dense (interior S) := by
  have h1 : frontier S = (interior S)ᶜ := by
    rw [frontier, hS.closure_eq, Set.compl_eq_univ_sdiff]
  rwa [h1, interior_eq_empty_iff_dense_compl, compl_compl] at h

theorem exists_isOpen_inter_closure_subset_of_isConstructible {f : Y → Z} (hf : Continuous f)
    {C : Set Z} (hC : IsConstructible C) :
    ∃ V : Set Y, IsOpen V ∧ V ∩ closure (f ⁻¹' C) ⊆ f ⁻¹' C ∧
      closure (V ∩ closure (f ⁻¹' C)) = closure (f ⁻¹' C) := by
  set S := f ⁻¹' C with hS
  have h1 := interior_frontier_preimage_of_isConstructible
    (hf.comp (continuous_subtype_val (p := fun y => y ∈ closure S))) hC
  rw [Set.preimage_comp, ← hS] at h1
  have hd : Dense ((↑) ⁻¹' S : Set (closure S)) := by
    rw [Subtype.dense_iff]
    refine closure_mono ?_
    intro y hy
    exact ⟨⟨y, subset_closure hy⟩, hy, rfl⟩
  have h2 := dense_interior_of_interior_frontier_eq_empty hd h1
  obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1
    (isOpen_interior (s := ((↑) ⁻¹' S : Set (closure S))))
  refine ⟨V, hV, ?_, ?_⟩
  · rintro y ⟨hyV, hyS⟩
    have : (⟨y, hyS⟩ : closure S) ∈ interior ((↑) ⁻¹' S : Set (closure S)) := hVe ▸ hyV
    exact interior_subset (s := ((↑) ⁻¹' S : Set (closure S))) this
  · refine Set.Subset.antisymm (closure_minimal Set.inter_subset_right isClosed_closure) ?_
    rwa [Subtype.dense_iff, ← hVe, Subtype.image_preimage_coe, Set.inter_comm] at h2
variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [ContinuousInv G]

theorem isClosed_subgroup_of_isOpen_inter_closure_subset (H : Subgroup G) {V : Set G}
    (hV : IsOpen V) (hVH : V ∩ closure (H : Set G) ⊆ H) (hne : (V ∩ closure (H : Set G)).Nonempty) :
    IsClosed (H : Set G) := by
  obtain ⟨u, huV, huK⟩ := hne
  have huH : u ∈ H := hVH ⟨huV, huK⟩
  have hmul : ∀ g ∈ closure (H : Set G), ∀ h ∈ H, g * h ∈ closure (H : Set G) := fun g hg h hh =>
    map_mem_closure (f := fun x => x * h) (continuous_mul_const h) hg fun x hx => H.mul_mem hx hh
  refine isClosed_of_closure_subset fun g hg => ?_
  have hg' : g⁻¹ ∈ closure (H : Set G) :=
    map_mem_closure continuous_inv hg fun x hx => H.inv_mem hx
  obtain ⟨h, hhV, hhH⟩ := mem_closure_iff.1 (hmul _ hg' u huH) ((fun y => g * y) ⁻¹' V)
    (hV.preimage (continuous_const_mul g)) (by simpa using huV)
  have : g * h ∈ H := hVH ⟨hhV, hmul g hg h hhH⟩
  simpa using H.mul_mem this (H.inv_mem hhH)

theorem isClosed_subgroup_of_eq_preimage_isConstructible (H : Subgroup G) {f : G → Z}
    (hf : Continuous f) {C : Set Z} (hC : IsConstructible C) (hH : (H : Set G) = f ⁻¹' C) :
    IsClosed (H : Set G) := by
  obtain ⟨V, hV, h1, h2⟩ := exists_isOpen_inter_closure_subset_of_isConstructible hf hC
  rw [← hH] at h1 h2
  refine isClosed_subgroup_of_isOpen_inter_closure_subset H hV h1 ?_
  rw [← closure_nonempty_iff, h2]
  exact ⟨1, subset_closure H.one_mem⟩

end Constructible

end New.WeakNeron.ProperTorsion
