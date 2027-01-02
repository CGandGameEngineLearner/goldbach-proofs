import Mathlib

open Filter Topology

namespace UniformRad

variable {ι : Type*} {H : ι → Type*} [∀ v, Group (H v)]
  [∀ v, TopologicalSpace (H v)] [∀ v, IsTopologicalGroup (H v)]
  (K : ∀ v, Subgroup (H v))

/-- A compact set in a restricted product is integral outside a finite set. -/
theorem compactSupportBox (ho : ∀ v, IsOpen (K v : Set (H v)))
    {D : Set (RestrictedProduct H (fun v => (K v : Set (H v))) cofinite)} (hD : IsCompact D) :
    ∃ S : Finset ι, ∀ x ∈ D, ∀ v ∉ S, x v ∈ K v := by
  classical
  let U (S : Finset ι) : Set (RestrictedProduct H (fun v => (K v : Set (H v))) cofinite) := {x | ∀ v ∉ S, x v ∈ K v}
  have hopen : ∀ S, IsOpen (U S) := fun S =>
    RestrictedProduct.isOpen_forall_imp_mem (p := fun v => v ∉ S) ho
  have hcover : D ⊆ ⋃ S, U S := by
    intro x _
    have hx : {v | x v ∉ K v}.Finite := x.2
    refine Set.mem_iUnion.mpr ⟨hx.toFinset, ?_⟩
    intro v hv
    exact by_contra fun he => hv (hx.mem_toFinset.mpr he)
  have hd : Directed (· ⊆ ·) U := by
    intro S T
    exact ⟨S ∪ T, fun x hx v hv => hx v fun h => hv (Finset.mem_union_left T h),
      fun x hx v hv => hx v fun h => hv (Finset.mem_union_right S h)⟩
  obtain ⟨S, hS⟩ := hD.elim_directed_cover U hopen hcover hd
  exact ⟨S, fun _ hx => hS hx⟩

/-- Simultaneously control a compact family of conjugations by a finite box of
identity neighborhoods, and the exceptional places of a second compact set. -/
theorem uniformBox (ho : ∀ v, IsOpen (K v : Set (H v)))
    {C D : Set (RestrictedProduct H (fun v => (K v : Set (H v))) cofinite)} (hC : IsCompact C) (hD : IsCompact D)
    (L : Subgroup (RestrictedProduct H (fun v => (K v : Set (H v))) cofinite)) (hL : IsOpen (L : Set (RestrictedProduct H (fun v => (K v : Set (H v))) cofinite))) :
    ∃ S : Finset ι, ∃ W : ∀ v, Set (H v), (∀ v, W v ∈ 𝓝 1) ∧
      (∀ x ∈ D, ∀ v ∉ S, x v ∈ K v) ∧
      (∀ z : (RestrictedProduct H (fun v => (K v : Set (H v))) cofinite), (∀ v ∈ S, z v ∈ W v) → (∀ v ∉ S, z v ∈ K v) →
        ∀ y ∈ C, y⁻¹ * z * y ∈ L) := by
  classical
  letI : Fact (∀ v, IsOpen (K v : Set (H v))) := ⟨ho⟩
  obtain ⟨T, hT⟩ := compactSupportBox K ho hD
  let f : (∀ v, K v) → (RestrictedProduct H (fun v => (K v : Set (H v))) cofinite) := RestrictedProduct.structureMap H
    (fun v => (K v : Set (H v))) cofinite
  have hf : Continuous f := RestrictedProduct.isEmbedding_structureMap.continuous
  have hf1 : f 1 = 1 := rfl
  have hu : {x | ∀ y ∈ C, y⁻¹ * f x * y ∈ L} ∈ 𝓝 (1 : ∀ v, K v) := by
    apply hC.eventually_forall_of_forall_eventually
      (P := fun x y => y⁻¹ * f x * y ∈ L)
    intro y _
    exact ((continuous_snd.inv.mul (hf.comp continuous_fst)).mul continuous_snd).continuousAt
      (hL.mem_nhds (by simp [hf1]))
  rw [nhds_pi] at hu
  obtain ⟨S, V, hV, hsub⟩ := Filter.mem_pi'.mp hu
  refine ⟨S ∪ T, fun v => Subtype.val '' V v,
    fun v => (ho v).isOpenMap_subtype_val.image_mem_nhds (hV v), ?_, ?_⟩
  · exact fun x hx v hv => hT x hx v fun h => hv (Finset.mem_union_right S h)
  intro z hz hz'
  have hzk : ∀ v, z v ∈ K v := by
    intro v
    by_cases hv : v ∈ S ∪ T
    · obtain ⟨a, _, ha⟩ := hz v hv
      exact ha ▸ a.property
    exact hz' v hv
  let a : ∀ v, K v := fun v => ⟨z v, hzk v⟩
  have ha : a ∈ Set.pi (↑S) V := by
    intro v hv
    obtain ⟨b, hb, h⟩ := hz v (Finset.mem_union_left T hv)
    exact (Subtype.ext h : b = a v) ▸ hb
  exact hsub ha

end UniformRad
