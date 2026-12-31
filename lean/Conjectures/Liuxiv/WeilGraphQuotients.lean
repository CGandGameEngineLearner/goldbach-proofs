import Conjectures.Liuxiv.WeilIntegralTopology
import Mathlib.Topology.LocalAtTarget

/-!
# Compactness and quotient maps for integral Weil groups

Jihao Liu, liuxiv:2612.0205v2, Set-up 2.1(1),(6), pp. 7 and 9.
Work on the graph with its discrete integer coordinate. Maps preserving
degree are tracked both in the graph and on the underlying Weil subgroup.
-/

noncomputable section
namespace Liuxiv.WeilGraphQuotients

open WeilGroupDegree WeilContinuousExtension WeilIntegralTopology Multiplicative Topology

variable {Γ Λ : Type*} [Group Γ] [Group Λ]
variable (c : Γ →* Multiplicative ProfiniteInt)
variable (d : Λ →* Multiplicative ProfiniteInt) (q : Γ →* Λ) (hq : d.comp q = c)

def graphMap (hq : d.comp q = c) : graph c →* graph d :=
  MonoidHom.mk' (fun a : graph c => (⟨(q a.val.1, a.val.2), by
    change (d (q a.val.1)).toAdd = _
    rw [← MonoidHom.comp_apply, hq]
    exact a.property⟩ : graph d))
      (by intro a b; exact Subtype.ext (Prod.ext (map_mul q _ _) rfl))

theorem graphMap_degree (a : graph c) : degree d (graphMap c d q hq a) = degree c a := rfl

theorem graphMap_forget (a : graph c) :
    forget d (graphMap c d q hq a) = q (forget c a) := rfl

theorem graphMap_apply (a : graph c) :
    integralEquiv _ (graphMap c d q hq a) = integralMap c d q hq (integralEquiv _ a) := rfl

theorem mem_kernel (a : graph c) :
    a ∈ (graphMap c d q hq).ker ↔ forget c a ∈ q.ker := by
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← (forget_injective d).eq_iff, graphMap_forget,
    map_one]

theorem graphMap_surj (hs : Function.Surjective q) :
    Function.Surjective (graphMap c d q hq) := by
  rintro ⟨⟨y, n⟩, hy⟩
  obtain ⟨x, rfl⟩ := hs y
  refine ⟨⟨(x, n), ?_⟩, rfl⟩
  change (c x).toAdd = _
  rw [← hq]
  exact hy

variable [TopologicalSpace Γ] [TopologicalSpace Λ]

theorem graphMap_continuous (hc : Continuous q) : Continuous (graphMap c d q hq) :=
  ((hc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

theorem graphMap_open (ho : IsOpenMap q) : IsOpenMap (graphMap c d q hq) := by
  subst c
  exact (ho.prodMap (show IsOpenMap (id : Multiplicative ℤ → Multiplicative ℤ) from
    fun s hs => by rwa [Set.image_id])).restrictPreimage
      (graph d : Set (Λ × Multiplicative ℤ))

theorem graphMap_quotient (hc : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q) :
    IsQuotientMap (graphMap c d q hq) :=
  (graphMap_open c d q hq ho).isQuotientMap (graphMap_continuous c d q hq hc)
    (graphMap_surj c d q hq hs)

theorem closed_graph (hc : ContinuousResidues c) :
    IsClosed (graph c : Set (Γ × Multiplicative ℤ)) := by
  have he : (graph c : Set (Γ × Multiplicative ℤ)) =
      ⋂ n : ℕ+, {x | residue n (c x.1).toAdd = residue n (x.2.toAdd : ProfiniteInt)} := by
    ext x
    rw [Set.mem_iInter]
    exact ⟨fun h n => congrArg (residue n) h, fun h => Subtype.ext (funext h)⟩
  rw [he]
  exact isClosed_iInter fun n => isClosed_eq ((hc n).comp continuous_fst)
    ((continuous_of_discreteTopology (f := fun a : Multiplicative ℤ =>
      residue n (a.toAdd : ProfiniteInt))).comp continuous_snd)


theorem graphMap_proper (hp : IsProperMap q) : IsProperMap (graphMap c d q hq) := by
  subst c
  exact (hp.prodMap (isProperMap_id (X := Multiplicative ℤ))).restrictPreimage
    (graph d : Set (Λ × Multiplicative ℤ))

theorem graphMap_closed (hp : IsProperMap q) : IsClosedMap (graphMap c d q hq) :=
  (graphMap_proper c d q hq hp).isClosedMap

theorem graphMap_compact_kernel (hp : IsProperMap q) :
    IsCompact ((graphMap c d q hq).ker : Set (graph c)) :=
  (graphMap_proper c d q hq hp).isCompact_preimage (isCompact_singleton (x := 1))

theorem graphMap_compact_iff (hp : IsProperMap q) (hs : Function.Surjective q)
    (S : Set (graph d)) : IsCompact ((graphMap c d q hq) ⁻¹' S) ↔ IsCompact S := by
  have he := graphMap_proper c d q hq hp
  refine ⟨fun hi => ?_, he.isCompact_preimage⟩
  have h := hi.image he.continuous
  rwa [Set.image_preimage_eq S (graphMap_surj c d q hq hs)] at h

theorem graphMap_continuous_iff (hp : IsProperMap q) (hs : Function.Surjective q)
    {X : Type*} [TopologicalSpace X] (f : graph d → X) :
    Continuous (f ∘ graphMap c d q hq) ↔ Continuous f :=
  ((graphMap_closed c d q hq hp).isQuotientMap (graphMap_continuous c d q hq hp.continuous)
    (graphMap_surj c d q hq hs)).continuous_iff.symm

section Compact
variable [CompactSpace Γ]

theorem compact_fiber (hc : ContinuousResidues c) (n : Multiplicative ℤ) :
    IsCompact ((degree c) ⁻¹' {n}) := by
  have he : (degree c) ⁻¹' {n} =
      (Subtype.val : graph c → Γ × Multiplicative ℤ) ⁻¹' (Set.univ ×ˢ {n}) := by
    ext a
    exact ⟨fun h => ⟨Set.mem_univ _, h⟩, fun h => h.2⟩
  rw [he]
  exact (closed_graph c hc).isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
    (isCompact_univ.prod isCompact_singleton)

theorem proper_degree (hc : ContinuousResidues c) : IsProperMap (degree c) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_degree c, fun _ _ => isClosed_discrete _, compact_fiber c hc⟩

theorem compact_degrees (hc : ContinuousResidues c)
    {T : Set (Multiplicative ℤ)} (ht : T.Finite) :
    IsCompact ((degree c) ⁻¹' T) :=
  (proper_degree c hc).isCompact_preimage ht.isCompact

variable [T2Space Γ]

theorem compact_iff (hc : ContinuousResidues c) (S : Set (graph c)) :
    IsCompact S ↔ IsClosed S ∧ (degree c '' S).Finite := by
  exact ⟨fun h => ⟨h.isClosed, (h.image (continuous_degree c)).finite_of_discrete⟩,
    fun h => (compact_degrees c hc h.2).of_isClosed_subset h.1 fun x hx => ⟨x, hx, rfl⟩⟩

theorem locally_compact (hc : ContinuousResidues c) : LocallyCompactSpace (graph c) :=
  (closed_graph c hc).isClosedEmbedding_subtypeVal.locallyCompactSpace
end Compact

def graphQuotient (hq : d.comp q = c) (hc : Continuous q)
    (ho : IsOpenMap q) (hs : Function.Surjective q) :
    (graph c ⧸ (graphMap c d q hq).ker) ≃ₜ* graph d :=
  (QuotientGroup.quotientKerEquivOfSurjective _ (graphMap_surj c d q hq hs)).toContinuousMulEquiv
    (fun S => by
      rw [← (QuotientGroup.isQuotientMap_mk _).isOpen_preimage]
      exact (graphMap_quotient c d q hq hc ho hs).isOpen_preimage)

theorem graphQuotient_mk (hc : Continuous q) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (x : graph c) :
    graphQuotient c d q hq hc ho hs (QuotientGroup.mk x) = graphMap c d q hq x := rfl

omit [TopologicalSpace Γ] in
theorem graphMap_id (a : graph c) : graphMap c c (MonoidHom.id Γ) rfl a = a := rfl

omit [TopologicalSpace Γ] [TopologicalSpace Λ] in
theorem graphMap_comp {Ω : Type*} [Group Ω] (e : Ω →* Multiplicative ProfiniteInt)
    (r : Λ →* Ω) (hr : e.comp r = d) (a : graph c) :
    graphMap d e r hr (graphMap c d q hq a) =
      graphMap c e (r.comp q) (by rw [← MonoidHom.comp_assoc, hr, hq]) a := rfl


section Powers
variable (a : graph c)

omit [TopologicalSpace Γ] in
theorem degree_power (m : ℤ) :
    (degree c (a ^ m)).toAdd = m * (degree c a).toAdd := by
  rw [map_zpow, toAdd_zpow, zsmul_eq_mul, Int.cast_id]

omit [TopologicalSpace Γ] in
theorem powers_injective (ha : (degree c a).toAdd ≠ 0) :
    Function.Injective (fun m : ℤ => a ^ m) := by
  intro m n he
  change a ^ m = a ^ n at he
  apply mul_right_cancel₀ ha
  rw [← degree_power c a, ← degree_power c a, he]

variable [IsTopologicalGroup Γ]

theorem powers_discrete (ha : (degree c a).toAdd ≠ 0) :
    DiscreteTopology (Subgroup.zpowers a) := by
  apply discreteTopology_of_isOpen_singleton_one
  have e : ({1} : Set (Subgroup.zpowers a)) =
      (fun x : Subgroup.zpowers a => degree c x.val) ⁻¹' {1} := by
    ext x
    change x = 1 ↔ degree c x.val = 1
    constructor
    · rintro rfl
      exact map_one _
    · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp x.property
      intro h
      have hz := degree_power c a m
      rw [hm, h, toAdd_one] at hz
      have h0 := (mul_eq_zero.mp hz.symm).resolve_right ha
      apply Subtype.ext
      rw [← hm, h0, zpow_zero]
      rfl
  rw [e]
  exact (isOpen_discrete _).preimage ((continuous_degree c).comp continuous_subtype_val)

variable [CompactSpace Γ]

omit [IsTopologicalGroup Γ] in
theorem compact_strip (hc : ContinuousResidues c) (ha : 0 < (degree c a).toAdd) :
    ∃ S : Set (graph c), IsCompact S ∧
      ∀ x : graph c, ∃ y ∈ S, x⁻¹ * y ∈ Subgroup.zpowers a := by
  let m := (degree c a).toAdd
  let T := ofAdd '' Set.Ico (0 : ℤ) m
  refine ⟨(degree c) ⁻¹' T, compact_degrees c hc ((Set.finite_Ico _ _).image _), ?_⟩
  intro x
  let z := (degree c x).toAdd
  refine ⟨x / a ^ (z / m), ?_, ?_⟩
  · refine ⟨z % m, ⟨Int.emod_nonneg _ ha.ne', Int.emod_lt_of_pos _ ha⟩, ?_⟩
    apply toAdd.injective
    rw [map_div, toAdd_div, degree_power, toAdd_ofAdd, Int.emod_def, mul_comm (z / m)]
  · rw [div_eq_mul_inv, inv_mul_cancel_left]
    exact (Subgroup.zpowers a).inv_mem (Subgroup.zpow_mem_zpowers _ _)

omit [IsTopologicalGroup Γ] in
theorem powers_cocompact (hc : ContinuousResidues c) (ha : 0 < (degree c a).toAdd) :
    CompactSpace (graph c ⧸ Subgroup.zpowers a) := by
  obtain ⟨S, hS, h⟩ := compact_strip c a hc ha
  let π : graph c → graph c ⧸ Subgroup.zpowers a := QuotientGroup.mk
  have he : π '' S = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨y, hy, he⟩ := h x
    exact ⟨y, hy, (QuotientGroup.eq.mpr he).symm⟩
  apply isCompact_univ_iff.mp
  rw [← he]
  exact hS.image QuotientGroup.continuous_mk

end Powers

section Cocompact
variable (L : Subgroup (graph c))

omit [TopologicalSpace Γ] in
theorem degree_unbounded (a : graph c) (ha : (degree c a).toAdd ≠ 0) :
    (Set.range (degree c)).Infinite := by
  have hi : Function.Injective (fun m : ℤ => degree c (a ^ m)) := by
    intro m n he
    have h := congrArg toAdd he
    dsimp only at h
    rw [degree_power, degree_power] at h
    exact mul_right_cancel₀ ha h
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hi)
  rintro _ ⟨m, rfl⟩
  exact ⟨a ^ m, rfl⟩

theorem exists_positive_of_cocompact (hs : CompactSpace (graph c ⧸ L))
    (a : graph c) (ha : (degree c a).toAdd ≠ 0) :
    ∃ x ∈ L, 0 < (degree c x).toAdd := by
  by_contra! h
  have hl : L ≤ (degree c).ker := by
    intro x hx
    have h1 := h x hx
    have h2 := h x⁻¹ (L.inv_mem hx)
    rw [map_inv, toAdd_inv] at h2
    apply MonoidHom.mem_ker.mpr
    apply toAdd.injective
    rw [toAdd_one]
    omega
  let f : graph c ⧸ L → Multiplicative ℤ :=
    Quotient.lift (degree c) (fun x y he => by
      have hm := MonoidHom.mem_ker.mp (hl (QuotientGroup.leftRel_apply.mp he))
      rwa [map_mul, map_inv, inv_mul_eq_one] at hm)
  have hf : Continuous f :=
    (QuotientGroup.isQuotientMap_mk L).continuous_iff.mpr (continuous_degree c)
  exact degree_unbounded c a ha ((isCompact_range hf).finite_of_discrete.subset
    fun _ ⟨x, hx⟩ => ⟨QuotientGroup.mk x, hx⟩)

variable [CompactSpace Γ]

theorem cocompact_iff (hc : ContinuousResidues c) (a : graph c)
    (ha : (degree c a).toAdd ≠ 0) :
    CompactSpace (graph c ⧸ L) ↔ ∃ x ∈ L, 0 < (degree c x).toAdd := by
  refine ⟨fun hs => exists_positive_of_cocompact c L hs a ha, ?_⟩
  rintro ⟨x, hx, hd⟩
  obtain ⟨S, hS, h⟩ := compact_strip c x hc hd
  let π : graph c → graph c ⧸ L := QuotientGroup.mk
  have he : π '' S = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨z, hz, he⟩ := h y
    exact ⟨z, hz, (QuotientGroup.eq.mpr (Subgroup.zpowers_le.mpr hx he)).symm⟩
  apply isCompact_univ_iff.mp
  rw [← he]
  exact hS.image QuotientGroup.continuous_mk

end Cocompact

section Inertia
variable [IsTopologicalGroup Γ] {P : Type*} (I : P → Subgroup Γ) (U : Set P)
  (hc : ContinuousResidues c) (hi : ∀ v ∈ U, I v ≤ c.ker)

theorem quotient_residues : ContinuousResidues (quotientDegree c I U hc hi) := by
  intro n
  apply (QuotientGroup.isQuotientMap_mk (inertiaClosure I U)).continuous_iff.mpr
  exact hc n

abbrev restriction : graph c →* graph (quotientDegree c I U hc hi) :=
  graphMap c _ _ (quotientDegree_comp c I U hc hi)

theorem restriction_apply (x : graph c) :
    integralEquiv _ (restriction c I U hc hi x) = restrictToOpen c I U hc hi (integralEquiv c x) :=
  rfl

theorem restriction_ker (x : graph c) :
    x ∈ (restriction c I U hc hi).ker ↔ forget c x ∈ inertiaClosure I U := by
  rw [restriction, mem_kernel, MonoidHom.mem_ker]
  exact QuotientGroup.eq_one_iff _

theorem restriction_open : IsOpenMap (restriction c I U hc hi) :=
  graphMap_open _ _ _ _ QuotientGroup.isOpenMap_coe

theorem restriction_quotient : IsQuotientMap (restriction c I U hc hi) :=
  graphMap_quotient _ _ _ _ QuotientGroup.continuous_mk QuotientGroup.isOpenMap_coe
    (QuotientGroup.mk'_surjective _)

def inertiaQuotient (hc : ContinuousResidues c) (hi : ∀ v ∈ U, I v ≤ c.ker) :
    (graph c ⧸ (restriction c I U hc hi).ker) ≃ₜ* graph (quotientDegree c I U hc hi) :=
  graphQuotient c _ _ (quotientDegree_comp c I U hc hi) QuotientGroup.continuous_mk
    QuotientGroup.isOpenMap_coe (QuotientGroup.mk'_surjective _)

theorem inertiaQuotient_mk (x : graph c) :
    inertiaQuotient c I U hc hi (QuotientGroup.mk x) = restriction c I U hc hi x := rfl

variable [CompactSpace Γ]

theorem restriction_proper : IsProperMap (restriction c I U hc hi) := by
  have := closed_inertiaClosure I U
  exact graphMap_proper _ _ _ _ QuotientGroup.continuous_mk.isProperMap

theorem restriction_compact_iff (S : Set (graph (quotientDegree c I U hc hi))) :
    IsCompact (restriction c I U hc hi ⁻¹' S) ↔ IsCompact S := by
  have := closed_inertiaClosure I U
  exact graphMap_compact_iff _ _ _ _ QuotientGroup.continuous_mk.isProperMap
    (QuotientGroup.mk'_surjective _) S

end Inertia
end Liuxiv.WeilGraphQuotients
end
