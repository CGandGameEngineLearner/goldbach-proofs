
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.LocalGlobalWild.WeilIntegralTopology
import Mathlib.Topology.LocalAtTarget

/-!
# Compactness and quotient maps for integral Weil groups
-/



noncomputable section
namespace LFInfra.LocalGlobalWild.WeilGraphQuotients

open WeilGroupDegree WeilContinuousExtension WeilIntegralTopology Multiplicative Topology

variable {Γ : Type*} [Group Γ]
variable (c : Γ →* Multiplicative ProfiniteInt)
variable [TopologicalSpace Γ]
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

end Compact
section Powers
variable (a : graph c)

omit [TopologicalSpace Γ] in
theorem degree_power (m : ℤ) :
    (degree c (a ^ m)).toAdd = m * (degree c a).toAdd := by
  rw [map_zpow, toAdd_zpow, zsmul_eq_mul, Int.cast_id]
variable [IsTopologicalGroup Γ]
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

end LFInfra.LocalGlobalWild.WeilGraphQuotients
