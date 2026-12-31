import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalCopyNativeRestrictionGraph

/-! # Source-internal original copy restrictions

A transitive source containing the comparison graph and the restriction
domain separates the graph on that domain.  The round-105
consumer then constructs both native row graphs and reads the original
comparison in both directions on every low coordinate row.
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Separate the actual comparison graph on `X` inside a source containing it.
    The envelope of the original graph supplies the bounded second coordinate;
    the resulting relation has exactly the original graph's edges on `X`. -/
theoremₛ js_cover_common_critical_original_copy_restriction_l
    {ω Ksep SepX SepR X π : M.Domain}
    (separationSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Ksep SepX SepR)
    (hπSep : M.mem π SepX)
    (hXSep : M.mem X SepX) :
    ∃ σ, M.mem σ SepX ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ π X := by
  obtain_dep ⟨c, separationModel⟩ := separationSource.code
  obtain_dep ⟨P, hP, coords⟩ :=
    (separationSource.algebra_l (ZF.modelsKP Z)).envelope_l hπSep
  let φ : BinarySchema 1 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  let ρ : Env M 1 := ⟨fun _ => π, fun _ => π⟩
  have hDelta : Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact rd_entry0_delta_l ..
  have read (x y : M.Domain) : φ.denote ρ x y ↔ Rd_entry_d x y π := by
    simp only [φ, schema_eval, rd_entry0_sat_l Z.1] <;> rfl
  have hρ : ∀ i, M.mem (ρ.bound i) SepX := fun _ => hπSep
  obtain_dep ⟨σ, hσSep, hσRelation, hσRead⟩ :=
    sc_relation_source_l Z separationSource.omega separationSource.transitive separationModel separationSource.theory
      φ hDelta ρ hρ hXSep hP
  have hσRead' (x y : M.Domain) :
      Rd_entry_d x y σ ↔ M.mem x X ∧ M.mem y P ∧ Rd_entry_d x y π := by
    simpa only [read] using hσRead x y
  have hσπ : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ π X := by
    refine ⟨hσRelation, ?_⟩
    intro x y
    exact (hσRead' x y).trans
      ⟨fun h => ⟨h.1, h.2.2⟩,
        fun h => ⟨h.1, (coords x y h.2).2, h.2⟩⟩
  exact ⟨σ, hσSep, hσπ⟩

/-- Construct the original copy restriction and feed it to the round-105
    native row-graph consumer.  The output retains membership in the separating source of
    the restriction, native membership of both carriers and row graphs, the
    exact original-function row identifications, and bidirectional original
    comparison readback on every low coordinate row. -/
theoremₛ js_cover_common_critical_original_copy_native_restriction_graph_l
    {ω μ K OwnerX OwnerR c d OwnerY OwnerS π high highImage κ n D
      X R K₀ K' Y S A f f' Ksep SepX SepR : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K OwnerX OwnerR)
    (targetTransitive : M.TransitiveSet OwnerY)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c OwnerX OwnerR)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d OwnerY OwnerS)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d OwnerX OwnerY π)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) OwnerX π high highImage)
    (κBelowHigh : M.mem κ high)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (hXOwner : M.mem X OwnerX)
    (hnω : M.mem n ω)
    (hD : Ep_space_d κ n D)
    (hf : Ep_fun_d κ X n f)
    (hf' : Ep_fun_d κ Y n f')
    (hfX : M.mem f X)
    (hf'Y : M.mem f' Y)
    (hAX : M.mem A X)
    (hAY : M.mem A Y)
    (hAD : M.MemberSubset A D)
    (separationSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Ksep SepX SepR)
    (hπSep : M.mem π SepX) (hXSep : M.mem X SepX)
    (graphImage : Rd_entry_d f f' π) :
    ∃ σ, M.mem σ SepX ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ π X ∧
      (∀ i x, M.mem i A → (Rd_entry_d i x σ ↔ Rd_entry_d i x π)) ∧
      ∃ B B' g g',
        M.mem B X ∧ M.mem B' Y ∧
        M.mem g X ∧ M.mem g' Y ∧
        Fn0_d A B g ∧ Fn0_d A B' g' ∧
        (∀ i x, Rd_entry_d i x g ↔ M.mem i A ∧ Rd_entry_d i x f) ∧
        (∀ i x, Rd_entry_d i x g' ↔ M.mem i A ∧ Rd_entry_d i x f') ∧
        (∀ i x, M.mem i A → Rd_entry_d i x g →
          ∃ x', Rd_entry_d i x' g' ∧ Rd_entry_d x x' π) ∧
        (∀ i x', M.mem i A → Rd_entry_d i x' g' →
          ∃ x, Rd_entry_d i x g ∧ Rd_entry_d x x' π) ∧
        (∀ i x x', M.mem i A → Rd_entry_d i x g →
          (Rd_entry_d x x' π ↔ Rd_entry_d i x' g')) ∧
        (∀ i x x' x'', M.mem i A → Rd_entry_d i x g →
          Rd_entry_d i x' g' → Rd_entry_d i x'' g' →
          Rd_entry_d x x' π → Rd_entry_d x x'' π → x' = x'') := by
  obtain_dep ⟨σ, hσSep, hσπ⟩ :=
    js_cover_common_critical_original_copy_restriction_l Z separationSource hπSep hXSep
  have lowRow (i x : M.Domain) (hiA : M.mem i A) :
      Rd_entry_d i x σ ↔ Rd_entry_d i x π := by
    have hiX : M.mem i X := source.transitive A hAX i hiA
    exact (hσπ.2 i x).trans (and_iff_right hiX)
  obtain_dep ⟨B, B', g, g', hBX, hB'Y, hgX, hg'Y, hgFn, hg'Fn,
    hgRead, hg'Read, sourceRead, targetRead, exactRelation, targetUnique⟩ :=
    js_cover_common_critical_native_restriction_graph_l Z owner targetTransitive
      ownerModel targetModel compare critical κBelowHigh source target hXOwner hnω hD
      hf hf' hfX hf'Y hAX hAY hAD hσπ graphImage
  exact ⟨σ, hσSep, hσπ, lowRow, B, B', g, g', hBX, hB'Y, hgX, hg'Y,
    hgFn, hg'Fn, hgRead, hg'Read, sourceRead, targetRead, exactRelation,
    targetUnique⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
