import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalCopyNativeRestrictionGraph


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The background model separates the actual comparison graph on the low
    carrier. The original graph and this restriction identify the low rows;
    the two restricted function graphs themselves belong to their respective
    source models. -/
theoremₛ js_cover_common_critical_native_restriction_graph_from_actual_comparison_l
    {ω μ K OwnerX OwnerR c d OwnerY OwnerS compareGraph high highImage κ n D
      X R K₀ K' Y S A f f' : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K OwnerX OwnerR)
    (targetTransitive : M.TransitiveSet OwnerY)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c OwnerX OwnerR)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d OwnerY OwnerS)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d OwnerX OwnerY compareGraph)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) OwnerX compareGraph high highImage)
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
    (graphImage : Rd_entry_d f f' compareGraph) :
    ∃ σ, M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ compareGraph X ∧
      (∀ i x, M.mem i A → (Rd_entry_d i x σ ↔ Rd_entry_d i x compareGraph)) ∧
      ∃ B B' g g',
        M.mem B X ∧ M.mem B' Y ∧
        M.mem g X ∧ M.mem g' Y ∧
        Fn0_d A B g ∧ Fn0_d A B' g' ∧
        (∀ i x, Rd_entry_d i x g ↔ M.mem i A ∧ Rd_entry_d i x f) ∧
        (∀ i x, Rd_entry_d i x g' ↔ M.mem i A ∧ Rd_entry_d i x f') ∧
        (∀ i x, M.mem i A → Rd_entry_d i x g →
          ∃ x', Rd_entry_d i x' g' ∧ Rd_entry_d x x' compareGraph) ∧
        (∀ i x', M.mem i A → Rd_entry_d i x' g' →
          ∃ x, Rd_entry_d i x g ∧ Rd_entry_d x x' compareGraph) ∧
        (∀ i x x', M.mem i A → Rd_entry_d i x g →
          (Rd_entry_d x x' compareGraph ↔ Rd_entry_d i x' g')) ∧
        (∀ i x x' x'', M.mem i A → Rd_entry_d i x g →
          Rd_entry_d i x' g' → Rd_entry_d i x'' g' →
          Rd_entry_d x x' compareGraph → Rd_entry_d x x'' compareGraph → x' = x'') := by
  obtainₛ σ, hσCompare := ⟪compareGraph ↾ X⟫ using (kp_pair_l (ZF.modelsKP Z))
  have lowRow (i x : M.Domain) (hiA : M.mem i A) :
      Rd_entry_d i x σ ↔ Rd_entry_d i x compareGraph := by
    have hiX : M.mem i X := source.transitive A hAX i hiA
    exact (hσCompare.2 i x).trans (and_iff_right hiX)
  obtain_dep ⟨B, B', g, g', hBX, hB'Y, hgX, hg'Y, hgFn, hg'Fn,
    hgRead, hg'Read, sourceRead, targetRead, exactRelation, targetUnique⟩ :=
    js_cover_common_critical_native_restriction_graph_l Z owner targetTransitive
      ownerModel targetModel compare critical κBelowHigh source target hXOwner hnω hD
      hf hf' hfX hf'Y hAX hAY hAD hσCompare graphImage
  exact ⟨σ, hσCompare, lowRow, B, B', g, g', hBX, hB'Y, hgX, hg'Y,
    hgFn, hg'Fn, hgRead, hg'Read, sourceRead, targetRead, exactRelation,
    targetUnique⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
