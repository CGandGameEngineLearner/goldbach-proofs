import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.StackNonuniversalComparisonSuccessorCut
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRestriction

/-! # Jensen–Steel 4.24 Claim 1 的反射候选初段 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- 沿原反射图拉回候选的原生谓词迹与序数高度。将同一图限制到实际候选后，
    带谓词的 Jensen 弱凝聚给出原像的层证书。 -/
theoremₛ js_stack_reflected_candidate_native_level_l
    {ω H V c d Hmem Vmem π X₀ X η₀ η P₀ P L₀ L e Xmem₀ : M.Domain}
    (hw : M.IsOmega ω) (trH : M.TransitiveSet H) (trV : M.TransitiveSet V)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c H Hmem) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d V Vmem)
    (reflect : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d H V π)
    (candidateImage : Rd_entry_d X₀ X π) (heightImage : Rd_entry_d η₀ η π)
    (passiveImage : Rd_entry_d P₀ P π) (traceImage : Rd_entry_d L₀ L π)
    (upperLevel : Ra_level_d P X) (oη : M.IsOrdinal η) (upperHeight : Ra_height_d η X)
    (upperTrace : Ra_cut_d P X L) (lowerPred : Spred_d (kp_pair_l (ZF.modelsKP Z)) e X₀ L₀ Xmem₀) :
    Ra_level_d P₀ X₀ ∧ M.IsOrdinal η₀ ∧ Ra_height_d η₀ X₀ ∧ Ra_cut_d P₀ X₀ L₀ := by
  obtain ⟨a, oa, xLevel⟩ := upperLevel
  have trX := ja_value_trans_l (ZF.models_kpi_l Z) xLevel
  have xH := reflect.1.1.input_mem_of_pairMember candidateImage
  have ηH := reflect.1.1.input_mem_of_pairMember heightImage
  have trX₀ : M.TransitiveSet X₀ := by
    intro x hx y hy
    have xInShell := trH X₀ xH x hx
    obtain_dep ⟨x', _, xx'⟩ := reflect.1.1.2.2 x xInShell
    obtain_dep ⟨y', _, yy'⟩ := reflect.1.1.2.2 y (trH x xInShell y hy)
    exact (reflect.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst yy' candidateImage).mpr
      (trX x' ((reflect.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst xx' candidateImage).mp hx) y'
        ((reflect.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst yy' xx').mp hy))
  let env (A Y B : M.Domain) : Env M 3 :=
    ⟨Fin.cases A (Fin.cases Y (fun _ => B)), fun _ => A⟩
  have cutRead (A Y B : M.Domain) :
      Formula.satisfies (env A Y B) (ra_cut_m (.bound 0) (.bound 1) (.bound 2)) ↔
        Ra_cut_d A Y B := by
    rw [ra_cut_sat_l] <;> rfl
  have cutTransfer := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw trH trV src dst reflect (n := 3)
    (ra_cut_m (.bound 0) (.bound 1) (.bound 2))
    (ra_cut_m_freeClosed _ _ _ rfl rfl rfl) (ra_cut_delta_l ..)
    (env P₀ X₀ L₀) (env P X L) (Fin.cases passiveImage (Fin.cases candidateImage (fun _ => traceImage)))
  have lowerTrace := (cutRead P₀ X₀ L₀).mp (cutTransfer.mpr ((cutRead P X L).mpr upperTrace))
  obtainₛ z, hz := ⟪∅[M]⟫
  let pureH : Spred_d (kp_pair_l (ZF.modelsKP Z)) c H z Hmem := src.empty_pred_l (kp_pair_l (ZF.modelsKP Z)) hz
  let pureV : Spred_d (kp_pair_l (ZF.modelsKP Z)) d V z Vmem := dst.empty_pred_l (kp_pair_l (ZF.modelsKP Z)) hz
  have ambient : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c Hmem d Vmem π pureH.1 pureV.1 :=
    ⟨reflect.1, fun p hp _ ρ σ same => smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw src.1 dst.1 reflect p hp ρ σ same⟩
  have oη₀ := (Spred_s0map_d.ordinal_l (ZF.modelsKP Z) pureH pureV ambient trH trV heightImage).mpr oη
  have lowerHeight : Ra_height_d η₀ X₀ := by
    intro x
    have read (hx : M.mem x H) : M.mem x η₀ ↔ M.mem x X₀ ∧ M.IsOrdinal x := by
      obtain_dep ⟨y, _, xy⟩ := reflect.1.1.2.2 x hx
      exact (reflect.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst xy heightImage).trans
        ((upperHeight y).trans
          (and_congr (reflect.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst xy candidateImage).symm
            (Spred_s0map_d.ordinal_l (ZF.modelsKP Z) pureH pureV ambient trH trV xy).symm))
    exact ⟨fun hx => (read (trH η₀ ηH x hx)).mp hx,
      fun hx => (read (trH X₀ xH x hx.1)).mpr hx⟩
  obtain ⟨x, hx⟩ := lowerPred.1.2.1
  obtain_dep ⟨y, _, xy⟩ := reflect.1.1.2.2 x (trH X₀ xH x hx)
  have yX := (reflect.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst xy candidateImage).mp hx
  obtain_dep ⟨f, Xmem, upperPred⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨y, yX⟩
    (fun p hp => (upperTrace.1 p hp).1)
  obtain_dep ⟨j, restricted, _originalEdges⟩ :=
    Spred_s0map_d.restrict_l Z pureH pureV ambient trH trV candidateImage traceImage
      lowerPred upperPred trX₀ trX
  have elementary : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) X₀ L₀ X L j :=
    ⟨e, Xmem₀, f, Xmem, lowerPred, upperPred, restricted⟩
  obtain ⟨b, ob, lev⟩ := spred_sigma1_condensation_l (kp_pair_l (ZF.modelsKP Z)) Z hw trX₀ oa
    (ja_value_trace_l (ZF.models_kpi_l Z) oa xLevel upperTrace) elementary
  have passiveLevel := ja_value_congr_l (ZF.models_kpi_l Z) ob lev (fun p hp =>
    ((ra_cut_iff_l.mp lowerTrace) p).trans (and_iff_right hp))
  exact ⟨⟨b, ob, passiveLevel⟩, oη₀, lowerHeight, lowerTrace⟩

include Z in
/-- 小反射壳中的候选高度严格低于 Ω。原左末模型覆盖 Ω，且它的实际被动
    截取与候选迹相合。宏层指标比较因此把候选放进原左末模型。 -/
theoremₛ js_stack_reflected_candidate_mem_owner_l
    {ω Ω μ H X₀ η₀ P₀ R Rseq r : M.Domain}
    (hw : M.IsOmega ω) (trH : M.TransitiveSet H)
    (ambientCardinal : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (μΩ : M.mem μ Ω)
    (smallShell : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) H μ) (ηH : M.mem η₀ H)
    (candidateLevel : Ra_level_d P₀ X₀) (oη₀ : M.IsOrdinal η₀)
    (candidateHeight : Ra_height_d η₀ X₀)
    (ownerPassive : Je_seq_passive_cut_d Rseq η₀ P₀)
    (ownerIndexed : Je_seq_indexed_d Rseq)
    (or₀ : M.IsOrdinal r) (ownerLevel : Ja_value_d Rseq r R) (ownerHeight : Ra_height_d Ω R) :
    M.mem X₀ R := by
  have impossible (sub : M.MemberSubset Ω η₀) : False := by
    have inShell : M.MemberSubset Ω H := fun x hx => trH η₀ ηH x (sub x hx)
    obtain_dep ⟨_, inc⟩ := ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) inShell
    obtain_dep ⟨_, bound⟩ := smallShell
    exact ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z ambientCardinal μΩ
      (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inc bound)
  have ηΩ : M.mem η₀ Ω := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oη₀ ambientCardinal.1 with same | lt | gt
    · exact (impossible (fun x hx => same.symm ▸ hx)).elim
    · exact lt
    · exact (impossible (oη₀.transitive Ω gt)).elim
  obtain ⟨a, oa, lev⟩ := candidateLevel
  have trX₀ := ja_value_trans_l (ZF.models_kpi_l Z) lev
  have samePredicate (p : M.Domain) (hp : M.mem p X₀) : M.mem p P₀ ↔ M.mem p Rseq := by
    refine ⟨fun h => ((ownerPassive p).mp h).1, ?_⟩
    intro h
    obtain_dep ⟨i, κ, F, oi, row⟩ := ownerIndexed p h
    have iX₀ : M.mem i X₀ := by
      obtain_dep ⟨_, _, outer⟩ := row
      exact (outer.mem_l M trX₀ hp).1
    exact (ownerPassive p).mpr ⟨h, i, (candidateHeight i).mpr ⟨iX₀, oi⟩, κ, F, row⟩
  have nativeLevel := ja_value_congr_l (ZF.models_kpi_l Z) oa lev samePredicate
  have indexLe := ja_index_le_of_ordinals_l Z hw oa or₀ nativeLevel ownerLevel
    (fun x hx ox => ((ownerHeight x).mp (ambientCardinal.1.transitive η₀ ηΩ x
      ((candidateHeight x).mpr ⟨hx, ox⟩))).1)
  have ar : M.mem a r := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa or₀ with same | lt | gt
    · have eq := ja_value_unique_l (ZF.models_kpi_l Z) (same ▸ nativeLevel) ownerLevel
      have ηR := ((ownerHeight η₀).mp ηΩ).1
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) η₀ ((candidateHeight η₀).mpr ⟨eq.symm ▸ ηR, oη₀⟩)).elim
    · exact lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) r (indexLe r gt)).elim
  exact ja_value_mem_l (ZF.models_kpi_l Z) ar nativeLevel ownerLevel

include Z in
/-- 同一次反射给出候选的层、原生迹和在原左末模型中的成员性。原第一投射仍
    在同一个候选结构码上计算，原右树的早行及末行交给后继截点定理。 -/
theoremₛ js_stack_nonuniversal_candidate_from_small_reflection_l
    {ω α Ω μ len T Q J lastCode lastRel N θ G B X η P A
      H V c d Hmem Vmem π Q₀ earlyCode earlyRel N₀ E b θ₀ G₀ B₀
      R r Rseq F Rmem lam X₀ η₀ P₀ A₀ L₀ e Xmem₀ L : M.Domain}
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω len T Q J)
    (lastRow : Rd_entry_d Ω lastCode Q) (lastTag : KPair_d M lastCode N lastRel)
    (trH : M.TransitiveSet H) (trV : M.TransitiveSet V)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c H Hmem) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d V Vmem)
    (reflect : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d H V π)
    (tableImage : Rd_entry_d Q₀ Q π) (nodeImage : Rd_entry_d α Ω π)
    (earlyRow : Rd_entry_d α earlyCode Q₀) (earlyTag : KPair_d M earlyCode N₀ earlyRel)
    (ob : M.IsOrdinal b) (oθ₀ : M.IsOrdinal θ₀)
    (earlyLevel : Ja_value_d E b N₀) (earlyHeight : Ra_height_d θ₀ N₀)
    (earlyPassive : Je_seq_passive_cut_d E θ₀ G₀) (earlyTop : Js_stack_top_rows_d E θ₀ B₀)
    (earlyCut : M.MemberSubset lam θ₀)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω α F R Rmem)
    (next : Js_internal_cardinal_successor_d Z R α lam)
    (oRIndex : M.IsOrdinal r) (ownerLevel : Ja_value_d Rseq r R)
    (ownerHeight : Ra_height_d Ω R)
    (ambientCardinal : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (μΩ : M.mem μ Ω)
    (smallShell : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) H μ)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) Rseq r)
    (ownerIndexed : Je_seq_indexed_d Rseq) (earlyIndexed : Je_seq_indexed_d E)
    (agrees : ∀ i κ ext p, M.mem i lam → Rd_triple_d p i κ ext →
      (M.mem p Rseq ↔ M.mem p E))
    (upperLevel : Ra_level_d P X) (oη : M.IsOrdinal η) (upperHeight : Ra_height_d η X)
    (upperTrace : Ra_cut_d P X L) (lowerPred : Spred_d (kp_pair_l (ZF.modelsKP Z)) e X₀ L₀ Xmem₀)
    (candidatePassive : Je_seq_passive_cut_d Rseq η₀ P₀)
    (candidateTop : Js_stack_top_rows_d Rseq η₀ A₀)
    (projectum : Ra_pr1_d (ZF.modelsKP Z) ω e X₀ α)
    (candidateImage : Rd_entry_d X₀ X π) (heightImage : Rd_entry_d η₀ η π)
    (lastHeightImage : Rd_entry_d θ₀ θ π)
    (passiveImage : Rd_entry_d P₀ P π) (lastPassiveImage : Rd_entry_d G₀ G π)
    (topImage : Rd_entry_d A₀ A π) (lastTopImage : Rd_entry_d B₀ B π)
    (traceImage : Rd_entry_d L₀ L π) :
    Js_stack_candidate_reflection_d Z ω Ω Q θ G B X η P A ∧
      M.mem X N ∧ M.mem η θ ∧ Je_seq_passive_cut_d G η P ∧ Js_stack_top_rows_d G η A := by
  obtain ⟨candidateLevel, oη₀, candidateHeight, cut⟩ :=
    js_stack_reflected_candidate_native_level_l Z owner.omega trH trV src dst reflect
      candidateImage heightImage passiveImage traceImage upperLevel oη upperHeight upperTrace lowerPred
  have condensed := js_stack_reflected_candidate_mem_owner_l Z owner.omega trH ambientCardinal μΩ
    smallShell (reflect.1.1.input_mem_of_pairMember heightImage)
    candidateLevel oη₀ candidateHeight candidatePassive ownerIndexed oRIndex ownerLevel ownerHeight
  exact js_stack_nonuniversal_candidate_from_reflected_successor_l Z diagram lastRow lastTag
    trH trV src dst reflect tableImage nodeImage earlyRow earlyTag ob oθ₀ earlyLevel earlyHeight
    earlyPassive earlyTop earlyCut owner next oRIndex ownerLevel acceptable ownerIndexed earlyIndexed
    agrees condensed oη₀ candidateLevel candidateHeight candidatePassive candidateTop cut lowerPred
    projectum candidateImage heightImage lastHeightImage passiveImage lastPassiveImage topImage lastTopImage

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
