import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackComparisonSuccessorBound
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxMeasureSuccessorPrefix

/-! # Jensen–Steel 4.24 的非普遍比较截点 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Claim 1 的第一投影情形。凝聚在 `R` 中给出反射候选 `X₀` 的初段。
    实际遗漏集把它的高度压到 `R` 的内部 `α⁺` 以下。比较两侧在该截点以下
    的原行一致性把同一候选放到 `U` 的原早行，再沿同一反射图搬回比较末行。 -/
theoremₛ js_stack_nonuniversal_candidate_from_reflected_successor_l
    {ω α Ω len T Q J lastCode lastRel N θ G B X η P A
      H V c d Hmem Vmem π Q₀ earlyCode earlyRel N₀ E b θ₀ G₀ B₀
      R r Rseq F Rmem lam X₀ η₀ P₀ A₀ L e Xmem : M.Domain}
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
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) Rseq r)
    (ownerIndexed : Je_seq_indexed_d Rseq) (earlyIndexed : Je_seq_indexed_d E)
    (agrees : ∀ i κ ext p, M.mem i lam → Rd_triple_d p i κ ext →
      (M.mem p Rseq ↔ M.mem p E))
    (condensed : M.mem X₀ R) (oη₀ : M.IsOrdinal η₀)
    (candidateLevel : Ra_level_d P₀ X₀) (candidateHeight : Ra_height_d η₀ X₀)
    (candidatePassive : Je_seq_passive_cut_d Rseq η₀ P₀)
    (candidateTop : Js_stack_top_rows_d Rseq η₀ A₀)
    (cut : Ra_cut_d P₀ X₀ L) (pred : Spred_d (kp_pair_l (ZF.modelsKP Z)) e X₀ L Xmem)
    (projectum : Ra_pr1_d (ZF.modelsKP Z) ω e X₀ α)
    (candidateImage : Rd_entry_d X₀ X π) (heightImage : Rd_entry_d η₀ η π)
    (lastHeightImage : Rd_entry_d θ₀ θ π)
    (passiveImage : Rd_entry_d P₀ P π) (lastPassiveImage : Rd_entry_d G₀ G π)
    (topImage : Rd_entry_d A₀ A π) (lastTopImage : Rd_entry_d B₀ B π) :
    Js_stack_candidate_reflection_d Z ω Ω Q θ G B X η P A ∧
      M.mem X N ∧ M.mem η θ ∧ Je_seq_passive_cut_d G η P ∧ Js_stack_top_rows_d G η A := by
  obtain ⟨a, oa, pLevel⟩ := candidateLevel
  have trX₀ := ja_value_trans_l (ZF.models_kpi_l Z) pLevel
  obtain_dep ⟨ρ, actualProjectum, covered⟩ := ra_pr1_exists_l Z owner.omega pred trX₀
  have coveredα : M.MemberSubset α X₀ :=
    (Ra_pr1_d.unique_l (ZF.modelsKP Z) actualProjectum projectum) ▸ covered
  obtain_dep ⟨D, omitted, query⟩ := projectum.2.1
  obtain_dep ⟨short, _, _, _, _, _⟩ :=
    js_stack_candidate_first_omission_bound_l Z owner next oRIndex ownerLevel acceptable ownerIndexed
      condensed oη₀ ⟨a, oa, pLevel⟩ candidateHeight candidatePassive cut pred coveredα query omitted
  obtain ⟨oLam, _, _, _, _⟩ := js_phalanx_internal_successor_numbering_l Z owner next
  have below : M.MemberSubset η₀ lam := oLam.transitive η₀ short
  have heightLe : M.MemberSubset η₀ θ₀ := fun i hi => earlyCut i (below i hi)
  have passive : Je_seq_passive_cut_d E η₀ P₀ := by
    intro p
    refine (candidatePassive p).trans (and_congr_left fun index => ?_)
    obtain_dep ⟨i, iη₀, κ, ext, row⟩ := index
    exact agrees i κ ext p (below i iη₀) row
  have top : Js_stack_top_rows_d E η₀ A₀ := by
    intro p
    refine (candidateTop p).trans (and_congr_left fun index => ?_)
    obtain_dep ⟨κ, ext, row⟩ := index
    exact agrees η₀ κ ext p short row
  have indexedP₀ : Je_seq_indexed_d P₀ :=
    fun p hp => ownerIndexed p ((candidatePassive p).mp hp).1
  have agreesBelow i κ ext p (hi : M.mem i η₀) (row : Rd_triple_d p i κ ext) :
      M.mem p P₀ ↔ M.mem p E :=
    ⟨fun hp => ((passive p).mp hp).1, fun hp => (passive p).mpr ⟨hp, i, hi, κ, ext, row⟩⟩
  obtain_dep ⟨_, _, _, _, _, _, _, _, candidateEarlyLevel⟩ :=
    stacking_shared_passive_prefix_l Z (lam := η₀) oa pLevel candidateHeight
      (fun _ hi => hi) indexedP₀ earlyIndexed agreesBelow
  have reflected : Js_stack_candidate_reflection_d Z ω Ω Q θ G B X η P A :=
    ⟨H, V, c, d, Hmem, Vmem, π, Q₀, α, earlyCode, earlyRel, N₀, E, a, b,
      X₀, η₀, θ₀, P₀, A₀, G₀, B₀, trH, trV, src, dst, reflect, tableImage, nodeImage,
      earlyRow, earlyTag, oa, ob, oη₀, oθ₀, heightLe, candidateEarlyLevel, earlyLevel,
      candidateHeight, earlyHeight, passive, earlyPassive, top, earlyTop,
      candidateImage, heightImage, lastHeightImage, passiveImage, lastPassiveImage,
      topImage, lastTopImage⟩
  have strict : M.mem η θ :=
    (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega src dst reflect heightImage lastHeightImage).mp
      (earlyCut η₀ short)
  rcases js_stack_candidate_in_comparison_last_l Z owner.omega diagram lastRow lastTag reflected
      with same | proper
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) θ (same.2.1 ▸ strict)).elim
  · exact ⟨reflected, proper⟩

/-- 一个子集在原 Jensen 序列中的首次出现。宏指标 `a` 是实际产生该子集的
    后继步的前驱，并且前驱不早于原并栈。 -/
structure Js_stack_subset_birth_d (G U Ω b β D a X Y : M.Domain) : Prop where
  ordinal : M.IsOrdinal a
  before_cut : M.mem a β
  after_stack : M.MemberSubset b a
  predecessor : Ja_value_d G a X
  step : Ja_step_d G X Y
  subset : M.MemberSubset D Ω
  absent : ¬ M.mem D U
  new_member : M.mem D Y
  missing : ¬ M.mem D X
  least : ∀ {i X' Y'}, M.mem i a → Ja_value_d G i X' → Ja_step_d G X' Y' → ¬ M.mem D Y'

variable (k : M.Models KP) in
private set_predicate Js_stack_subset_birth_row_d / js_stack_subset_birth_row_m (G D a) in M using k :=
  ⟪∃ X Y, Ja_value_d(G, a, X) ∧ ja_step_sat_l(G, X, Y) ∧ D ∈ Y⟫

include Z in
private theoremₛ js_stack_first_subset_birth_l
    {G U Ω b β L D : M.Domain}
    (ob : M.IsOrdinal b) (oβ : M.IsOrdinal β)
    (stack : Ja_value_d G b U) (cutLevel : Ja_value_d G β L)
    (dL : M.mem D L) (sub : M.MemberSubset D Ω) (absent : ¬ M.mem D U) :
    ∃ a X Y, Js_stack_subset_birth_d G U Ω b β D a X Y := by
  let k := ZF.modelsKP Z
  obtainₛ S, read := ⟪i ∈ β | Js_stack_subset_birth_row_d(G, D, i)⟫
  obtain_dep ⟨j, jβ, W, jLevel, T, jStep, dT⟩ := (ja_value_equation_l (ZF.models_kpi_l Z) cutLevel D).mp dL
  obtain_dep ⟨a, ha, minimal⟩ := KP.mem_minimal_exists_d k
    ⟨j, (read j).mpr ⟨jβ, W, T, jLevel, jStep, dT⟩⟩
  obtain_dep ⟨aβ, X, Y, pre, step, dY⟩ := (read a).mp ha
  have oa := oβ.mem aβ
  have least {i X' Y' : M.Domain} (ia : M.mem i a) (lev : Ja_value_d G i X')
      (step' : Ja_step_d G X' Y') (dY' : M.mem D Y') : False :=
    minimal i ((read i).mpr ⟨oβ.transitive a aβ i ia, X', Y', lev, step', dY'⟩) ia
  have dX : ¬ M.mem D X := by
    intro present
    obtain_dep ⟨i, ia, X', lev, Y', step', dY'⟩ := (ja_value_equation_l (ZF.models_kpi_l Z) pre D).mp present
    exact least ia lev step' dY'
  have after : M.MemberSubset b a := by
    rcases KP.ordinal_trichotomy_l k ob oa with eq | lt | gt
    · exact fun i hi => eq ▸ hi
    · exact oa.transitive b lt
    · exact (absent ((ja_value_equation_l (ZF.models_kpi_l Z) stack D).mpr ⟨a, gt, X, pre, Y, step, dY⟩)).elim
  exact ⟨a, X, Y, oa, aβ, after, pre, step, sub, absent, dY, dX, least⟩

include Z in
private theoremₛ js_stack_subset_diagonal_l
    {Ω U f G n N : M.Domain}
    (on : M.IsOrdinal n) (lastLevel : Ja_value_d G n N)
    (ΩN : M.mem Ω N) (uN : M.mem U N) (fN : M.mem f N)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f U Ω) :
    ∃ D, M.mem D N ∧ M.MemberSubset D Ω ∧ ¬ M.mem D U := by
  let φ : Delta0UnarySchema 2 :=
    { code := closedₛ Formula.existsMem (.bound 1)
        (.conj (rd_entry0_m .newest (.bound 1) (.bound 3)) (.neg (.mem (.bound 1) .newest)))
      delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (.neg (.mem ..))) }
  let ρ : Env M 2 := ⟨Fin.cases U (fun _ => f), fun _ => U⟩
  have sat i : φ.toUnarySchema.denote ρ i ↔
      ∃ x, M.mem x U ∧ Rd_entry_d x i f ∧ ¬ M.mem i x := by
    simp only [φ, ρ, schema_read, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1] <;> rfl
  obtain_dep ⟨D, dN, read⟩ := ja_separation_l Z on lastLevel ΩN φ ρ (Fin.cases uN (fun _ => fN))
  have diagonal i : M.mem i D ↔ M.mem i Ω ∧ ∃ x, M.mem x U ∧ Rd_entry_d x i f ∧ ¬ M.mem i x :=
    (read i).trans (and_congr_right fun _ => sat i)
  refine ⟨D, dN, fun i hi => ((diagonal i).mp hi).1, ?_⟩
  intro dU
  obtain_dep ⟨i, iΩ, di⟩ := inj.1.2.2 D dU
  have contrary : M.mem i D ↔ ¬ M.mem i D := by
    constructor
    · intro hi
      obtain_dep ⟨_, x, _, xi, out⟩ := (diagonal i).mp hi
      exact (inj.2 x D i xi di) ▸ out
    · intro hi
      exact (diagonal i).mpr ⟨iΩ, D, dU, di, hi⟩
  classical
  by_cases hi : M.mem i D
  · exact contrary.mp hi hi
  · exact hi (contrary.mpr hi)

include Z in
/-- Claim 2 的严格缺口给出一个真实的 `Ω` 子集。先用末模型的内部 `Ω⁺`
    初段编号实际并栈，再在末模型内对角分离。可接受性把对角子集放回该截取，
    且 `Ω` 的内部基数性确保并栈已含末模型的所有更小有界子集。 -/
theoremₛ js_stack_successor_gap_of_comparison_prefix_l
    {ω Ω F N R G n U b δ lam : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω F N R)
    (next : Js_internal_cardinal_successor_d Z N Ω lam)
    (on : M.IsOrdinal n) (lastLevel : Ja_value_d G n N)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) G n)
    (cardinalΩ : ∀ ξ f, M.mem ξ Ω → M.mem f N → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ξ Ω)
    (ob : M.IsOrdinal b) (oδ : M.IsOrdinal δ)
    (stack : Ja_value_d G b U) (height : Ra_height_d δ U) (ΩU : M.mem Ω U)
    (gap : M.mem δ lam) :
    ∃ β L D a X Y f, M.mem β n ∧ M.IsLimitOrdinal β ∧ Ja_value_d G β L ∧
      Ra_height_d lam L ∧ M.mem U L ∧ M.mem D L ∧ M.mem D N ∧
      Js_stack_subset_birth_d G U Ω b β D a X Y ∧
      M.mem f Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Ω ∧
      (∀ ξ E, M.mem ξ Ω → M.mem E N → M.MemberSubset E ξ → M.mem E U) := by
  obtain_dep ⟨oLam, Ωlam, lamN, cardinalLam, numbering⟩ :=
    js_phalanx_internal_successor_numbering_l Z source next
  obtain_dep ⟨β, L, βn, _, limβ, cutLevel, prefixHeight⟩ :=
    js_phalanx_successor_canonical_prefix_l Z source on lastLevel next
  have bβ : M.mem b β := by
    have no (sub : M.MemberSubset β b) : False :=
      KP.mem_irrefl_d (ZF.modelsKP Z) δ ((height δ).mpr
        ⟨ja_value_mono_l (ZF.models_kpi_l Z) sub cutLevel stack δ ((prefixHeight δ).mp gap).1, oδ⟩)
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ob limβ.1 with eq | lt | gt
    · exact (no (fun i hi => eq.symm ▸ hi)).elim
    · exact lt
    · exact (no (ob.transitive β gt)).elim
  have uL := ja_value_mem_l (ZF.models_kpi_l Z) bβ stack cutLevel
  have intoLast := ja_value_mono_l (ZF.models_kpi_l Z) (on.transitive β βn) cutLevel lastLevel
  have bN := on.transitive β βn b bβ
  obtain_dep ⟨ξ, e, ξlam, eL, eInj⟩ :=
    ja_limit_set_small_l Z source.omega limβ cutLevel prefixHeight uL
  obtain_dep ⟨g, gN, gInj⟩ := numbering ξ ξlam
  have ξN := source.transitive lam lamN ξ ξlam
  obtain_dep ⟨q, qN, qInj⟩ := ja_comp_inj_l Z on lastLevel (intoLast U uL) ξN
    source.cardinal_mem (intoLast e eL) gN eInj gInj
  obtain_dep ⟨D, dN, subD, dU⟩ :=
    js_stack_subset_diagonal_l Z on lastLevel source.cardinal_mem (intoLast U uL) qN qInj
  have oΩ := oLam.mem Ωlam
  have dL : M.mem D L := ra_acceptable_initial_subset_l Z on lastLevel acceptable βn cutLevel
    oΩ ((prefixHeight Ω).mp Ωlam).1 lamN (fun i hi => ((prefixHeight i).mp hi).1)
    (js_phalanx_no_small_injection_l Z source oLam lamN cardinalLam Ω Ωlam) dN subD
  obtain_dep ⟨a, X, Y, birth⟩ :=
    js_stack_first_subset_birth_l Z ob limβ.1 stack cutLevel dL subD dU
  have ΩX := ja_value_mono_l (ZF.models_kpi_l Z) birth.after_stack stack birth.predecessor Ω ΩU
  have ΩY := (ja_step_spec_l (ZF.models_kpi_l Z) birth.step).2.1 Ω ΩX
  obtain_dep ⟨f, fY, injective⟩ := acceptable a (on.transitive β βn a birth.before_cut)
    X Y birth.predecessor birth.step Ω ΩY oΩ ⟨D, birth.new_member, birth.missing, birth.subset⟩
  refine ⟨β, L, D, a, X, Y, f, βn, limβ, cutLevel, prefixHeight, uL, dL, dN, birth, fY, injective, ?_⟩
  have coversΩ := ja_value_trans_l (ZF.models_kpi_l Z) stack Ω ΩU
  intro ν E νΩ eN sub
  exact ra_acceptable_initial_subset_l Z on lastLevel acceptable bN stack (oΩ.mem νΩ)
    (coversΩ ν νΩ) source.cardinal_mem coversΩ
    (js_phalanx_no_small_injection_l Z source oΩ source.cardinal_mem cardinalΩ ν νΩ) eN sub

/-- 消费原并栈在比较末行的后继基数上界和原候选读回。等高时，并栈是末行
    的实际被动后继截取。严格较低时，产生一个在该截取中实际出现、却不被原档案
    任何一条候选覆盖的子集。 -/
theoremₛ js_stack_nonuniversal_successor_cut_or_omitted_birth_l
    {ω Ω F N R G n C E U b δ lam : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω F N R)
    (next : Js_internal_cardinal_successor_d Z N Ω lam)
    (on : M.IsOrdinal n) (lastLevel : Ja_value_d G n N)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) G n)
    (cardinalΩ : ∀ ξ f, M.mem ξ Ω → M.mem f N → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ξ Ω)
    (ob : M.IsOrdinal b) (oδ : M.IsOrdinal δ)
    (stack : Ja_value_d G b U) (height : Ra_height_d δ U) (ΩU : M.mem Ω U)
    (passive : Je_seq_passive_cut_d G δ E) (bound : M.MemberSubset δ lam)
    (members : ∀ x, M.mem x U ↔
      ∃ r X η P A, M.mem r C ∧ Rd_quad_d r X η P A ∧ M.mem x X) :
    (∃ β L, M.mem β n ∧ M.mem L N ∧ M.IsLimitOrdinal β ∧
      Ja_value_d G β L ∧ Ra_height_d lam L ∧ U = L ∧ δ = lam ∧ Je_seq_passive_cut_d G lam E) ∨
      ∃ β L D a X Y f,
        M.mem δ lam ∧ M.mem β n ∧ M.IsLimitOrdinal β ∧ Ja_value_d G β L ∧
        Ra_height_d lam L ∧ M.mem U L ∧ M.mem D L ∧ M.mem D N ∧
        Js_stack_subset_birth_d G U Ω b β D a X Y ∧
        M.mem f Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Ω ∧
        (∀ ξ S, M.mem ξ Ω → M.mem S N → M.MemberSubset S ξ → M.mem S U) ∧
        ∀ {r P ζ Q A}, M.mem r C → Rd_quad_d r P ζ Q A → ¬ M.mem D P := by
  obtain ⟨oLam, _, _, _, _⟩ := js_phalanx_internal_successor_numbering_l Z source next
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oδ oLam with eq | lt | gt
  · obtain_dep ⟨β, L, βn, lN, limβ, cutLevel, hL⟩ :=
      js_phalanx_successor_canonical_prefix_l Z source on lastLevel next
    have hU : Ra_height_d lam U := eq ▸ height
    have bβ := ja_index_le_of_ordinals_l Z source.omega ob limβ.1 stack cutLevel
      (fun i hi oi => ((hL i).mp ((hU i).mpr ⟨hi, oi⟩)).1)
    have βb := ja_index_le_of_ordinals_l Z source.omega limβ.1 ob cutLevel stack
      (fun i hi oi => ((hU i).mp ((hL i).mpr ⟨hi, oi⟩)).1)
    have indexEq := Z.1.eq_of_same_members b β (fun i => ⟨bβ i, βb i⟩)
    have carrierEq := ja_value_unique_l (ZF.models_kpi_l Z) (indexEq ▸ stack) cutLevel
    exact Or.inl ⟨β, L, βn, lN, limβ, cutLevel, hL, carrierEq, eq, eq ▸ passive⟩
  · obtain_dep ⟨β, L, D, a, X, Y, f, βn, limβ, cutLevel, hL, uL, dL, dN, birth,
      fY, injective, low⟩ := js_stack_successor_gap_of_comparison_prefix_l Z source next on
        lastLevel acceptable cardinalΩ ob oδ stack height ΩU lt
    refine Or.inr ⟨β, L, D, a, X, Y, f, lt, βn, limβ, cutLevel, hL, uL, dL, dN, birth,
      fY, injective, low, ?_⟩
    intro r P ζ Q A hr row dP
    exact birth.absent ((members D).mpr ⟨r, P, ζ, Q, A, hr, row, dP⟩)
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) lam (bound lam gt)).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
