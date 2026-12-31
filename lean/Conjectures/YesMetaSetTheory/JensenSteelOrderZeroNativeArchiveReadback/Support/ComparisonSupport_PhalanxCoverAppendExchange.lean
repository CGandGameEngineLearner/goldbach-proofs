import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxMeasureEndpoint
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxTablesPrefix

/-! # 反射根的共同交换层

Jensen–Steel Claim 5.5。旧交换序数属于同一张原树表。追加的交换值为
`κ`。若旧交换值严格小于 `κ`，反射模型中的短双射图降到两侧共同层，
从而也属于原树的末模型。每个旧节点与反射根使用同一个实际谓词截面。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 新交换表保留旧值。每个旧交换层有实际原操作、原模型码和共有的谓词截面。 -/
structure Js_cover_appended_exchanges_d (t s Q E L L' Ebar Wbar κ : M.Domain) : Prop where
  graph : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) L' s
  rows : ∀ i cut, Rd_entry_d i cut L' ↔ Rd_entry_d i cut L ∨ i = t ∧ cut = κ
  ordinal : M.IsOrdinal κ
  cardinals : ∀ i cut, Rd_entry_d i cut L' →
    (cut = κ ∨ M.mem cut κ) ∧ M.mem cut Wbar ∧
      ∀ ζ f, M.mem ζ cut → M.mem f Wbar → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ cut
  sections : ∀ i cut, Rd_entry_d i cut L →
    ∃ c p κ₀ ℓ F X R A b C H, Rd_entry_d i c Q ∧ Rd_entry_d i p E ∧
      It_payload_d p κ₀ ℓ F ∧ KPair_d M c X R ∧ M.MemberSubset C X ∧
      Ja_value_d A b C ∧ Ja_value_d Ebar b C ∧ Ra_height_d cut C ∧
      Ra_cut_d A C H ∧ Ra_cut_d Ebar C H

private theoremₛ js_cover_reflected_exchange_cardinal_l
    {ω K Wbar R V P Ebar μ τ κ cut : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K Wbar R) (oμ : M.IsOrdinal μ)
    (model : Ja_value_d Ebar μ Wbar) (acceptable : Ra_acceptable_d (ZF.modelsKP Z) Ebar μ)
    (τμ : M.mem τ μ) (shared : Ja_value_d Ebar τ V) (height : Ra_height_d κ V)
    (tipSub : M.MemberSubset V P) (κWbar : M.mem κ Wbar) (oκ : M.IsOrdinal κ)
    (lim : M.IsLimitOrdinal cut) (bound : cut = κ ∨ M.mem cut κ)
    (κCard : ∀ ζ f, M.mem ζ κ → M.mem f Wbar → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ κ)
    (cutCard : ∀ ζ f, M.mem ζ cut → M.mem f P → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ cut) :
    M.mem cut Wbar ∧
      ∀ ζ f, M.mem ζ cut → M.mem f Wbar → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ cut := by
  rcases bound with eq | cutκ
  · subst cut
    exact ⟨κWbar, κCard⟩
  let Kpi := ZF.models_kpi_l Z
  have large := js_phalanx_no_small_injection_l Z source oκ κWbar κCard cut cutκ
  obtain_dep ⟨b, C, bτ, _, layer, low, descend⟩ :=
    js_phalanx_shared_layer_subsets_l Z source.omega oμ model acceptable τμ shared height κWbar lim cutκ large
  have closed := (ja_value_closed_l Kpi ((oμ.mem τμ).mem bτ) layer).1
  refine ⟨source.transitive κ κWbar cut cutκ, ?_⟩
  intro ζ f ζcut fWbar bij
  have fn := bij.1.1
  have sub : M.MemberSubset f C := by
    intro q hq
    obtain_dep ⟨x, y, tag⟩ := fn.1.1 q hq
    have xy : Rd_entry_d x y f := ⟨q, tag, hq⟩
    have xC := ((low x).mp (lim.1.transitive ζ ζcut x (fn.input_mem_of_pairMember xy))).1
    have yC := ((low y).mp (fn.output_mem_of_pairMember xy)).1
    exact closed .opair x y x xC yC xC q (rd_opair_value_l Z.1 tag)
  exact cutCard ζ f ζcut (tipSub f (descend f fWbar sub)) bij

include Z in
private theoremₛ js_cover_old_exchange_index_l {s t i : M.Domain}
    (os : M.IsOrdinal s) (tip : M.SuccessorOf s t) :
    (∃ j, M.mem j s ∧ M.SuccessorOf j i) ↔ M.mem i t := by
  have ot := os.mem tip.predecessor_mem
  constructor
  · rintro ⟨j, js, step⟩
    rcases (tip j).mp js with jt | eq
    · exact ot.transitive j jt i step.predecessor_mem
    · exact Z.1.eq_of_same_members j t eq ▸ step.predecessor_mem
  · intro it
    obtain_dep ⟨j, oj, step⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (ot.mem it)
    refine ⟨j, ?_, step⟩
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oj ot with eq | jt | tj
    · exact eq.symm ▸ tip.predecessor_mem
    · exact (tip j).mpr (Or.inl jt)
    · rcases (step t).mp tj with ti | same
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) t (ot.transitive i it t ti)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (Z.1.eq_of_same_members t i same ▸ it)).elim

/-- 从单根原树的实际交换列追加 `κ`。正常性提供原节点与末节点在旧交换层
    的一致性。与末节点共同的较高层决定反射根在每个旧交换点的实际截面。 -/
theoremₛ js_cover_append_exchange_l
    {ω K a s t T Q G E Applied Degree N L D d P S A Ebar Wbar R μ τ V κ : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (root : ∀ i, ¬ M.mem i a) (tip : M.SuccessorOf s t)
    (terminalRow : Rd_entry_d t d Q) (terminalCode : KPair_d M d P S)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K Wbar R)
    (oμ : M.IsOrdinal μ) (model : Ja_value_d Ebar μ Wbar)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) Ebar μ)
    (τμ : M.mem τ μ) (tipLayer : Ja_value_d A τ V) (tipSub : M.MemberSubset V P)
    (height : Ra_height_d κ V) (κWbar : M.mem κ Wbar) (oκ : M.IsOrdinal κ)
    (trace : ∀ x, M.mem x V → (M.mem x A ↔ M.mem x Ebar))
    (κCard : ∀ ζ f, M.mem ζ κ → M.mem f Wbar → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ κ)
    (normalSection : ∀ {i c p cut}, Rd_entry_d t d Q → KPair_d M d P S →
      Rd_entry_d i c Q → Rd_entry_d i p E → Rd_entry_d i cut L →
      ∃ κ₀ ℓ F X R B b C, It_payload_d p κ₀ ℓ F ∧ KPair_d M c X R ∧ M.MemberSubset C X ∧
        M.IsOrdinal b ∧ Ja_value_d B b C ∧ Ja_value_d A b C ∧ Ra_height_d cut C ∧
        (∀ x, M.mem x C → (M.mem x B ↔ M.mem x A)) ∧
        M.IsLimitOrdinal cut ∧ (cut = κ ∨ M.mem cut κ) ∧
        ∀ ζ f, M.mem ζ cut → M.mem f P → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ cut) :
    ∃ L', Js_cover_appended_exchanges_d Z t s Q E L L' Ebar Wbar κ := by
  let Kpi := ZF.models_kpi_l Z
  have os := tree.order.ordinal
  have ot := os.mem tip.predecessor_mem
  have oτ := oμ.mem τμ
  have shared := ja_value_congr_l Kpi oτ tipLayer trace
  have oldSeq : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) L t :=
    ⟨ot, tree.lambdas, fun i => ((tree.lambda_domain i).trans (js_cover_old_exchange_index_l Z os tip)).symm⟩
  obtain_dep ⟨L', seq, rows⟩ := Structure.IsSequenceOfLength.exists_append (value := κ) (ZF.modelsKP Z) (kp_pair_l (ZF.modelsKP Z)) oldSeq os tip
  have oldCase i cut (old : Rd_entry_d i cut L) :
      (cut = κ ∨ M.mem cut κ) ∧
      (M.mem cut Wbar ∧
        ∀ ζ f, M.mem ζ cut → M.mem f Wbar → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ cut) ∧
      ∃ c p κ₀ ℓ F X R B b C H, Rd_entry_d i c Q ∧ Rd_entry_d i p E ∧
        It_payload_d p κ₀ ℓ F ∧ KPair_d M c X R ∧ M.MemberSubset C X ∧
        Ja_value_d B b C ∧ Ja_value_d Ebar b C ∧ Ra_height_d cut C ∧
        Ra_cut_d B C H ∧ Ra_cut_d Ebar C H := by
    have it := (oldSeq.2.2 i).mpr ⟨cut, old⟩
    obtain_dep ⟨c, ic⟩ := (tree.model_domain i).mp ((tip i).mpr (Or.inl it))
    obtain_dep ⟨j, js, step⟩ := (tree.lambda_domain i).mp ⟨cut, old⟩
    have owner : i = a ∨ M.mem a i := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ot.mem it) (os.mem tree.last_root) with eq | ia | ai
      · exact Or.inl eq
      · exact (root i ia).elim
      · exact Or.inr ai
    obtain_dep ⟨p, ip⟩ := (tree.move_domain i).mpr ⟨owner, j, js, step⟩
    obtain_dep ⟨κ₀, ℓ, F, X, R, B, b, C, payload, code, sub, ob, oldLayer, tipLow, lowHeight,
      lowTrace, lim, bound, cardinal⟩ := normalSection terminalRow terminalCode ic ip old
    have index : M.MemberSubset b τ := ja_index_le_of_ordinals_l Z source.omega ob oτ tipLow tipLayer
      (fun x xC ox => ((height x).mp (bound.elim (fun eq => eq ▸ ((lowHeight x).mpr ⟨xC, ox⟩))
        (fun lt => oκ.transitive cut lt x ((lowHeight x).mpr ⟨xC, ox⟩)))).1)
    have inShared := ja_value_mono_l Kpi index tipLow tipLayer
    have agree x (xC : M.mem x C) := (lowTrace x xC).trans (trace x (inShared x xC))
    have reflected := ja_value_congr_l Kpi ob oldLayer agree
    obtain_dep ⟨H, oldCut⟩ := ra_cut_exists_l (ZF.modelsKP Z) B C
    have sameCut : Ra_cut_d Ebar C H := ra_cut_iff_l.mpr fun x =>
      ((ra_cut_iff_l.mp oldCut) x).trans (and_congr_right fun hx => agree x hx)
    exact ⟨bound, js_cover_reflected_exchange_cardinal_l Z source oμ model acceptable τμ shared height
      tipSub κWbar oκ lim bound κCard cardinal,
      c, p, κ₀, ℓ, F, X, R, B, b, C, H, ic, ip, payload, code, sub, oldLayer, reflected, lowHeight, oldCut, sameCut⟩
  refine ⟨L', seq, rows, oκ, ?_, fun i cut old => (oldCase i cut old).2.2⟩
  intro i cut h
  rcases (rows i cut).mp h with old | ⟨_, eq⟩
  · exact ⟨(oldCase i cut old).1, (oldCase i cut old).2.1⟩
  · subst cut
    exact ⟨Or.inl rfl, κWbar, κCard⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
