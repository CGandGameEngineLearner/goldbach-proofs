import Conjectures.YesMetaSetTheory.SharpNondomesticConsecutiveCriticalBlocks.TopExtenderBlockCopy
import Conjectures.YesMetaSetTheory.SharpNondomesticSuccessorCopyCoherence.TopExtenderSuccessorCoherence
import Conjectures.YesMetaSetTheory.SharpNondomesticLimitCopyCoherence.TopExtenderLimitCopyGraph
import Conjectures.YesMetaSetTheory.SharpNondomesticBoundedCopyAgreement.TopExtenderSuccessorCopyUnique
import Conjectures.YesMetaSetTheory.SharpNondomesticBoundedCopyAgreement.TopExtenderLimitCopyRows
import Conjectures.YesMetaSetTheory.SharpNondomesticBoundedCopyAgreement.TopExtenderBoundedCopy

theorem Conjectures.YesMetaSetTheory.SharpNondomesticBoundedCopyAgreement :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let Index := {i : M.Domain // M.IsOrdinal i}
  let Stage (ω : M.Domain) := YesMetaZFC.SetTheory.LargeCardinal.Nd_top_class_stage_d Z ω
  let History (ω c₀ : M.Domain) := YesMetaZFC.SetTheory.LargeCardinal.Nd_top_prefix_family_d Z ω c₀
  let presentation {ω : M.Domain} (a : Stage ω) (P L F q e : M.Domain) :=
    YesMetaZFC.SetTheory.LargeCardinal.It_payload_d a.move a.critical L F ∧
    ∃ J O U A p T V B S,
      YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω a.critical L a.carrier a.relation F J O U A p T V ∧
      YesMetaZFC.SetTheory.Internal.Di_limit_d A p T V q B S ∧ YesMetaZFC.SetTheory.Wc_iso_d B S P e
  let successorRow {ω : M.Domain} (a b a₁ b₁ : Stage ω) (σ t : M.Domain) :=
    ∃ L L' F F' q e q' e',
      presentation a a₁.carrier L F q e ∧ presentation b b₁.carrier L' F' q' e' ∧
      YesMetaZFC.SetTheory.LargeCardinal.Nd_top_copy_values_d σ q e q' e' t
  let run {ω c₀ : M.Domain} (history : History ω c₀) (H seed α U : M.Domain) :=
    M.IsOrdinal α ∧ M.IsSetFunction I U ∧ M.IsDomainOf I α U ∧
    (∀ i, M.mem i α → ∃ k, M.IsOrdinal k ∧ entry i k H) ∧
    (∀ t, entry history.root.val t U → t = seed) ∧
    (∀ (i k : Index) t, entry i.val k.val H → entry i.val t U →
      YesMetaZFC.SetTheory.LargeCardinal.Nd_top_payload_copy_d Z (history.stage i) (history.stage k) t) ∧
    (∀ (i k i₁ k₁ : Index) s t, M.SuccessorOf i₁.val i.val →
      entry i.val k.val H → entry i₁.val k₁.val H → entry i.val s U → entry i₁.val t U →
      M.SuccessorOf k₁.val k.val ∧
        successorRow (history.stage i) (history.stage k) (history.stage i₁) (history.stage k₁) s t) ∧
    (∀ (i k : Index) t, M.IsLimitOrdinal i.val → entry i.val k.val H → entry i.val t U →
      ∃ P R T,
        YesMetaZFC.SetTheory.LargeCardinal.Nd_top_limit_copy_d Z ω
          (history.stage i).code (history.stage i).carrier
          (history.stage k).code (history.stage k).carrier P R H T t ∧
        (∀ j f, entry j f P ↔ M.mem j i.val ∧ history.edge j i.val f) ∧
        (∀ l g, entry l g R ↔ M.mem l k.val ∧ history.edge l k.val g) ∧
        M.IsRestrictionOf I T U i.val)
  (∀ {ω c₀ H seed α β U V : M.Domain} {history : History ω c₀},
    run history H seed α U → run history H seed β V →
      ∀ i t t', entry i t U → entry i t' V → t = t') ∧
  (∀ {ω c₀ H seed α β U : M.Domain} {history : History ω c₀},
    run history H seed α U → M.IsOrdinal β → M.MemberSubset β α →
      ∃ V, M.IsRestrictionOf I V U β ∧ run history H seed β V) ∧
  (∀ {ω c₀ H seed α β U V : M.Domain} {history : History ω c₀},
    run history H seed α U → run history H seed β V → M.MemberSubset α β →
      M.IsRestrictionOf I U V α) := by
  intro M Z
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro ω c₀ H seed α β U V history left right
    rcases left with ⟨ord, fn, dom, target, root, copy, succ, lim⟩
    rcases right with ⟨ord', fn', dom', target', root', copy', succ', lim'⟩
    have leftRun : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_bounded_copy_d Z history H seed α U :=
      ⟨ord, fn, dom, target, root, copy, succ, lim⟩
    have rightRun : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_bounded_copy_d Z history H seed β V :=
      ⟨ord', fn', dom', target', root', copy', succ', lim'⟩
    exact leftRun.overlap_l Z rightRun
  · intro ω c₀ H seed α β U history run shorter included
    rcases run with ⟨ord, fn, dom, target, root, copy, succ, lim⟩
    have fullRun : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_bounded_copy_d Z history H seed α U :=
      ⟨ord, fn, dom, target, root, copy, succ, lim⟩
    obtain ⟨V, cut, shortRun⟩ := fullRun.restrict_l Z shorter included
    exact ⟨V, cut, shortRun.ordinal, shortRun.function, shortRun.domain,
      shortRun.target, shortRun.root, shortRun.copy, shortRun.successor, shortRun.limit⟩
  · intro ω c₀ H seed α β U V history left right included
    rcases left with ⟨ord, fn, dom, target, root, copy, succ, lim⟩
    rcases right with ⟨ord', fn', dom', target', root', copy', succ', lim'⟩
    have leftRun : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_bounded_copy_d Z history H seed α U :=
      ⟨ord, fn, dom, target, root, copy, succ, lim⟩
    have rightRun : YesMetaZFC.SetTheory.LargeCardinal.Nd_top_bounded_copy_d Z history H seed β V :=
      ⟨ord', fn', dom', target', root', copy', succ', lim'⟩
    exact leftRun.restriction_of_l Z rightRun included
