import Conjectures.YesMetaSetTheory.StackingLimitLocalEvaluations.CertifiedLimitSchedule
import Conjectures.YesMetaSetTheory.StackingCertifiedShortDomain.CertifiedShortDomain
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderFragment
import Conjectures.YesMetaSetTheory.StackingCertifiedLimitActivation.CertifiedLimitActivation

theorem Conjectures.YesMetaSetTheory.StackingCertifiedLimitActivation :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let jensen := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let traceOf := YesMetaZFC.SetTheory.InnerModel.Ra_cut_d (M := M)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let triple := YesMetaZFC.SetTheory.InnerModel.Rd_triple_d (M := M)
  let archivePrefix := YesMetaZFC.SetTheory.InnerModel.Ra_archive_prefix_d (M := M)
  let liminf := YesMetaZFC.SetTheory.InnerModel.Ra_liminf_d (M := M)
  let heightOf := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let passiveCut := YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d (M := M)
  let indexed := YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_indexed_d (M := M)
  let fragment := YesMetaZFC.SetTheory.InnerModel.Je_fragment_d (M := M)
  let predicateModel := YesMetaZFC.SetTheory.Internal.Spred_d I
  let certificate := YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_collapse_cert_2_2_d Z
  ∀ {ξ F b N E₀ δ heights stages η ω κ γ α A E a c R d S q D Eκ Full W H U : M.Domain},
    M.IsSequenceOfLength I F ξ →
    jensen E₀ b N →
    M.IsCofinalOrdinalSequence I heights δ b →
    M.IsCofinalOrdinalSequence I stages δ ξ →
    (∀ i β k X C, entry i β heights → entry i k stages →
      jensen E₀ β X → traceOf E₀ X C →
      ∀ j, M.mem j ξ → (k = j ∨ M.mem k j) → archivePrefix F j β X C) →
    (∀ i i' β k X C, M.mem i' δ → M.SuccessorOf i' i →
      entry i' β heights → entry i k stages →
      jensen E₀ β X → traceOf E₀ X C → ¬ archivePrefix F k β X C) →
    M.IsOrdinal η → heightOf η N → indexed E₀ →
    passiveCut E₀ κ Eκ → M.MemberSubset Eκ N →
    jensen E a A →
    ∀ (src : predicateModel c A E R) (dst : predicateModel d N E₀ S),
    YesMetaZFC.SetTheory.InnerModel.Spred_s1map_d I c R d S q src.1 dst.1 →
    M.mem κ α → entry κ α q → (∀ t, M.mem t κ → entry t t q) →
    M.MemberSubset N U →
    (∀ x, M.mem x U → M.MemberSubset x κ → M.mem x A) →
    (∀ x, M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ) →
    M.IsSetFunctionFromTo I Full D W → fragment α Full H → M.IsRestrictionOf I H q D →
    ¬ M.mem H U → certificate ω κ γ α A Eκ H →
    ∃ P Wα σ τ B p s r V,
      traceOf E₀ N P ∧
      (∀ x, M.mem x D ↔ M.mem x N ∧ M.MemberSubset x κ) ∧
      M.IsPowerSetOf Wα α ∧ M.IsSetFunctionFromTo I H D Wα ∧ fragment α Full H ∧
      (∀ x z, entry x z H ↔ M.mem x N ∧ M.MemberSubset x κ ∧ entry x z q) ∧
      M.mem α η ∧ passiveCut P κ Eκ ∧ passiveCut V κ Eκ ∧
      certificate ω κ γ α N Eκ H ∧ ¬ M.mem H N ∧
      M.SuccessorOf σ ξ ∧ M.SuccessorOf τ σ ∧
      M.IsSequenceOfLength I B τ ∧ M.IsRestrictionOf I F B ξ ∧ liminf ξ B b N P ∧
      entry ξ p B ∧
      YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d (fun i : Fin 3 => [b, N, P].get i) p ∧
      entry σ s B ∧ YesMetaZFC.SetTheory.KPair_d M s p r ∧ triple r η κ H ∧
      (∀ t, M.mem t V ↔ M.mem t P ∨ t = r) ∧ passiveCut V η P ∧
      (∀ t k G, M.mem t V → triple t η k G → t = r ∧ k = κ ∧ G = H) ∧
      traceOf V N P ∧ jensen V b N ∧
      (∀ E' ζ T, M.IsOrdinal ζ → M.mem η ζ →
        passiveCut E' ζ V → M.TransitiveSet T → M.MemberSubset E' T →
        passiveCut E' η P ∧ M.mem r E' ∧ M.mem H T ∧
        ∀ t k G, M.mem t E' → triple t η k G → t = r ∧ k = κ ∧ G = H) := by
  intro M Z
  dsimp only
  intro ξ F b N E₀ δ heights stages η ω κ γ α A E a c R d S q D Eκ Full W H U
  intro history target heightSequence stageSequence retained nextAbsent oη height indexed
  intro lowCut lowInside source src dst qMap above qMove qFixed initial oldSubsets
  intro domain fullFn fragment restriction missing cert
  obtain ⟨P, Wα, σ, τ, B, p, s, r, V, trace, dom, power, shortFn, shortFragment,
    measured, αη, criticalCut, activeCut, shortCert, outside, step⟩ :=
    YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_certified_limit_activation_l
      Z history target heightSequence stageSequence retained nextAbsent oη height indexed
      lowCut lowInside source src dst qMap above qMove qFixed initial oldSubsets
      domain fullFn fragment restriction missing cert
  refine ⟨P, Wα, σ, τ, B, p, s, r, V, trace, dom, power, shortFn, shortFragment,
    measured, αη, criticalCut, activeCut, shortCert, outside, step.next, step.length,
    step.sequence, step.archive_restriction, step.limit, step.passive_entry, step.passive_code,
    step.active_entry, step.active_code, step.top_code, step.top_insert, step.passive_rows,
    step.top_rows, step.carrier_trace, step.carrier_level, ?_⟩
  intro E' ζ T oζ ηζ later tr stored
  exact YesMetaZFC.SetTheory.InnerModel.Stacking.Stacking_limit_activation_d.read_in_extension_l
    Z step oζ ηζ later tr stored
