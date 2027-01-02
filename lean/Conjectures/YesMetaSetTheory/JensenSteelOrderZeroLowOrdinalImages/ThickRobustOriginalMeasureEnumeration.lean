import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.ThickRobustOriginalWitnessEnumeration


/-! # Lemma 4.31, the original measured sets

At a stage `ν`, retain exactly the indices of the original `Uν` enumeration
whose values belong to `⋃ m ∈ ω, 𝒫([ν]^m)`. Every retained value is the original
set at its original index. The resulting function has the set of retained
indices as its domain.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}}

section

variable (Jp : kpair_convention_l.Interpretation M)

/-- A measured set contains only finite subsets of the stage of one arity. -/
set_predicate Js_robust_original_measure_set_d / js_robust_original_measure_set_m
    (ω stage x) in M using Jp :=
  ⟪∃ arity ∈ ω, ∀ a ∈ x, (∀ b ∈ a, b ∈ stage) ∧ Formula.satisfies_equinumerous_iff(arity, a)⟫

private set_predicate Js_robust_original_measure_entry_d / js_robust_original_measure_entry_m
    (ω stage p) in M using Jp :=
  ⟪∃ n ∈ ω, ∃ x, kpair0_sat_l(p, n, x) ∧ Js_robust_original_measure_set_d(ω, stage, x)⟫

private set_predicate Js_robust_original_measure_enum_at_d / js_robust_original_measure_enum_at_m
    (ω enums stage e) in M using Jp :=
  ⟪∃ z, rd_entry0_sat_l(stage, z, enums) ∧
    (∀ p, p ∈ e ↔ p ∈ z ∧ Js_robust_original_measure_entry_d(ω, stage, p))⟫

end

section

variable (Z : M.Models ZF)

/-- Collect the exact measured-set restrictions by replacement. The bound is
the power set of the union of the original enumeration pool. -/
theoremₛ js_robust_original_measure_enumeration_graph_l
    {ω S enumPool enums : M.Domain} (hEnums : Fn0_d S enumPool enums) :
    ∃ measurePool measureEnums, Fn0_d S measurePool measureEnums ∧
      ∀ stage z e, Rd_entry_d stage z enums → Rd_entry_d stage e measureEnums →
        M.MemberSubset e z ∧ ∀ n x, Rd_entry_d n x e ↔
          M.mem n ω ∧ Rd_entry_d n x z ∧ Js_robust_original_measure_set_d (kp_pair_l (ZF.modelsKP Z)) ω stage x := by
  obtainₛ carrier, hCarrier := ⟪⋃enumPool⟫ via Z
  obtainₛ measurePool, hMeasurePool := ⟪𝒫(carrier)⟫ via Z
  obtainₛ measureEnums, hMeasureEnums, readMeasureEnums := ⟪stage ∈ S ↦ e ∈ measurePool |
    Js_robust_original_measure_enum_at_d(ω, enums, stage, e)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro stage hs
    obtain_dep ⟨z, _, hz⟩ := hEnums.2.1 stage hs
    obtainₛ e, he := ⟪p ∈ z | Js_robust_original_measure_entry_d(ω, stage, p)⟫ using (kp_pair_l (ZF.modelsKP Z))
    exact ⟨e, z, hz, he⟩
  case unique =>
    intro stage _ e e' he he'
    obtain_dep ⟨z, hz, he⟩ := he
    obtain_dep ⟨z', hz', he'⟩ := he'
    have same := (fn0_function_l (ZF.modelsKP Z) hEnums).1.2 stage z' z hz' hz
    subst z'
    exact Z.1.eq_of_same_members e e' fun p => (he p).trans (he' p).symm
  case bound =>
    intro stage e _ he
    obtain_dep ⟨z, hz, he⟩ := he
    exact (hMeasurePool e).mpr fun p hp => (hCarrier p).mpr
      ⟨z, (hEnums.bound_l hz).2, ((he p).mp hp).1⟩
  refine ⟨measurePool, measureEnums, fn0_of_function_l (ZF.modelsKP Z) hMeasureEnums, ?_⟩
  intro stage z e hz he
  obtain_dep ⟨z', hz', he'⟩ := ((readMeasureEnums stage e).mp he).2
  have same := (fn0_function_l (ZF.modelsKP Z) hEnums).1.2 stage z' z hz' hz
  subst z'
  refine ⟨fun p hp => ((he' p).mp hp).1, ?_⟩
  intro n x
  constructor
  · rintro ⟨p, hCode, hp⟩
    obtain_dep ⟨hpz, n', hn', x', hCode', hx'⟩ := (he' p).mp hp
    obtain ⟨rfl, rfl⟩ := (kp_pair_l (ZF.modelsKP Z)).injective hCode' hCode
    exact ⟨hn', ⟨p, hCode, hpz⟩, hx'⟩
  · rintro ⟨hn, ⟨p, hCode, hp⟩, hx⟩
    exact ⟨p, hCode, (he' p).mpr ⟨hp, n, hn, x, hCode, hx⟩⟩

/-- The measured rows have precisely the original witness values of the
required form. In particular the restriction is a function when this family
is empty. -/
theoremₛ js_robust_original_measure_enumeration_range_l
    {ω stage U z e : M.Domain} (hz : Fn0_d ω U z)
    (hOnto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) z ω U) (hSubset : M.MemberSubset e z)
    (hRead : ∀ n x, Rd_entry_d n x e ↔
      M.mem n ω ∧ Rd_entry_d n x z ∧ Js_robust_original_measure_set_d (kp_pair_l (ZF.modelsKP Z)) ω stage x) :
    M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) e ∧
      ∀ x, (∃ n, M.mem n ω ∧ Rd_entry_d n x e) ↔
        M.mem x U ∧ Js_robust_original_measure_set_d (kp_pair_l (ZF.modelsKP Z)) ω stage x := by
  have fn := (fn0_function_l (ZF.modelsKP Z) hz).1
  refine ⟨⟨fun p hp => fn.1 p (hSubset p hp), ?_⟩, ?_⟩
  · intro n x y hx hy
    exact fn.2 n x y ((hRead n x).mp hx).2.1 ((hRead n y).mp hy).2.1
  · intro x
    constructor
    · rintro ⟨n, _, row⟩
      obtain_dep ⟨_, original, eligible⟩ := (hRead n x).mp row
      exact ⟨(hz.bound_l original).2, eligible⟩
    · rintro ⟨hx, eligible⟩
      obtain_dep ⟨n, hn, original⟩ := hOnto x hx
      exact ⟨n, hn, (hRead n x).mpr ⟨hn, original, eligible⟩⟩

end

section

variable (V : M.Models ZFC)

/-- Start the stationary pattern from the original countable witnesses. The
same `Uν` supplies the support family and every measured set used by the colour. -/
theoremₛ js_robust_stationary_finite_support_pattern_from_original_rows_l
    {ω Ω S₂ witnesses witnessPool cutoffs cutoffPool collapses : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (ωΩ : M.mem ω Ω)
    (hS₂ : Oc_stationary_d Ω S₂)
    (powerBound : ∃ κ, M.mem κ Ω ∧
      ∀ power, M.IsPowerSetOf power ω → M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ power)
    (hWitnesses : Fn0_d S₂ witnessPool witnesses) (hCutoffs : Fn0_d S₂ cutoffPool cutoffs)
    (hCountable : ∀ stage U, Rd_entry_d stage U witnesses → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) U ω)
    (hNonempty : ∀ stage U, Rd_entry_d stage U witnesses → ∃ x, M.mem x U)
    (collapseGraph : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) collapses)
    (collapseFn : ∀ stage σ, Rd_entry_d stage σ collapses → M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) σ) :
    ∃ supportPool supportEnums measurePool measureEnums S₃ pattern,
      Fn0_d S₂ supportPool supportEnums ∧ Fn0_d S₂ measurePool measureEnums ∧
      (∀ stage U β e, Rd_entry_d stage U witnesses → Rd_entry_d stage β cutoffs →
        Rd_entry_d stage e supportEnums →
        ∃ family, Fn0_d ω family e ∧ (∀ a, M.mem a family ↔ Js_robust_finite_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω U β a) ∧
          ∀ a, Js_robust_finite_support_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω U β a ↔ ∃ i, M.mem i ω ∧ Rd_entry_d i a e) ∧
      (∀ stage U m, Rd_entry_d stage U witnesses → Rd_entry_d stage m measureEnums →
        ∀ x, (∃ n, M.mem n ω ∧ Rd_entry_d n x m) ↔
          M.mem x U ∧ Js_robust_original_measure_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω stage x) ∧
      Oc_stationary_d Ω S₃ ∧ M.MemberSubset S₃ S₂ ∧
      ∀ stage, M.mem stage S₃ → ∀ n i e m σ a x Y, M.mem n ω → M.mem i ω →
        Rd_entry_d stage e supportEnums → Rd_entry_d i a e →
        Rd_entry_d stage m measureEnums → Rd_entry_d n x m →
        Rd_entry_d stage σ collapses → Rd_entry_d x Y σ →
        (M.mem a Y ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n i pattern) := by
  obtain_dep ⟨_, enums, hEnums, readEnums⟩ :=
    js_robust_original_witness_enumeration_graph_l V hω hWitnesses hCountable hNonempty
  obtain_dep ⟨measurePool, measureEnums, hMeasureEnums, readMeasure⟩ :=
    js_robust_original_measure_enumeration_graph_l (ZFC.models_zf_l V) (ω := ω) hEnums
  have hEnumerated (stage U : M.Domain) (hU : Rd_entry_d stage U witnesses) :
      ∃ z, Rd_entry_d stage z enums ∧ Fn0_d ω U z ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) z ω U := by
    obtain_dep ⟨z, _, hz⟩ := hEnums.2.1 stage (hWitnesses.bound_l hU).1
    exact ⟨z, hz, readEnums stage U z hU hz⟩
  have readStage (stage U m : M.Domain) (hU : Rd_entry_d stage U witnesses)
      (hm : Rd_entry_d stage m measureEnums) : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) m ∧
      ∀ x, (∃ n, M.mem n ω ∧ Rd_entry_d n x m) ↔
        M.mem x U ∧ Js_robust_original_measure_set_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω stage x := by
    obtain_dep ⟨z, hz, fn, onto⟩ := hEnumerated stage U hU
    obtain_dep ⟨sub, row⟩ := readMeasure stage z m hz hm
    exact js_robust_original_measure_enumeration_range_l (ZFC.models_zf_l V) fn onto sub row
  have measureFn (stage m : M.Domain) (hm : Rd_entry_d stage m measureEnums) :
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) m := by
    obtain_dep ⟨U, _, hU⟩ := hWitnesses.2.1 stage (hMeasureEnums.bound_l hm).1
    exact (readStage stage U m hU hm).1
  obtain_dep ⟨supportPool, supportEnums, S₃, pattern, hSupportEnums, readSupport,
    hS₃, sub, readPattern⟩ :=
    js_robust_stationary_finite_support_pattern_from_witnesses_l V hω hΩ ωΩ hS₂
      powerBound hWitnesses hCutoffs hEnumerated (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hMeasureEnums).1
      collapseGraph measureFn collapseFn
  exact ⟨supportPool, supportEnums, measurePool, measureEnums, S₃, pattern,
    hSupportEnums, hMeasureEnums, readSupport, fun stage U m hU hm => (readStage stage U m hU hm).2,
    hS₃, sub, readPattern⟩

end

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
