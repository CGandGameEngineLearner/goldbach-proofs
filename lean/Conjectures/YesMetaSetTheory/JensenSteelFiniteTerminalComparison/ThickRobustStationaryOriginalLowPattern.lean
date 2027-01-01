import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.ThickRobustStationarySetValuedTest


/-! # Lemma 4.31, the stationary low membership pattern

The original stage enumeration, term, input and assignment rows determine a
subset of `ω × ω` at each stage. The first coordinate numbers whole Skolem
outputs. The second numbers the original low tests. Pressing down the colour
on this countable product gives the membership pattern used on `S₃`.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

section
variable (Jp : kpair_convention_l.Interpretation M)

private set_predicate Js_robust_original_low_pattern_cell_d / js_robust_original_low_pattern_cell_m
    (ω T K terms params alphas lowEnums stage code) in M using Jp :=
  ⟪∃ n ∈ ω, ∃ index ∈ ω, ∃ term w d μ low θ Y key,
    kpair0_sat_l(code,n,index) ∧
    rd_entry0_sat_l(n,term,terms) ∧
    rd_entry0_sat_l(stage,w,params) ∧
    rd_entry0_sat_l(n,d,w) ∧
    rd_entry0_sat_l(n,μ,alphas) ∧
    rd_entry0_sat_l(stage,low,lowEnums) ∧
    rd_entry0_sat_l(index,θ,low) ∧
    Js_gap_term_row_d(ω,T,K,term,μ,d,Y,key) ∧ θ ∈ Y⟫

private set_predicate Js_robust_original_low_pattern_at_d / js_robust_original_low_pattern_at_m
    (ω T K terms params alphas lowEnums base stage colour) in M using Jp :=
  ⟪∀ code, code ∈ colour ↔ code ∈ base ∧
    Js_robust_original_low_pattern_cell_d(ω,T,K,terms,params,alphas,lowEnums,stage,code)⟫

end

private theoremₛ js_robust_original_low_pattern_graph_l
    {ω S T K terms params alphas lowEnums base pool : M.Domain}
    (hPool : M.IsPowerSetOf pool base) :
    ∃ colours, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colours S pool ∧
      ∀ stage colour, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage colour colours ↔
        M.mem stage S ∧
          Js_robust_original_low_pattern_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K terms params alphas lowEnums base stage colour := by
  have point (stage : M.Domain) :
      ∃ colour,
        Js_robust_original_low_pattern_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K terms params alphas lowEnums base stage colour := by
    obtainₛ colour, readColour :=
      ⟪code ∈ base | Js_robust_original_low_pattern_cell_d(ω,T,K,terms,params,alphas,lowEnums,stage,code)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
    exact ⟨colour, readColour⟩
  obtainₛ colours, fn, readColours :=
    ⟪stage ∈ S ↦ colour ∈ pool |
      Js_robust_original_low_pattern_at_d(ω,T,K,terms,params,alphas,lowEnums,base,stage,colour)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case unique =>
    intro stage _ colour other hColour hOther
    exact (ZFC.models_zf_l V).1.eq_of_same_members colour other fun code =>
      (hColour code).trans (hOther code).symm
  case bound =>
    intro stage colour _ spec
    exact (hPool colour).mpr fun code hc => ((spec code).mp hc).1
  exact ⟨colours, fn, readColours⟩

private theoremₛ js_robust_original_low_pattern_colour_l
    {ω Ω S T K terms params alphas lowEnums : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (ωΩ : M.mem ω Ω)
    (hS : Oc_stationary_d Ω S)
    (powerBound : ∃ κ, M.mem κ Ω ∧
      ∀ power, M.IsPowerSetOf power ω → M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ power) :
    ∃ base colour S₃,
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω ω ∧ Oc_stationary_d Ω S₃ ∧ M.MemberSubset S₃ S ∧
      ∀ stage, M.mem stage S₃ →
        Js_robust_original_low_pattern_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K terms params alphas lowEnums base stage colour := by
  obtain_dep ⟨identity, idω⟩ := Structure.Equinumerous.refl (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω
  have infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ω :=
    ⟨ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω, identity, idω.1⟩
  obtain_dep ⟨base, hBase, hBaseCard⟩ := infinite_cardinal_multiplication_omega_l V hω infinite
  obtainₛ pool, hPool := ⟪𝒫(base)⟫ via (ZFC.models_zf_l V)
  obtainₛ power, hPower := ⟪𝒫(ω)⟫ via (ZFC.models_zf_l V)
  obtain_dep ⟨κ, hκ, hκPower⟩ := powerBound
  obtain_dep ⟨_, hToBase⟩ := hBaseCard.2
  obtain_dep ⟨_, hToOmega⟩ := hBaseCard.2.symm (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have hPowerEq : M.Equinumerous (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) power pool :=
    ZF.equinumerous_of_cardinalLessOrEqual (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      (ZF.power_injection_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hPower hPool hToBase.1)
      (ZF.power_injection_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hPool hPower hToOmega.1)
  have hκPool : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ pool :=
    ⟨(hκPower power hPower).1, (hκPower power hPower).2.trans (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hPowerEq⟩
  obtain_dep ⟨colours, hColours, readColours⟩ := js_robust_original_low_pattern_graph_l V
    (ω := ω) (S := S) (T := T) (K := K) (terms := terms) (params := params)
    (alphas := alphas) (lowEnums := lowEnums) hPool
  obtain_dep ⟨colour, S₃, _, hS₃, subset, constant⟩ :=
    js_robust_stationary_same_colour_l V hω ωΩ hΩ hS hκPool hκ hColours
  exact ⟨base, colour, S₃, hBase, hS₃, subset,
    fun stage hs => ((readColours stage colour).mp (constant stage hs)).2⟩

private theoremₛ js_robust_original_low_pattern_cell_read_l
    {ω S T K terms params parameterPool alphas Ω lowEnums enumPool base
      stage colour n index code term w d μ low lowEnum θ : M.Domain}
    (hTerms : Fn0_d ω T terms) (hParams : Fn0_d S parameterPool params)
    (hAlphas : Fn0_d ω Ω alphas) (hEnums : Fn0_d S enumPool lowEnums)
    (hAssign : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) w) (hLow : Fn0_d ω low lowEnum)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω ω)
    (hColour : Js_robust_original_low_pattern_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K terms params alphas lowEnums base stage colour)
    (hCode : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes code n index) (hTerm : Rd_entry_d n term terms)
    (hw : Rd_entry_d stage w params) (hd : Rd_entry_d n d w)
    (hμ : Rd_entry_d n μ alphas) (hEnum : Rd_entry_d stage lowEnum lowEnums)
    (hθ : Rd_entry_d index θ lowEnum) :
    M.mem code colour ↔
      ∃ Y, Js_gap_term_value_d V ω T K term μ d Y ∧ M.mem θ Y := by
  constructor
  · intro h
    obtain_dep ⟨n', _, index', _, term', w', d', μ', lowEnum', θ', Y, key,
      code', termRow, assignmentRow, paramRow, alphaRow, enumRow, lowRow, valueRow, member⟩ :=
      ((hColour code).mp h).2
    obtain ⟨hn, hi⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective code' hCode
    subst n'
    subst index'
    have ht := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hTerms).1.2 n term' term termRow hTerm
    have ha := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hParams).1.2 stage w' w assignmentRow hw
    have hu := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hAlphas).1.2 n μ' μ alphaRow hμ
    have hl := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hEnums).1.2 stage lowEnum' lowEnum enumRow hEnum
    subst term'
    subst w'
    subst μ'
    subst lowEnum'
    have hd' := hAssign.2 n d' d paramRow hd
    have hθ' := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hLow).1.2 index θ' θ lowRow hθ
    subst d'
    subst θ'
    exact ⟨Y, (js_gap_term_value_iff_row_l V).mpr ⟨key, valueRow⟩, member⟩
  · rintro ⟨Y, value, member⟩
    obtain_dep ⟨key, hValue⟩ := (js_gap_term_value_iff_row_l V).mp value
    have hn := (hTerms.bound_l hTerm).1
    have hi := (hLow.bound_l hθ).1
    exact (hColour code).mpr
      ⟨(hBase code).mpr ⟨n, hn, index, hi, hCode⟩,
        n, hn, index, hi, term, w, d, μ, lowEnum, θ, Y, key,
        hCode, hTerm, hw, hd, hμ, hEnum, hθ, hValue, member⟩

private theoremₛ js_robust_original_low_pattern_value_eq_l
    {ω source X R u C S T₀ D₀ K T term d μ Y Y' : M.Domain}
    (hω : M.IsOmega ω) (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (matrix : Js_gap_functional_term_matrix_d V ω source X R T₀ term d sourceModel)
    (hTerm : M.mem term T) (hμ : M.mem μ X)
    (value : Js_gap_term_value_d V ω T K term μ d Y)
    (value' : Js_gap_term_value_d V ω T K term μ d Y') :
    Y = Y' := by
  obtain_dep ⟨key, row⟩ := (js_gap_term_value_iff_row_l V).mp value
  obtain_dep ⟨key', row'⟩ := (js_gap_term_value_iff_row_l V).mp value'
  have hY := skolem.graph.output_mem_of_pairMember (js_gap_term_row_output_l V row)
  have hY' := skolem.graph.output_mem_of_pairMember (js_gap_term_row_output_l V row')
  exact matrix.unique μ Y Y' hμ hY hY'
    ((js_gap_functional_term_row_iff_l V hω sourceModel skolem matrix hTerm hμ hY).mp ⟨key, row⟩)
    ((js_gap_functional_term_row_iff_l V hω sourceModel skolem matrix hTerm hμ hY').mp ⟨key', row'⟩)

/-- In the produced stationary fibre, the sections of one internal colour
read membership in the actual whole collapse outputs. -/
theoremₛ js_robust_typical_stationary_original_low_pattern_l
    {ω Ω source X R u C S T₀ D₀ K T G H B S₂ params parameterPool terms
      alphas lowEnums enumPool : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (ωΩ : M.mem ω Ω)
    (hS₂ : Oc_stationary_d Ω S₂) (hΩX : M.MemberSubset Ω X)
    (powerBound : ∃ κ, M.mem κ Ω ∧
      ∀ power, M.IsPowerSetOf power ω → M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ power)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (stages : ∀ stage, M.mem stage S₂ → Js_robust_set_value_stage_d V ω source X C G H B params stage)
    (alpha : M.Domain → M.Domain)
    (describe : ∀ stage hs n term, Rd_entry_d n term terms →
      Js_robust_set_value_stage_description_d V ω source X R T₀ T K term n
        (stages stage hs).seed (stages stage hs).assignment (alpha n)
        ((stages stage hs).sigma ((stages stage hs).argument n)) sourceModel)
    (hTerms : Fn0_d ω T terms) (hParams : Fn0_d S₂ parameterPool params)
    (hAlphas : Fn0_d ω Ω alphas) (hEnums : Fn0_d S₂ enumPool lowEnums)
    (alphaRow : ∀ n, M.mem n ω → Rd_entry_d n (alpha n) alphas)
    (lowEnumRow : ∀ stage hs, Rd_entry_d stage (stages stage hs).lowEnum lowEnums) :
    ∃ S₃, Oc_stationary_d Ω S₃ ∧
      ∃ (subset : M.MemberSubset S₃ S₂) (pattern : M.Domain → M.Domain),
        ∀ stage (hs : M.mem stage S₃) n index θ, M.mem n ω →
          Rd_entry_d index θ (stages stage (subset stage hs)).lowEnum →
          (M.mem θ ((stages stage (subset stage hs)).sigma ((stages stage (subset stage hs)).argument n)) ↔
            M.mem index (pattern n)) := by
  obtain_dep ⟨base, colour, S₃, hBase, hS₃, subset, readColour⟩ :=
    js_robust_original_low_pattern_colour_l V (T := T) (K := K) (terms := terms)
      (params := params) (alphas := alphas) (lowEnums := lowEnums) hω hΩ ωΩ hS₂ powerBound
  have sections (n : M.Domain) : ∃ column,
      ∀ index, M.mem index column ↔ M.mem index ω ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n index colour := by
    obtainₛ column, readColumn := ⟪index ∈ ω | ⟨n, index⟩[_] ∈ colour⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
    exact ⟨column, readColumn⟩
  let pattern : M.Domain → M.Domain := fun n => Classical.choose (sections n)
  refine ⟨S₃, hS₃, subset, pattern, ?_⟩
  intro stage hs n index θ hn hθ
  let old := stages stage (subset stage hs)
  obtain_dep ⟨term, hTerm, termRow⟩ := hTerms.2.1 n hn
  let desc := describe stage (subset stage hs) n term termRow
  obtain ⟨code, hCode⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total n index
  have hi := (old.lowEnumFn.bound_l hθ).1
  have readIndex : M.mem index (pattern n) ↔ M.mem code colour := by
    refine (Classical.choose_spec (sections n) index).trans ?_
    exact ⟨fun ⟨_, other, pair, member⟩ => (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).unique pair hCode ▸ member,
      fun member => ⟨hi, code, hCode, member⟩⟩
  have readCell := js_robust_original_low_pattern_cell_read_l V hTerms hParams
    hAlphas hEnums old.assignmentFunction old.lowEnumFn hBase (readColour stage hs)
    hCode termRow old.assignmentRow desc.parameterRow (alphaRow n hn)
    (lowEnumRow stage (subset stage hs)) hθ
  refine (Iff.trans ?_ readCell.symm).trans readIndex.symm
  constructor
  · intro member
    exact ⟨old.sigma (old.argument n), desc.output, member⟩
  · rintro ⟨Y, value, member⟩
    have hαX : M.mem (alpha n) X := hΩX _ (hAlphas.bound_l (alphaRow n hn)).2
    exact (js_robust_original_low_pattern_value_eq_l V hω sourceModel skolem desc.matrix
      hTerm hαX value desc.output) ▸ member

private noncomputable def js_robust_low_pattern_index (ω zero n : M.Domain) : M.Domain := by
  classical
  exact if M.mem n ω then n else zero

private theoremₛ js_robust_low_pattern_index_of_mem_l {ω zero n : M.Domain} (hn : M.mem n ω) :
    js_robust_low_pattern_index ω zero n = n := by
  classical
  simp only [js_robust_low_pattern_index, if_pos hn]

private theoremₛ js_robust_low_pattern_index_mem_l {ω zero : M.Domain} (hz : M.mem zero ω)
    (n : M.Domain) : M.mem (js_robust_low_pattern_index ω zero n) ω := by
  classical
  by_cases hn : M.mem n ω
  · exact (js_robust_low_pattern_index_of_mem_l (zero := zero) hn).symm ▸ hn
  · simpa only [js_robust_low_pattern_index, if_neg hn] using hz

private noncomputable def js_robust_set_value_stage_restrict_params
    {ω source X C G H B params restricted stage zero : M.Domain}
    (old : Js_robust_set_value_stage_d V ω source X C G H B params stage)
    (row : Rd_entry_d stage old.assignment restricted) (hz : M.mem zero ω) :
    Js_robust_set_value_stage_d V ω source X C G H B restricted stage where
  successor := old.successor
  successorSpec := old.successorSpec
  seed := old.seed
  hull := old.hull
  b := old.b
  seedRow := old.seedRow
  hullRow := old.hullRow
  gapRow := old.gapRow
  tv := old.tv
  domain := old.domain
  domainTransitive := old.domainTransitive
  stageMem := old.stageMem
  stageOrdinal := old.stageOrdinal
  sigma := old.sigma
  sigmaStageOrdinal := old.sigmaStageOrdinal
  bOrdinal := old.bOrdinal
  stageBelowB := old.stageBelowB
  liftsOldHull := old.liftsOldHull
  fixesBelow := old.fixesBelow
  reflectsMem := old.reflectsMem
  argument := fun n => old.argument (js_robust_low_pattern_index ω zero n)
  argumentMem := fun n _ => old.argumentMem _ (js_robust_low_pattern_index_mem_l hz n)
  low := old.low
  lowEnum := old.lowEnum
  lowEnumFn := old.lowEnumFn
  lowBelowSigma := old.lowBelowSigma
  assignment := old.assignment
  assignmentRow := row
  assignmentFunction := old.assignmentFunction

/-- Consume the original-row pattern in the actual whole-set agreement theorem.
Restriction keeps the same assignments at every surviving stage. -/
theoremₛ js_robust_typical_actual_low_agreement_from_original_low_pattern_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B
      source R u C S T₀ D₀ S₂ params parameterPool terms alphas lowEnums enumPool : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (ωΩ : M.mem ω Ω)
    (hτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωτ : M.mem ω τ)
    (hS₂ : Oc_stationary_d Ω S₂) (hΩX : M.MemberSubset Ω X)
    (defOrderBound : ∀ D relation β,
      (∀ x, M.mem x D ↔ M.mem x Ω ∧ M.mem x Q) →
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y relation ↔ M.mem x D ∧ M.mem y D ∧ M.mem x y) →
      M.IsWellOrderType (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) relation D β → M.mem β τ)
    (smallPowers : ∀ α, M.mem α τ → ∃ κ, M.mem κ Ω ∧
      ∀ power, M.IsPowerSetOf power α → M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ power)
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (stages : ∀ stage, M.mem stage S₂ → Js_robust_set_value_stage_d V ω source X C G H B params stage)
    (alpha : M.Domain → M.Domain)
    (alphaBelow : ∀ stage, M.mem stage S₂ → ∀ n, M.mem n ω → M.mem (alpha n) stage)
    (describe : ∀ stage hs n term, Rd_entry_d n term terms →
      Js_robust_set_value_stage_description_d V ω source X R T₀ T K term n
        (stages stage hs).seed (stages stage hs).assignment (alpha n)
        ((stages stage hs).sigma ((stages stage hs).argument n)) sourceModel.1)
    (seedNested : ∀ ξ ν hξ hν, M.mem ξ ν → M.MemberSubset (stages ν hν).seed (stages ξ hξ).seed)
    (hTerms : Fn0_d ω T terms) (hParams : Fn0_d S₂ parameterPool params)
    (hAlphas : Fn0_d ω Ω alphas) (hEnums : Fn0_d S₂ enumPool lowEnums)
    (alphaRow : ∀ n, M.mem n ω → Rd_entry_d n (alpha n) alphas)
    (lowEnumRow : ∀ stage hs, Rd_entry_d stage (stages stage hs).lowEnum lowEnums) :
    ∃ (ξ ν : M.Domain) (hξ : M.mem ξ S₂) (hν : M.mem ν S₂),
      M.mem ξ ν ∧ M.mem ((stages ξ hξ).sigma ξ) ν ∧
      ∀ n term, Rd_entry_d n term terms →
        (∀ θ, M.mem θ ((stages ξ hξ).sigma ξ) →
          (M.mem θ ((stages ξ hξ).sigma ((stages ξ hξ).argument n)) ↔
            M.mem θ ((stages ν hν).argument n))) ∧
        ∀ index θξ θν,
          Rd_entry_d index θξ (stages ξ hξ).lowEnum → Rd_entry_d index θν (stages ν hν).lowEnum →
          (M.mem θν ((stages ν hν).sigma ((stages ν hν).argument n)) ↔
            M.mem θξ ((stages ν hν).argument n)) := by
  obtain_dep ⟨S₃, hS₃, subset, pattern, readPattern⟩ :=
    js_robust_typical_stationary_original_low_pattern_l V hω hΩ ωΩ hS₂ hΩX
      (smallPowers ω ωτ) sourceModel.1 skolem stages alpha describe
      hTerms hParams hAlphas hEnums alphaRow lowEnumRow
  obtainₛ restricted, cut := ⟪params ↾ S₃⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have hRestricted := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V))
    (cut.isSetFunctionFromTo (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hParams) subset)
  obtain_dep ⟨zero, _, hZero⟩ := hω.1.1
  let old (stage : M.Domain) (hs : M.mem stage S₃) := stages stage (subset stage hs)
  let stages₃ (stage : M.Domain) (hs : M.mem stage S₃) :=
    js_robust_set_value_stage_restrict_params V (old stage hs)
      ((cut.2 stage (old stage hs).assignment).mpr ⟨hs, (old stage hs).assignmentRow⟩) hZero
  have describe₃ (stage : M.Domain) (hs : M.mem stage S₃) (n term : M.Domain)
      (termRow : Rd_entry_d n term terms) :
      Js_robust_set_value_stage_description_d V ω source X R T₀ T K term n
        (stages₃ stage hs).seed (stages₃ stage hs).assignment (alpha n)
        ((stages₃ stage hs).sigma ((stages₃ stage hs).argument n)) sourceModel.1 := by
    have hn := (hTerms.bound_l termRow).1
    change Js_robust_set_value_stage_description_d V ω source X R T₀ T K term n
      (old stage hs).seed (old stage hs).assignment (alpha n)
      ((old stage hs).sigma ((old stage hs).argument (js_robust_low_pattern_index ω zero n)))
      sourceModel.1
    rw [js_robust_low_pattern_index_of_mem_l hn]
    exact describe stage (subset stage hs) n term termRow
  have pattern₃ (stage : M.Domain) (hs : M.mem stage S₃) (n index θ : M.Domain)
      (lowRow : Rd_entry_d index θ (stages₃ stage hs).lowEnum) :
      M.mem θ ((stages₃ stage hs).sigma ((stages₃ stage hs).argument n)) ↔
        M.mem index (pattern (js_robust_low_pattern_index ω zero n)) :=
    readPattern stage hs (js_robust_low_pattern_index ω zero n) index θ
      (js_robust_low_pattern_index_mem_l hZero n) lowRow
  obtain_dep ⟨ξ, ν, hξ, hν, hξν, hCut, agree⟩ :=
    js_robust_typical_actual_low_agreement_of_set_values_l V hω hΩ ωΩ hτ ωτ hS₃ hΩX
      defOrderBound smallPowers history sourceModel skolem stages₃ alpha
      (fun n => pattern (js_robust_low_pattern_index ω zero n))
      (fun stage hs n hn => alphaBelow stage (subset stage hs) n hn)
      describe₃ pattern₃
      (fun ξ ν hξ hν hξν => seedNested ξ ν (subset ξ hξ) (subset ν hν) hξν)
      hTerms hRestricted
  refine ⟨ξ, ν, subset ξ hξ, subset ν hν, hξν, hCut, ?_⟩
  intro n term termRow
  have hn := (hTerms.bound_l termRow).1
  simpa only [stages₃, js_robust_set_value_stage_restrict_params, old,
    js_robust_low_pattern_index_of_mem_l hn] using agree n term termRow

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
