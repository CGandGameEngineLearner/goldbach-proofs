import Conjectures.YesMetaSetTheory.JensenSteelInternalCountableThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalResidentLimitCode
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalActualCollapseReflection
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalDisagreementReflection


/-!
# Lemma 4.31: resident-limit disagreement on a common low graph

The actual-collapse chain selects the two stationary stages and produces one
source-owned low graph.  A bounded cut below a stationary point above the pair
is then equipped with actual resident record codes.  Round 110 turns those
codes into one common original query graph.  The final consumer reads the two
truth signs at a common low index and applies the existing same-colour
contradiction in the same thick shell.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

private noncomputable def js_robust_typical_resident_limit_record_m {N : Nat}
    (sequences lowEnums stage code : Term N) : Formula 1 N :=
  Formula.existsMem sequences
    (.conj
      (kpair0_m code.weaken stage.weaken .newest)
      (rd_entry0_m stage.weaken .newest lowEnums.weaken))

private theorem js_robust_typical_resident_limit_record_m_delta0_l {N : Nat}
    (sequences lowEnums stage code : Term N) :
    (js_robust_typical_resident_limit_record_m sequences lowEnums stage code).IsDelta0 := by
  unfold js_robust_typical_resident_limit_record_m
  exact .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

private noncomputable def js_robust_typical_resident_limit_record_env
    (sequences lowEnums : M.Domain) : Env M 2 :=
  ⟨Fin.cases sequences (fun _ => lowEnums), fun _ => lowEnums⟩

private noncomputable def js_robust_typical_resident_limit_record_schema :
    BinarySchema 2 where
  code := closedₛ[by
    simp -implicitDefEqProofs [js_robust_typical_resident_limit_record_m,
      kpair0_m, rd_entry0_m, Definitional.Formula.FreeClosed]]
    (js_robust_typical_resident_limit_record_m
      (.bound 2) (.bound 3) (.bound 1) .newest)

private theorem js_robust_typical_resident_limit_record_schema_delta0_l :
    Formula.IsDelta0 js_robust_typical_resident_limit_record_schema.code.erase := by
  unfold js_robust_typical_resident_limit_record_schema
  exact deltaₛ js_robust_typical_resident_limit_record_m_delta0_l ..

private theoremₛ js_robust_typical_resident_limit_record_schema_sat_l
    (hZF : M.Models ZF) (ρ : Env M 2) (stage code : M.Domain) :
    js_robust_typical_resident_limit_record_schema.denote ρ stage code ↔
      Js_robust_typical_stage_record_d (ρ.bound 0) (ρ.bound 1) stage code := by
  simp only [js_robust_typical_resident_limit_record_schema, schema_eval,
    js_robust_typical_resident_limit_record_m, Js_robust_typical_stage_record_d,
    Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    kpair0_sat_l hZF.1, rd_entry0_sat_l hZF.1,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken, Term.eval_bound]
  rfl

/-- Produce actual resident record codes on the bounded cut `S₄ ∩ top`.
Each code records the stage together with the actual raw Skolem query selected
by the source-owned query function.  No full-stage coverage of an arbitrary
fixed code pool is used. -/
theoremₛ js_robust_typical_resident_limit_cut_codes_l
    {ω S₄ source X R S rawPool rawQueries top : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hS₄X : M.mem S₄ X) (hrawPoolX : M.mem rawPool X)
    (hrawQueriesX : M.mem rawQueries X) (htopX : M.mem top X)
    (hQueries : Fn0_d S rawPool rawQueries)
    (stageSource : ∀ stage, M.mem stage S₄ → M.mem stage S) :
    ∃ (cut codePool residentCodes : M.Domain),
      M.mem cut X ∧
      (∀ stage, M.mem stage cut ↔ M.mem stage S₄ ∧ M.mem stage top) ∧
      M.mem codePool X ∧ M.mem residentCodes X ∧
      Fn0_d cut codePool residentCodes ∧
      (∀ stage code, Rd_entry_d stage code residentCodes →
        Js_robust_typical_stage_record_d rawPool rawQueries stage code) := by
  let ψ : UnarySchema 1 := {
    code := closedₛ (.mem .newest (.bound 1)) }
  have hψ : Formula.IsDelta0 ψ.code.erase := by
    simp only [schema_read, ψ]
    exact .mem _ _
  let η : Env M 1 := ⟨fun _ => top, fun _ => top⟩
  have hη : ∀ index, M.mem (η.bound index) X := fun _ => htopX
  have hψsat (stage : M.Domain) : ψ.denote η stage ↔
      M.mem stage top := by
    simp only [ψ, schema_eval, Formula.satisfies_mem_iff,
      Definitional.Term.eval_newest, Term.eval_bound]
    rfl
  obtain_dep ⟨cut, hcutX, hcut⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω hX sourceModel theory ψ hψ η hη hS₄X
  have hcutRead (stage : M.Domain) : M.mem stage cut ↔
      M.mem stage S₄ ∧ M.mem stage top :=
    (hcut stage).trans (and_congr_right fun _ => hψsat stage)
  let algebra := theory.algebra_l _ (ZF.modelsKP (ZFC.models_zf_l V)) hX sourceModel
  obtain_dep ⟨codePool, hcodePoolX, hcodePool⟩ :=
    algebra.product cut rawPool hcutX hrawPoolX
  let ρ := js_robust_typical_resident_limit_record_env rawPool rawQueries
  let φ := js_robust_typical_resident_limit_record_schema
  have hρ : ∀ index, M.mem (ρ.bound index) X :=
    Fin.cases hrawPoolX (fun _ => hrawQueriesX)
  have hsat (stage code : M.Domain) : φ.denote ρ stage code ↔
      Js_robust_typical_stage_record_d rawPool rawQueries stage code :=
    js_robust_typical_resident_limit_record_schema_sat_l (ZFC.models_zf_l V) ρ stage code
  have htotal : ∀ stage, M.mem stage cut →
      ∃ code, M.mem code codePool ∧ φ.denote ρ stage code := by
    intro stage hstage
    have hstageS₄ : M.mem stage S₄ := ((hcutRead stage).mp hstage).1
    obtain_dep ⟨query, hqueryPool, hqueryRow⟩ :=
      hQueries.2.1 stage (stageSource stage hstageS₄)
    obtain_dep ⟨code, hcode⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total stage query
    refine ⟨code, (hcodePool code).mpr
      ⟨stage, hstage, query, hqueryPool, hcode⟩, ?_⟩
    exact (hsat stage code).mpr
      ⟨query, hqueryPool, hcode, hqueryRow⟩
  obtain_dep ⟨residentCodes, hresidentCodesX, residentCodesFn, hresidentRows⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l V) hω hX sourceModel theory φ
      js_robust_typical_resident_limit_record_schema_delta0_l ρ hρ
      hcutX hcodePoolX htotal
  have hrecords : ∀ stage code, Rd_entry_d stage code residentCodes →
      Js_robust_typical_stage_record_d rawPool rawQueries stage code := by
    intro stage code hrow
    exact (hsat stage code).mp (hresidentRows stage code hrow)
  exact ⟨cut, codePool, residentCodes, hcutX, hcutRead,
    hcodePoolX, hresidentCodesX, residentCodesFn, hrecords⟩

/-- The two values read at one low index in the actual common low graph.
The stage-tagged pair codes are retained; no equality of the two values is
asserted. -/
structure Js_robust_typical_resident_limit_common_low_coordinate_d
    (ω source X R u C S T₀ D₀ K T term J Γ S₄ ν lowGraph lowIndex θν θξ : M.Domain)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (pair : Js_robust_typical_canonical_output_pair_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel) : Type u where
  lowIndexω : M.mem lowIndex ω
  lowRowEarlier : Rd_entry_d lowIndex θξ pair.earlier.lowEnum
  lowRowLater : Rd_entry_d lowIndex θν pair.later.lowEnum
  pointEarlier : M.Domain
  pointLater : M.Domain
  pairEarlier : KPair_d M pointEarlier pair.earlier.stage lowIndex
  pairLater : KPair_d M pointLater pair.later.stage lowIndex
  graphEarlier : Rd_entry_d pointEarlier θξ lowGraph
  graphLater : Rd_entry_d pointLater θν lowGraph
  valuesDistinct : θν ≠ θξ
  positiveLater : M.mem θν (pair.later.sigmaMap pair.later.sigmaArgument)
  pattern : M.mem θν (pair.later.sigmaMap pair.later.sigmaArgument) ↔
    M.mem θξ (pair.earlier.sigmaMap pair.earlier.sigmaArgument)
  negativeLater : ¬ M.mem θξ (pair.later.sigmaMap pair.later.sigmaArgument)

/-- Read the paired typical data through the actual common low graph. -/
theoremₛ js_robust_typical_resident_limit_common_low_coordinate_l
    {ω source X R u C S T₀ D₀ K T term J Γ S₄ ν lowGraph b θν θξ lowIndex : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    {pair : Js_robust_typical_canonical_output_pair_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel}
    (typical : Js_robust_typical_separated_pair_typical_data_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν b θν θξ lowIndex sourceModel pair)
    (earlierRead : ∀ index value,
      Rd_entry_d index value pair.earlier.lowEnum ↔
        M.mem index ω ∧
          ∃ point, KPair_d M point pair.earlier.stage index ∧
            Rd_entry_d point value lowGraph)
    (laterRead : ∀ index value,
      Rd_entry_d index value pair.later.lowEnum ↔
        M.mem index ω ∧
          ∃ point, KPair_d M point pair.later.stage index ∧
            Rd_entry_d point value lowGraph) :
    Nonempty (Js_robust_typical_resident_limit_common_low_coordinate_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν lowGraph lowIndex θν θξ
      sourceModel pair) := by
  obtain_dep ⟨pointEarlier, hpairEarlier, hgraphEarlier⟩ :=
    ((earlierRead lowIndex θξ).mp typical.hlowξ).2
  obtain_dep ⟨pointLater, hpairLater, hgraphLater⟩ :=
    ((laterRead lowIndex θν).mp typical.hlowν).2
  refine ⟨?_⟩
  exact {
    lowIndexω := typical.hlowIndexω
    lowRowEarlier := typical.hlowξ
    lowRowLater := typical.hlowν
    pointEarlier := pointEarlier
    pointLater := pointLater
    pairEarlier := hpairEarlier
    pairLater := hpairLater
    graphEarlier := hgraphEarlier
    graphLater := hgraphLater
    valuesDistinct := by
      intro hvalues
      subst θξ
      exact typical.hfail typical.hposν
    positiveLater := typical.hposν
    pattern := typical.hpattern
    negativeLater := typical.hfail }

/-- Boundedness in the same history shell used by the original reflection
consumer. -/
theoremₛ js_robust_typical_resident_limit_disagreement_mem_def_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B
      historyIndex J b term d₀ d₁ θ μ D : M.Domain}
    (hΩ : M.IsOrdinal Ω)
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hJ : Rd_entry_d historyIndex J H) (hb : Rd_entry_d historyIndex b B)
    (hθJ : M.mem θ J) (hμJ : M.mem μ J)
    (hdis : Js_robust_disagreement_d V ω T K term d₀ d₁ b θ μ)
    (hD : ∀ x, M.mem x D ↔ M.mem x Ω ∧ M.mem x Q) :
    M.mem θ D ∧ M.mem μ D := by
  have hθQ : M.mem θ Q :=
    js_gap_old_hull_below_mem_def_l V hΩ history hJ hb hθJ hdis.1
  have hμQ : M.mem μ Q :=
    js_gap_old_hull_below_mem_def_l V hΩ history hJ hb hμJ hdis.2.1
  have hbΩ : M.mem b Ω := (history.firstGaps historyIndex J b hJ hb).1
  have hθΩ : M.mem θ Ω := hΩ.transitive b hbΩ θ hdis.1
  have hμΩ : M.mem μ Ω := hΩ.transitive b hbΩ μ hdis.2.1
  exact ⟨(hD θ).mpr ⟨hθΩ, hθQ⟩, (hD μ).mpr ⟨hμΩ, hμQ⟩⟩

/-- The exact parameter/query rows still needed to instantiate the existing
same-colour contradiction.  These are paper data, not new truth assumptions. -/
structure Js_robust_typical_resident_limit_parameter_bridge_d
    (ω S terms params : M.Domain)
    (stageEarlier stageLater n term d₀ d₁ : M.Domain) : Type u where
  wEarlier : M.Domain
  wLater : M.Domain
  parameterRange : M.Domain
  hterm : Rd_entry_d n term terms
  hwEarlier : Rd_entry_d stageEarlier wEarlier params
  hwLater : Rd_entry_d stageLater wLater params
  hd₀ : Rd_entry_d n d₀ wEarlier
  hd₁ : Rd_entry_d n d₁ wLater
  parameterRow : Fn0_d ω parameterRange wLater

/-- Produce the positive and negative truth values at the same operation
coordinate from the two raw query rows read through the common graph. -/
theoremₛ js_robust_typical_resident_limit_same_coordinate_truth_l
    {ω S T K terms params Qparams rawQueries base pairSpace colours trace D n p θ μ rawPool
      stageEarlier stageLater term d₀ d₁ qEarlier qLater : M.Domain}
    (hTerms : Fn0_d ω T terms) (hParams : Fn0_d S Qparams params)
    (hPair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pairSpace D D)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace)
    (hColourRead : ∀ ν colour, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν colour colours ↔
      M.mem ν S ∧ Js_robust_typical_restriction_d base rawQueries ν colour)
    (hQuerySpec : ∀ ν q, M.mem ν S → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν q rawQueries →
      Js_robust_raw_skolem_query_d V ω S T K terms params rawQueries ν q)
    (hEarlierColour : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stageEarlier trace colours)
    (hLaterColour : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stageLater trace colours)
    (hQueries : Fn0_d S rawPool rawQueries)
    (hqEarlierRaw : Rd_entry_d stageEarlier qEarlier rawQueries)
    (hqLaterRaw : Rd_entry_d stageLater qLater rawQueries)
    (parameterBridge : Js_robust_typical_resident_limit_parameter_bridge_d
      ω S terms params stageEarlier stageLater n term d₀ d₁)
    (hθD : M.mem θ D) (hμD : M.mem μ D) (hpθμ : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes p θ μ)
    (hvalue₀ : Js_gap_term_value_d V ω T K term μ d₀ θ)
    (hnot₁ : ¬ Js_gap_term_value_d V ω T K term μ d₁ θ) :
    M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n p trace ∧ ¬ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n p trace := by
  have hreadEarlier := js_robust_typical_colour_exact_readback_l V (n := n)
    hTerms hPair hBase hColourRead hQuerySpec hEarlierColour hpθμ
  have hpositive : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n p trace :=
    hreadEarlier.mpr ⟨hθD, hμD, term, d₀, parameterBridge.wEarlier, qEarlier,
      hqEarlierRaw, parameterBridge.hterm, parameterBridge.hwEarlier,
      parameterBridge.hd₀, hvalue₀⟩
  have hnegative : ¬ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n p trace := by
    intro hnp
    obtain_dep ⟨z, hz, hzTrace⟩ := hnp
    have laterColour := (hColourRead stageLater trace).mp hLaterColour
    obtain_dep ⟨_, q, hq, hzq⟩ := (laterColour.2 z).mp hzTrace
    have hqEq := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hQueries).1.2 stageLater q qLater hq hqLaterRaw
    have hquery : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n p qLater := ⟨z, hz, hqEq ▸ hzq⟩
    obtain_dep ⟨term', d', w', hterm', hw', hd', hvalue'⟩ :=
      (hQuerySpec stageLater qLater laterColour.1 hqLaterRaw n p θ μ hpθμ).mp hquery
    have htermEq := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hTerms).1.2 n term' term
      hterm' parameterBridge.hterm
    have hwEq := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hParams).1.2 stageLater w' parameterBridge.wLater
      hw' parameterBridge.hwLater
    have hdEq := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) parameterBridge.parameterRow).1.2 n d' d₁
      (hwEq ▸ hd') parameterBridge.hd₁
    exact hnot₁ (htermEq ▸ hdEq ▸ hvalue')
  exact ⟨hpositive, hnegative⟩

/-- Reflect the paired typical-data disagreement while retaining the concrete
canonical outputs `pair.earlier.d` and `pair.later.d`.  The upstream reflection
returns the same witnesses but packages them through local description
definitions; this internal consumer keeps the operation coordinates explicit
for the resident-limit parameter bridge. -/
theoremₛ js_robust_typical_resident_limit_pair_reflected_disagreement_l
    {ω source X R u C S T₀ D₀ K T term J Γ S₄ ν b θν θξ lowIndex : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (pair : Js_robust_typical_canonical_output_pair_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel.1)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (hullSubset : M.MemberSubset J X)
    (hbX : M.MemberSubset b X)
    (hbJ : M.mem b J)
    (hinputB : M.mem pair.earlier.input b)
    (hlowB : M.MemberSubset pair.earlier.low b)
    (hlowIndexω : M.mem lowIndex ω)
    (_hlowν : Rd_entry_d lowIndex θν pair.later.lowEnum)
    (hlowξ : Rd_entry_d lowIndex θξ pair.earlier.lowEnum)
    (hposν : M.mem θν (pair.later.sigmaMap pair.later.sigmaArgument))
    (hpattern : M.mem θν (pair.later.sigmaMap pair.later.sigmaArgument) ↔
      M.mem θξ (pair.earlier.sigmaMap pair.earlier.sigmaArgument))
    (hfail : ¬ M.mem θξ (pair.later.sigmaMap pair.later.sigmaArgument)) :
    ∃ θ μ, M.mem θ J ∧ M.mem μ J ∧
      Js_robust_disagreement_d V ω T K term pair.earlier.d pair.later.d b θ μ := by
  let descξ := js_robust_typical_canonical_description_actual V pair.earlier
  let descν := js_robust_typical_canonical_description_actual V pair.later
  have hdξ : descξ.d = pair.earlier.d := rfl
  have hdν : descν.d = pair.later.d := rfl
  have hinputξ : descξ.input = pair.earlier.alpha := pair.earlier.inputAlpha
  have hinputν : descν.input = pair.later.alpha := pair.later.inputAlpha
  have htargetξ : descξ.target = pair.earlier.sigmaImage := rfl
  have htargetν : descν.target = pair.later.sigmaImage := rfl
  have hevalξ : ∀ ξ, M.mem ξ X →
      (M.mem ξ descξ.target ↔
        Js_gap_term_value_d V ω T K term pair.earlier.alpha descξ.d ξ) :=
    fun ξ hξ => js_robust_typical_canonical_description_eval_l V pair.earlier hξ
  have hevalν : ∀ ξ, M.mem ξ X →
      (M.mem ξ descν.target ↔
        Js_gap_term_value_d V ω T K term pair.later.alpha descν.d ξ) :=
    fun ξ hξ => js_robust_typical_canonical_description_eval_l V pair.later hξ
  have hinputEq : descν.input = descξ.input := by
    rw [hinputν, hinputξ, pair.sameAlpha]
  have htargetξMap : descξ.target = pair.earlier.sigmaMap pair.earlier.sigmaArgument :=
    htargetξ.trans pair.earlier.sigmaImageEq
  have htargetνMap : descν.target = pair.later.sigmaMap pair.later.sigmaArgument :=
    htargetν.trans pair.later.sigmaImageEq
  have hposν' : M.mem θν descν.target := by
    rw [htargetνMap]
    exact hposν
  have hpattern' : M.mem θν descν.target ↔ M.mem θξ descξ.target := by
    rw [htargetνMap, htargetξMap]
    exact hpattern
  have hfail' : ¬ M.mem θξ descν.target := by
    rw [htargetνMap]
    exact hfail
  have hθξlow : M.mem θξ pair.earlier.low :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) pair.earlier.lowEnumFn).output_mem_of_pairMember hlowξ
  have hθξX : M.mem θξ X := pair.earlier.lowX θξ hθξlow
  have hdDistinct : descξ.d ≠ descν.d := by
    intro hdEq
    have hposξ' : M.mem θξ descξ.target := hpattern'.mp hposν'
    have hvalueξ : Js_gap_term_value_d V ω T K term pair.earlier.alpha descξ.d θξ :=
      (hevalξ θξ hθξX).mp hposξ'
    have hvalueν : Js_gap_term_value_d V ω T K term pair.later.alpha descν.d θξ := by
      simpa only [pair.sameAlpha, hdEq] using hvalueξ
    exact hfail' ((hevalν θξ hθξX).mpr hvalueν)
  have hdis₀ : Js_robust_disagreement_d V ω T K term descξ.d descν.d b θξ descξ.input :=
    js_robust_typical_actual_initial_disagreement_l V sourceModel.1 descξ descν
      hinputEq hinputB hlowB hlowIndexω _hlowν hlowξ hposν' hpattern' hfail'
  have termMem : M.mem term T := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, hterm, _, _⟩ := hdis₀.2.2.1
    exact hterm
  have params₁J : ∀ j, M.mem (descν.matrix.q j) J :=
    fun j => descν.paramsJ _ _ (descν.matrix.paramRow j)
  obtain_dep ⟨θ, μ, hθJ, hμJ, hdis⟩ :=
    js_robust_typical_disagreement_reflect_from_matrices_l V (T := T)
      hω sourceModel skolem descξ.matrix descν.matrix termMem tv
      hullSubset hbX descξ.nω descξ.params descξ.paramsJ params₁J hbJ descξ.inputX hdis₀
  exact ⟨θ, μ, hθJ, hμJ, by simpa only [hdξ, hdν] using hdis⟩

/-- Consumer for an already selected stationary pair and the Round 110 common
query graph.  The graph is used to read back both raw query rows before the
existing same-colour contradiction is applied. -/
theoremₛ js_robust_typical_resident_limit_given_pair_contradiction_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B
      historyIndex J b source R C u S T₀ D₀ term Γ S₄ ν base colours trace
      rawPool rawQueries pairSpace D n θν θξ lowIndex terms params Qparams
      lowGraph cut : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω)
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hJ : Rd_entry_d historyIndex J H) (hb : Rd_entry_d historyIndex b B)
    (hD : ∀ x, M.mem x D ↔ M.mem x Ω ∧ M.mem x Q)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (hullSubset : M.MemberSubset J X) (hbX : M.MemberSubset b X)
    (pair : Js_robust_typical_canonical_output_pair_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel.1)
    (typicalData : Js_robust_typical_separated_pair_typical_data_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν b θν θξ lowIndex sourceModel.1 pair)
    (lowCoordinate : Js_robust_typical_resident_limit_common_low_coordinate_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν lowGraph lowIndex θν θξ
      sourceModel.1 pair)
    (hTerms : Fn0_d ω T terms) (hParams : Fn0_d S Qparams params)
    (hPair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pairSpace D D)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace)
    (hColourRead : ∀ ν colour, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν colour colours ↔
      M.mem ν S ∧ Js_robust_typical_restriction_d base rawQueries ν colour)
    (hQuerySpec : ∀ ν q, M.mem ν S → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν q rawQueries →
      Js_robust_raw_skolem_query_d V ω S T K terms params rawQueries ν q)
    (hConstant : ∀ stage, M.mem stage S₄ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage trace colours)
    (hQueries : Fn0_d S rawPool rawQueries)
    (queryGraph : M.Domain)
    (hlocal : ∀ stage query, Rd_entry_d stage query queryGraph ↔
      M.mem stage cut ∧ Rd_entry_d stage query rawQueries)
    (hstageEarlierCut : M.mem pair.earlier.stage cut)
    (hstageLaterCut : M.mem pair.later.stage cut)
    (parameterBridge : Js_robust_typical_resident_limit_parameter_bridge_d
      ω S terms params pair.earlier.stage pair.later.stage n term
      pair.earlier.d pair.later.d) :
    False := by
  let typical : Js_robust_typical_separated_pair_typical_data_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν b θν θξ lowIndex
      sourceModel.1 pair := {
    hbJ := typicalData.hbJ
    hinputB := typicalData.hinputB
    hlowB := typicalData.hlowB
    hlowIndexω := lowCoordinate.lowIndexω
    hlowν := lowCoordinate.lowRowLater
    hlowξ := lowCoordinate.lowRowEarlier
    hposν := lowCoordinate.positiveLater
    hpattern := lowCoordinate.pattern
    hfail := lowCoordinate.negativeLater }
  obtain_dep ⟨θ, μ, hθJ, hμJ, hdis⟩ :=
    js_robust_typical_resident_limit_pair_reflected_disagreement_l V hω sourceModel
      skolem pair tv hullSubset hbX typical.hbJ typical.hinputB typical.hlowB
      typical.hlowIndexω typical.hlowν typical.hlowξ typical.hposν
      typical.hpattern typical.hfail
  obtain_dep ⟨hθD, hμD⟩ :=
    js_robust_typical_resident_limit_disagreement_mem_def_l V hΩ history hJ hb
      hθJ hμJ hdis hD
  have hEarlierS : M.mem pair.earlier.stage S :=
    ((hColourRead pair.earlier.stage trace).mp
      (hConstant pair.earlier.stage pair.earlierS₄)).1
  have hLaterS : M.mem pair.later.stage S :=
    ((hColourRead pair.later.stage trace).mp
      (hConstant pair.later.stage pair.laterS₄)).1
  obtain_dep ⟨qEarlier, hqEarlier⟩ :=
    hQueries.2.1 pair.earlier.stage hEarlierS
  obtain_dep ⟨qLater, hqLater⟩ :=
    hQueries.2.1 pair.later.stage hLaterS
  have hqEarlierGraph : Rd_entry_d pair.earlier.stage qEarlier queryGraph :=
    (hlocal pair.earlier.stage qEarlier).mpr ⟨hstageEarlierCut, hqEarlier.2⟩
  have hqLaterGraph : Rd_entry_d pair.later.stage qLater queryGraph :=
    (hlocal pair.later.stage qLater).mpr ⟨hstageLaterCut, hqLater.2⟩
  have hqEarlierRaw : Rd_entry_d pair.earlier.stage qEarlier rawQueries :=
    ((hlocal pair.earlier.stage qEarlier).mp hqEarlierGraph).2
  have hqLaterRaw : Rd_entry_d pair.later.stage qLater rawQueries :=
    ((hlocal pair.later.stage qLater).mp hqLaterGraph).2
  obtain_dep ⟨p, hpθμ⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total θ μ
  obtain_dep ⟨hpositive, hnegative⟩ :=
    js_robust_typical_resident_limit_same_coordinate_truth_l V
      hTerms hParams hPair hBase hColourRead hQuerySpec
      (hConstant pair.earlier.stage pair.earlierS₄)
      (hConstant pair.later.stage pair.laterS₄)
      hQueries hqEarlierRaw hqLaterRaw parameterBridge hθD hμD hpθμ
      hdis.2.2.1 hdis.2.2.2
  exact hnegative hpositive

/-- Produce the stationary pair, its common low graph, a bounded resident cut,
and the Round 110 common original query graph from the coherent collapse
chain. -/
theoremₛ js_robust_typical_actual_collapse_resident_limit_evidence_l
    {ω Ω S₄ Γ source X R u C S T₀ D₀ K T term J alpha
      codes sequences valuePool decoder rawPool rawQueries : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (hS₄ : Oc_stationary_d Ω S₄)
    (hS₄X : M.mem S₄ X) (omegaMem : M.mem ω X) (hΩX : M.mem Ω X)
    (successor bound : M.Domain → M.Domain)
    (collapseData : ∀ stage, M.mem stage S₄ →
      Js_robust_typical_actual_collapse_successor_bound_d V
        Ω ω source X R u C S T₀ D₀ K T term J stage (successor stage)
        (bound stage) sourceModel.1)
    {p : Nat} (φ : BinarySchema p)
    (hφ : Formula.IsDelta0 φ.code.erase)
    (ρ : Env M p) (hρ : ∀ index, M.mem (ρ.bound index) X)
    (codesMem : M.mem codes X) (sequencesMem : M.mem sequences X)
    (valuePoolMem : M.mem valuePool X) (decoderMem : M.mem decoder X)
    (decodeFn : Fn0_d codes sequences decoder)
    (lowRange : ∀ stage hstage,
      M.MemberSubset (collapseData stage hstage).description.low valuePool)
    (codeDecodes : ∀ stage hstage code,
      φ.denote ρ stage code →
        Rd_entry_d code (collapseData stage hstage).description.lowEnum decoder)
    (codeCoverage : ∀ stage, M.mem stage S₄ →
      ∃ code, M.mem code codes ∧ φ.denote ρ stage code)
    (stageAlpha : ∀ stage hstage,
      (collapseData stage hstage).description.alpha = alpha)
    (gammaTransitive : M.TransitiveSet Γ)
    (carrierMem : ∀ stage hstage,
      M.mem (collapseData stage hstage).description.parameterCarrier Γ)
    (carrierNested : ∀ ξ ν (hξ : M.mem ξ S₄) (hν : M.mem ν S₄)
      (_hξν : M.mem ξ ν),
      M.MemberSubset (collapseData ν hν).description.parameterCarrier
        (collapseData ξ hξ).description.parameterCarrier)
    (hrawPoolX : M.mem rawPool X) (hrawQueriesX : M.mem rawQueries X)
    (hQueries : Fn0_d S rawPool rawQueries)
    (stageSource : ∀ stage, M.mem stage S₄ → M.mem stage S) :
    ∃ (pairPool lowGraph stageEarlier stageLater top cut codePool residentCodes
      rows queryGraph : M.Domain)
      (hEarlier : M.mem stageEarlier S₄) (hLater : M.mem stageLater S₄)
      (pair : Js_robust_typical_canonical_output_pair_d V
        ω source X R u C S T₀ D₀ K T term J Γ S₄ stageLater sourceModel.1),
      pair.earlier = (collapseData stageEarlier hEarlier).description ∧
      pair.later = (collapseData stageLater hLater).description ∧
      M.mem pairPool X ∧ M.mem lowGraph X ∧ M.IsSetRelation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) lowGraph ∧
      (∀ stage hstage,
        M.mem (collapseData stage hstage).description.lowEnum X) ∧
      (∀ stage hstage index value,
        Rd_entry_d index value (collapseData stage hstage).description.lowEnum ↔
          M.mem index ω ∧
            ∃ point, KPair_d M point stage index ∧
              Rd_entry_d point value lowGraph) ∧
      M.mem top Ω ∧ M.mem stageEarlier top ∧ M.mem stageLater top ∧
      M.mem cut X ∧
      (∀ stage, M.mem stage cut ↔ M.mem stage S₄ ∧ M.mem stage top) ∧
      M.mem stageEarlier cut ∧ M.mem stageLater cut ∧
      M.mem codePool X ∧ M.mem residentCodes X ∧
      Fn0_d cut codePool residentCodes ∧
      (∀ stage code, Rd_entry_d stage code residentCodes →
        Js_robust_typical_stage_record_d rawPool rawQueries stage code) ∧
      M.mem rows X ∧
      Js_robust_typical_resident_bounded_origin_rows_d
        X cut rawPool rawQueries rows ∧
      (∀ code, M.mem code rows ↔
        ∃ stage, M.mem stage cut ∧ Rd_entry_d stage code residentCodes) ∧
      M.mem queryGraph X ∧ Fn0_d cut rawPool queryGraph ∧
      (∀ stage query, Rd_entry_d stage query queryGraph ↔
        M.mem stage cut ∧ Rd_entry_d stage query rawQueries) := by
  obtain_dep ⟨covered, _descriptionRelation, _codeTable, lowEnums,
    _hcoveredX, _hdescriptionRelationX, _hcodeTableX, hlowEnumsX,
    _hcoveredSubset, _hdescriptionRelationRel, _hdescriptionRelation,
    hcoveredRead, _hcodeTableFn, hlowEnumsFn, _hcodeRowRead,
    _hcodeTotalRow, hlowExact, hlowData⟩ :=
    js_robust_typical_low_family_from_bounded_codes_l V
      hω hX sourceModel theory hS₄X
      (fun stage hstage => (collapseData stage hstage).description)
      φ hφ ρ hρ codesMem sequencesMem decoderMem decodeFn lowRange codeDecodes
  have hcoveredEq : covered = S₄ := (ZFC.models_zf_l V).1.eq_of_same_members covered S₄ (fun stage => by
    constructor
    · intro hstage
      exact ((hcoveredRead stage).mp hstage).1
    · intro hstage
      exact (hcoveredRead stage).mpr ⟨hstage, codeCoverage stage hstage⟩)
  have hlowEnumsFnS₄ : Fn0_d S₄ sequences lowEnums :=
    hcoveredEq ▸ hlowEnumsFn
  have hstageCovered (stage : M.Domain) (hstage : M.mem stage S₄) :
      M.mem stage covered := hcoveredEq.symm ▸ hstage
  have hlowRow (stage : M.Domain) (hstage : M.mem stage S₄) :
      Rd_entry_d stage (collapseData stage hstage).description.lowEnum lowEnums :=
    (hlowExact stage hstage (hstageCovered stage hstage)
      (collapseData stage hstage).description.lowEnum).mpr rfl
  have hlowTableFn (stage : M.Domain) (hstage : M.mem stage S₄) :
      Fn0_d ω valuePool (collapseData stage hstage).description.lowEnum :=
    (hlowData stage hstage (hstageCovered stage hstage)).2.1
  have hlowTableFunction (stage : M.Domain) (hstage : M.mem stage S₄) :
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (collapseData stage hstage).description.lowEnum :=
    (hlowData stage hstage (hstageCovered stage hstage)).2.2
  obtain_dep ⟨pairPool, lowGraph, stageEarlier, stageLater, hEarlier, hLater,
    pair, hearlier, hlater, hpairPoolX, hlowGraphX, hlowGraphRel, hlowMem, hlowRead⟩ :=
    js_robust_typical_actual_collapse_uniform_low_enumeration_l V
      hω hX sourceModel theory hΩ hS₄ hS₄X omegaMem
      successor bound collapseData sequencesMem hlowEnumsFnS₄ hlowEnumsX valuePoolMem
      (lowEnumGraph := fun stage hstage => (collapseData stage hstage).description.lowEnum)
      (lowEnumGraphRow := hlowRow)
      (lowEnumTableFunction := hlowTableFunction)
      (lowEnumTableFn := hlowTableFn)
      (lowEnumTableExtends := fun stage hstage index value hrow => hrow)
      stageAlpha gammaTransitive carrierMem carrierNested
  have hEarlierΩ : M.mem stageEarlier Ω := hS₄.1 stageEarlier hEarlier
  have hLaterΩ : M.mem stageLater Ω := hS₄.1 stageLater hLater
  obtain_dep ⟨top, htopS₄, hEarlierTop, hLaterTop⟩ :=
    js_robust_stationary_above_pair_l V hΩ hS₄ hEarlierΩ hLaterΩ
  have htopΩ : M.mem top Ω := hS₄.1 top htopS₄
  have htopX : M.mem top X := hX Ω hΩX top htopΩ
  obtain_dep ⟨cut, codePool, residentCodes, hcutX, hcutRead,
    hcodePoolX, hresidentCodesX, residentCodesFn, hrecords⟩ :=
    js_robust_typical_resident_limit_cut_codes_l V
      hω hX sourceModel theory hS₄X hrawPoolX hrawQueriesX htopX
      hQueries stageSource
  have hEarlierCut : M.mem stageEarlier cut :=
    (hcutRead stageEarlier).mpr ⟨hEarlier, hEarlierTop⟩
  have hLaterCut : M.mem stageLater cut :=
    (hcutRead stageLater).mpr ⟨hLater, hLaterTop⟩
  obtain_dep ⟨rows, queryGraph, queryPool, hrowsX, horigin, hrowsRead,
    hqueryGraphX, hqueryPoolX, hqueryPoolSpec, hqueryGraphFn,
    hqueryGraphFunction, hqueryGraphBound, hcutStages, hlocal⟩ :=
    js_robust_typical_resident_limit_segment_query_graph_l V
      hω hX sourceModel theory hcutX hrawPoolX hQueries
      hresidentCodesX residentCodesFn hrecords
  exact ⟨pairPool, lowGraph, stageEarlier, stageLater, top, cut, codePool,
    residentCodes, rows, queryGraph, hEarlier, hLater, pair, hearlier, hlater,
    hpairPoolX, hlowGraphX, hlowGraphRel, hlowMem, hlowRead, htopΩ,
    hEarlierTop, hLaterTop, hcutX, hcutRead, hEarlierCut, hLaterCut,
    hcodePoolX, hresidentCodesX, residentCodesFn, hrecords, hrowsX, horigin,
    hrowsRead, hqueryGraphX, hqueryGraphFn, hlocal⟩

/-- End-to-end mini-universe consumer.  The pair is selected by the existing
stationary selector inside the evidence producer; the final contradiction is
then obtained in the same history shell. -/
theoremₛ js_robust_typical_actual_collapse_resident_limit_contradiction_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B
      historyIndex J b source R C u S T₀ D₀ term Γ S₄ alpha
      codes sequences valuePool decoder rawPool rawQueries base colours trace
      pairSpace D n θν θξ lowIndex terms params Qparams : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X R)
    (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (hS₄ : Oc_stationary_d Ω S₄)
    (hS₄X : M.mem S₄ X) (omegaMem : M.mem ω X) (hΩX : M.mem Ω X)
    (successor bound : M.Domain → M.Domain)
    (collapseData : ∀ stage, M.mem stage S₄ →
      Js_robust_typical_actual_collapse_successor_bound_d V
        Ω ω source X R u C S T₀ D₀ K T term J stage (successor stage)
        (bound stage) sourceModel.1)
    {p : Nat} (φ : BinarySchema p)
    (hφ : Formula.IsDelta0 φ.code.erase)
    (ρ : Env M p) (hρ : ∀ index, M.mem (ρ.bound index) X)
    (codesMem : M.mem codes X) (sequencesMem : M.mem sequences X)
    (valuePoolMem : M.mem valuePool X) (decoderMem : M.mem decoder X)
    (decodeFn : Fn0_d codes sequences decoder)
    (lowRange : ∀ stage hstage,
      M.MemberSubset (collapseData stage hstage).description.low valuePool)
    (codeDecodes : ∀ stage hstage code,
      φ.denote ρ stage code →
        Rd_entry_d code (collapseData stage hstage).description.lowEnum decoder)
    (codeCoverage : ∀ stage, M.mem stage S₄ →
      ∃ code, M.mem code codes ∧ φ.denote ρ stage code)
    (stageAlpha : ∀ stage hstage,
      (collapseData stage hstage).description.alpha = alpha)
    (gammaTransitive : M.TransitiveSet Γ)
    (carrierMem : ∀ stage hstage,
      M.mem (collapseData stage hstage).description.parameterCarrier Γ)
    (carrierNested : ∀ ξ ν (hξ : M.mem ξ S₄) (hν : M.mem ν S₄)
      (_hξν : M.mem ξ ν),
      M.MemberSubset (collapseData ν hν).description.parameterCarrier
        (collapseData ξ hξ).description.parameterCarrier)
    (hrawPoolX : M.mem rawPool X) (hrawQueriesX : M.mem rawQueries X)
    (hQueries : Fn0_d S rawPool rawQueries)
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hJ : Rd_entry_d historyIndex J H) (hb : Rd_entry_d historyIndex b B)
    (hD : ∀ x, M.mem x D ↔ M.mem x Ω ∧ M.mem x Q)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (hullSubset : M.MemberSubset J X) (hbX : M.MemberSubset b X)
    (typicalAt : ∀ ν (pair : Js_robust_typical_canonical_output_pair_d V
        ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel.1),
      Js_robust_typical_separated_pair_typical_data_d V
        ω source X R u C S T₀ D₀ K T term J Γ S₄ ν b θν θξ lowIndex
        sourceModel.1 pair)
    (parameterBridge : ∀ ν (pair : Js_robust_typical_canonical_output_pair_d V
        ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel.1),
      Js_robust_typical_resident_limit_parameter_bridge_d
        ω S terms params pair.earlier.stage pair.later.stage n term
        pair.earlier.d pair.later.d)
    (hTerms : Fn0_d ω T terms) (hParams : Fn0_d S Qparams params)
    (hPair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pairSpace D D)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace)
    (hColourRead : ∀ ν colour, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν colour colours ↔
      M.mem ν S ∧ Js_robust_typical_restriction_d base rawQueries ν colour)
    (hQuerySpec : ∀ ν q, M.mem ν S → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν q rawQueries →
      Js_robust_raw_skolem_query_d V ω S T K terms params rawQueries ν q)
    (hConstant : ∀ stage, M.mem stage S₄ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage trace colours) :
    False := by
  obtain_dep ⟨pairPool, lowGraph, stageEarlier, stageLater, top, cut, codePool,
    residentCodes, rows, queryGraph, hEarlier, hLater, pair, hearlier, hlater,
    _hpairPoolX, _hlowGraphX, _hlowGraphRel, _hlowMem, hlowRead, _htopΩ,
    _hEarlierTop, _hLaterTop, hcutX, _hcutRead, hEarlierCut, hLaterCut,
    _hcodePoolX, _hresidentCodesX, _residentCodesFn, _hrecords, _hrowsX,
    _horigin, _hrowsRead, hqueryGraphX, hqueryGraphFn, hlocal⟩ :=
    js_robust_typical_actual_collapse_resident_limit_evidence_l V
      hω hX sourceModel theory hΩ hS₄ hS₄X omegaMem hΩX
      successor bound collapseData φ hφ ρ hρ codesMem sequencesMem valuePoolMem
      decoderMem decodeFn lowRange codeDecodes codeCoverage stageAlpha
      gammaTransitive carrierMem carrierNested hrawPoolX hrawQueriesX hQueries
      (fun stage hstage => ((hColourRead stage trace).mp (hConstant stage hstage)).1)
  have hearlierRead : ∀ index value,
      Rd_entry_d index value pair.earlier.lowEnum ↔
        M.mem index ω ∧
          ∃ point, KPair_d M point pair.earlier.stage index ∧
            Rd_entry_d point value lowGraph := by
    intro index value
    rw [hearlier, (collapseData stageEarlier hEarlier).stageEq]
    exact hlowRead stageEarlier hEarlier index value
  have hlaterRead : ∀ index value,
      Rd_entry_d index value pair.later.lowEnum ↔
        M.mem index ω ∧
          ∃ point, KPair_d M point pair.later.stage index ∧
            Rd_entry_d point value lowGraph := by
    intro index value
    rw [hlater, (collapseData stageLater hLater).stageEq]
    exact hlowRead stageLater hLater index value
  have hEarlierStage : pair.earlier.stage = stageEarlier := by
    rw [hearlier]
    exact (collapseData stageEarlier hEarlier).stageEq
  have hLaterStage : pair.later.stage = stageLater := by
    rw [hlater]
    exact (collapseData stageLater hLater).stageEq
  have hEarlierCutPair : M.mem pair.earlier.stage cut := by
    rw [hEarlierStage]
    exact hEarlierCut
  have hLaterCutPair : M.mem pair.later.stage cut := by
    rw [hLaterStage]
    exact hLaterCut
  let typicalData := typicalAt stageLater pair
  obtain_dep ⟨lowCoordinate⟩ :=
    js_robust_typical_resident_limit_common_low_coordinate_l V
      typicalData hearlierRead hlaterRead
  exact js_robust_typical_resident_limit_given_pair_contradiction_l V
    hω (hΩ.isCardinal.1) history hJ hb hD sourceModel skolem tv hullSubset hbX
    pair typicalData lowCoordinate hTerms hParams hPair hBase hColourRead
    hQuerySpec hConstant hQueries queryGraph hlocal hEarlierCutPair hLaterCutPair
    (parameterBridge stageLater pair)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
