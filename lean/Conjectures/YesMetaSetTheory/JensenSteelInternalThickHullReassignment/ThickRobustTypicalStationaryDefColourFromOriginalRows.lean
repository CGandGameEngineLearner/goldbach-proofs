import YesMetaZFC.SetTheory.Card.PowerBound
import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalStageGapReadback


/-!
# Lemma 4.31, the stationary Def colour from original rows

Separation on `ω × (D × D)` gives the exact colour of each stage directly
from the original operation, term and parameter graphs. The internal
well-order of `D = Def^W ∩ Ω` supplies its low enumeration. The power bound
and pressing down yield one common colour on a stationary subset of S3.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

section
variable (Jp : kpair_convention_l.Interpretation M)

set_predicate Js_robust_original_def_colour_cell_d / js_robust_original_def_colour_cell_m
    (ω D T K terms params stage code) in M using Jp :=
  ⟪∃ n ∈ ω, ∃ θ ∈ D, ∃ μ ∈ D, ∃ p t w d row,
    kpair0_sat_l(code,n,p) ∧ kpair0_sat_l(p,θ,μ) ∧
    rd_entry0_sat_l(n,t,terms) ∧ rd_entry0_sat_l(stage,w,params) ∧
    rd_entry0_sat_l(n,d,w) ∧ Js_gap_term_row_d(ω,T,K,t,μ,d,θ,row)⟫

set_predicate Js_robust_original_def_colour_at_d / js_robust_original_def_colour_at_m
    (ω D T K terms params base stage colour) in M using Jp :=
  ⟪∀ code, code ∈ colour ↔ code ∈ base ∧
    Js_robust_original_def_colour_cell_d(ω,D,T,K,terms,params,stage,code)⟫

end

/-- Materialize the colours as one internal function of the stages. -/
theoremₛ js_robust_typical_def_colour_graph_of_original_rows_l
    {ω D S₃ T K terms params base pool : M.Domain}
    (hPool : M.IsPowerSetOf pool base) :
    ∃ colours, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colours S₃ pool ∧
      ∀ stage colour, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage colour colours ↔
        M.mem stage S₃ ∧
          Js_robust_original_def_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω D T K terms params base stage colour := by
  have point (stage : M.Domain) :
      ∃ colour, Js_robust_original_def_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω D T K terms params base stage colour := by
    obtainₛ colour, readColour :=
      ⟪code ∈ base | Js_robust_original_def_colour_cell_d(ω,D,T,K,terms,params,stage,code)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
    exact ⟨colour, readColour⟩
  obtainₛ colours, fn, readColours :=
    ⟪stage ∈ S₃ ↦ colour ∈ pool |
      Js_robust_original_def_colour_at_d(ω,D,T,K,terms,params,base,stage,colour)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case unique =>
    intro stage _ colour other hColour hOther
    exact (ZFC.models_zf_l V).1.eq_of_same_members colour other fun code =>
      (hColour code).trans (hOther code).symm
  case bound =>
    intro stage colour _ spec
    exact (hPool colour).mpr fun code hc => ((spec code).mp hc).1
  exact ⟨colours, fn, readColours⟩

/-- A colour cell reads back at the same term and finite assignment rows. -/
theoremₛ js_robust_typical_def_colour_original_row_read_l
    {ω D S₃ T K terms params parameterPool pairSpace base
      stage colour n θ μ p code w term d : M.Domain}
    (hTerms : Fn0_d ω T terms) (hParams : Fn0_d S₃ parameterPool params)
    (hPair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pairSpace D D)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace)
    (hColour : Js_robust_original_def_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω D T K terms params base stage colour)
    (hTheta : M.mem θ D) (hMu : M.mem μ D)
    (hp : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes p θ μ) (hCode : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes code n p)
    (ht : Rd_entry_d n term terms) (hw : Rd_entry_d stage w params)
    (hAssignment : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) w) (hd : Rd_entry_d n d w) :
    M.mem code colour ↔ Js_gap_term_value_d V ω T K term μ d θ := by
  constructor
  · intro hCell
    obtain_dep ⟨n', _, θ', _, μ', _, p', term', w', d', row,
      hCode', hp', ht', hw', hd', hrow⟩ := ((hColour code).mp hCell).2
    obtain ⟨hnEq, hpEq⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective hCode' hCode
    subst n'
    subst p'
    obtain ⟨hThetaEq, hMuEq⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective hp' hp
    subst θ'
    subst μ'
    have hTermEq : term' = term := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hTerms).1.2 n term' term ht' ht
    have hWEq : w' = w := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hParams).1.2 stage w' w hw' hw
    subst term'
    subst w'
    have hDEq : d' = d := hAssignment.2 n d' d hd' hd
    subst d'
    exact (js_gap_term_value_iff_row_l V).mpr ⟨row, hrow⟩
  · intro hValue
    obtain_dep ⟨row, hrow⟩ := (js_gap_term_value_iff_row_l V).mp hValue
    have hn := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hTerms).input_mem_of_pairMember ht
    have hpSpace := (hPair p).mpr ⟨θ, hTheta, μ, hMu, hp⟩
    have hCodeBase := (hBase code).mpr ⟨n, hn, p, hpSpace, hCode⟩
    exact (hColour code).mpr ⟨hCodeBase, n, hn, θ, hTheta, μ, hMu, p, term, w, d, row,
      hCode, hp, ht, hw, hd, hrow⟩

/-- Realize the counterhypothesis `otp(Def^W ∩ Ω) < τ` as an internal
enumeration and use the power bound to press down the actual colour graph. -/
theoremₛ js_robust_typical_stationary_def_colour_of_original_rows_l
    {ω Ω τ S₃ Q T K terms params : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (ωΩ : M.mem ω Ω)
    (hτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωτ : M.mem ω τ)
    (hS₃ : Oc_stationary_d Ω S₃)
    (defOrderBound : ∀ D relation β,
      (∀ x, M.mem x D ↔ M.mem x Ω ∧ M.mem x Q) →
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y relation ↔ M.mem x D ∧ M.mem y D ∧ M.mem x y) →
      M.IsWellOrderType (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) relation D β → M.mem β τ)
    (smallPowers : ∀ α, M.mem α τ → ∃ κ, M.mem κ Ω ∧
      ∀ power, M.IsPowerSetOf power α → M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ power) :
    ∃ D pairSpace base pool colours colorCard S₄ colour,
      (∀ x, M.mem x D ↔ M.mem x Ω ∧ M.mem x Q) ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pairSpace D D ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace ∧
      M.IsPowerSetOf pool base ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colours S₃ pool ∧
      M.mem colorCard Ω ∧ M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colorCard pool ∧
      (∀ stage shade, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage shade colours ↔
        M.mem stage S₃ ∧
          Js_robust_original_def_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω D T K terms params base stage shade) ∧
      Oc_stationary_d Ω S₄ ∧ M.MemberSubset S₄ S₃ ∧ M.mem colour pool ∧
      ∀ stage, M.mem stage S₄ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) stage colour colours := by
  obtainₛ D, readD := ⟪x ∈ Ω | x ∈ Q⟫ via (ZFC.models_zf_l V)
  have hDΩ : M.MemberSubset D Ω := fun x hx => ((readD x).mp hx).1
  obtain_dep ⟨relation, β, readRelation, hOrder, hType⟩ :=
    ZF.exists_membershipWellOrderType_of_subsetOrdinal (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hΩ.isCardinal.1 hDΩ
  have hβ : M.IsOrdinal β := hType.isOrdinal (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hOrder
  have hβτ := defOrderBound D relation β readD readRelation hType
  obtain_dep ⟨enum, hEnum⟩ := (hType.equinumerous (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hOrder).symm (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ pairSpace, hPair := ⟪D × D⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ base, hBase := ⟪ω × pairSpace⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ pool, hPool := ⟪𝒫(base)⟫ via (ZFC.models_zf_l V)
  obtain_dep ⟨α, hατ, hα⟩ :=
    js_robust_typical_base_cardinal_small_l V hω hτ ωτ hβ hβτ hEnum hPair hBase
  obtainₛ power, hPower := ⟪𝒫(α)⟫ via (ZFC.models_zf_l V)
  obtain_dep ⟨colorCard, hColorSmall, hColorPower⟩ := smallPowers α hατ
  obtain_dep ⟨_, hαToBase⟩ := hα.2
  obtain_dep ⟨_, hBaseToα⟩ := hα.2.symm (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have hPoolEq : M.Equinumerous (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) power pool :=
    ZF.equinumerous_of_cardinalLessOrEqual (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      (ZF.power_injection_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hPower hPool hαToBase.1)
      (ZF.power_injection_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hPool hPower hBaseToα.1)
  have hColorCard : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colorCard pool :=
    ⟨(hColorPower power hPower).1, (hColorPower power hPower).2.trans (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hPoolEq⟩
  obtain_dep ⟨colours, hColours, readColours⟩ :=
    js_robust_typical_def_colour_graph_of_original_rows_l V
      (ω := ω) (D := D) (S₃ := S₃) (T := T) (K := K) (terms := terms) (params := params) hPool
  obtain_dep ⟨colour, S₄, hColourPool, hS₄, hS₄S₃, hConstant⟩ :=
    js_robust_stationary_same_colour_l V hω ωΩ hΩ hS₃ hColorCard hColorSmall hColours
  exact ⟨D, pairSpace, base, pool, colours, colorCard, S₄, colour,
    readD, hPair, hBase, hPool, hColours, hColorSmall, hColorCard,
    readColours, hS₄, hS₄S₃, hColourPool, hConstant⟩

/-- Compare both actual evaluations below the earlier gap. A disagreement in
either direction reflects to two Def ordinals in the earlier history hull. -/
theoremₛ js_robust_typical_def_colour_agreement_below_gap_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B
      historyIndex oldHull b source R u C S T₀ D₀ term archive D pairSpace base
      S₃ terms params parameterPool n colour wξ wν : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω)
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hHull : Rd_entry_d historyIndex oldHull H) (hGap : Rd_entry_d historyIndex b B)
    (hD : ∀ x, M.mem x D ↔ M.mem x Ω ∧ M.mem x Q)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C oldHull)
    (hHullX : M.MemberSubset oldHull X) (hbX : M.MemberSubset b X)
    (earlier later : Js_robust_typical_canonical_description_data_d V
      ω source X R u C S T₀ D₀ K T term archive sourceModel.1)
    (sameAlpha : earlier.alpha = later.alpha) (alphaBelow : M.mem earlier.alpha b)
    (paramsEarlier : ∀ i x, Rd_entry_d i x earlier.d → M.mem x oldHull)
    (paramsLater : ∀ i x, Rd_entry_d i x later.d → M.mem x oldHull)
    (hTerms : Fn0_d ω T terms) (hParams : Fn0_d S₃ parameterPool params)
    (hPair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pairSpace D D)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace)
    (hColourξ : Js_robust_original_def_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω D T K terms params base earlier.stage colour)
    (hColourν : Js_robust_original_def_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω D T K terms params base later.stage colour)
    (termRow : Rd_entry_d n term terms)
    (earlierAssignment : Rd_entry_d earlier.stage wξ params)
    (laterAssignment : Rd_entry_d later.stage wν params)
    (earlierFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) wξ) (laterFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) wν)
    (earlierRow : Rd_entry_d n earlier.d wξ) (laterRow : Rd_entry_d n later.d wν) :
    ∀ θ, M.mem θ b →
      (M.mem θ (earlier.sigmaMap earlier.sigmaArgument) ↔
        M.mem θ (later.sigmaMap later.sigmaArgument)) := by
  intro θ hθb
  have termMem : M.mem term T :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hTerms).output_mem_of_pairMember termRow
  have firstGap := history.firstGaps historyIndex oldHull b hHull hGap
  have toDef (x : M.Domain) (hxHull : M.mem x oldHull) (hxb : M.mem x b) : M.mem x D :=
    (hD x).mpr ⟨hΩ.transitive b firstGap.1 x hxb,
      js_gap_old_hull_below_mem_def_l V hΩ history hHull hGap hxHull hxb⟩
  have noDisagreement
      (first second : Js_robust_typical_canonical_description_data_d V
        ω source X R u C S T₀ D₀ K T term archive sourceModel.1)
      (wFirst wSecond : M.Domain)
      (paramsFirst : ∀ i x, Rd_entry_d i x first.d → M.mem x oldHull)
      (paramsSecond : ∀ i x, Rd_entry_d i x second.d → M.mem x oldHull)
      (firstColour : Js_robust_original_def_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
        ω D T K terms params base first.stage colour)
      (secondColour : Js_robust_original_def_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
        ω D T K terms params base second.stage colour)
      (firstAssignment : Rd_entry_d first.stage wFirst params)
      (secondAssignment : Rd_entry_d second.stage wSecond params)
      (firstFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) wFirst) (secondFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) wSecond)
      (firstRow : Rd_entry_d n first.d wFirst) (secondRow : Rd_entry_d n second.d wSecond)
      (dis : Js_robust_disagreement_d V ω T K term first.d second.d b θ earlier.alpha) :
      False := by
    obtain_dep ⟨θ', μ', hθ'Hull, hμ'Hull, dis'⟩ :=
      js_robust_typical_disagreement_reflect_from_matrices_l V hω sourceModel skolem
        first.matrix second.matrix termMem tv hHullX hbX first.nω first.params paramsFirst
        (fun j => paramsSecond _ _ (second.matrix.paramRow j)) firstGap.2.1
        (hbX earlier.alpha alphaBelow) dis
    have hθ'D := toDef θ' hθ'Hull dis'.1
    have hμ'D := toDef μ' hμ'Hull dis'.2.1
    obtain ⟨p, hp⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total θ' μ'
    obtain ⟨code, hCode⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total n p
    have positive := (js_robust_typical_def_colour_original_row_read_l V
      hTerms hParams hPair hBase firstColour hθ'D hμ'D hp hCode termRow
      firstAssignment firstFunction firstRow).mpr dis'.2.2.1
    have secondValue := (js_robust_typical_def_colour_original_row_read_l V
      hTerms hParams hPair hBase secondColour hθ'D hμ'D hp hCode termRow
      secondAssignment secondFunction secondRow).mp positive
    exact dis'.2.2.2 secondValue
  have readEval (description : Js_robust_typical_canonical_description_data_d V
      ω source X R u C S T₀ D₀ K T term archive sourceModel.1) :
      M.mem θ (description.sigmaMap description.sigmaArgument) ↔
        Js_gap_term_value_d V ω T K term description.alpha description.d θ := by
    rw [← description.sigmaImageEq]
    exact js_robust_typical_canonical_description_eval_l V description (hbX θ hθb)
  have readEarlier := readEval earlier
  have readLater : M.mem θ (later.sigmaMap later.sigmaArgument) ↔
      Js_gap_term_value_d V ω T K term earlier.alpha later.d θ := by
    simpa only [sameAlpha] using readEval later
  constructor
  · intro hEarlier
    exact Classical.byContradiction fun hLater =>
      noDisagreement earlier later wξ wν paramsEarlier paramsLater hColourξ hColourν
        earlierAssignment laterAssignment earlierFunction laterFunction earlierRow laterRow
        ⟨hθb, alphaBelow, readEarlier.mp hEarlier, fun h => hLater (readLater.mpr h)⟩
  · intro hLater
    exact Classical.byContradiction fun hEarlier =>
      noDisagreement later earlier wν wξ paramsLater paramsEarlier hColourν hColourξ
        laterAssignment earlierAssignment laterFunction earlierFunction laterRow earlierRow
        ⟨hθb, alphaBelow, readLater.mp hLater, fun h => hEarlier (readEarlier.mpr h)⟩

/-- One S3 stage, retaining its history rows, actual collapse and finite
parameter assignment at the chosen operation. -/
structure Js_robust_typical_def_colour_original_stage_d
    (Ω ω source X R u C S T₀ D₀ K T term archive G H B params n stage : M.Domain)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) : Type u where
  successor : M.Domain
  b : M.Domain
  seed : M.Domain
  hull : M.Domain
  collapse : Js_robust_typical_actual_collapse_successor_bound_d V
    Ω ω source X R u C S T₀ D₀ K T term archive stage successor b sourceModel
  seedRow : Rd_entry_d successor seed G
  hullRow : Rd_entry_d successor hull H
  gapRow : Rd_entry_d successor b B
  tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C hull
  alphaBelow : M.mem collapse.description.alpha stage
  lowBelowSigma : M.MemberSubset collapse.description.low (collapse.description.sigmaMap stage)
  paramsInSeed : ∀ i x, Rd_entry_d i x collapse.description.d → M.mem x seed
  assignment : M.Domain
  assignmentRow : Rd_entry_d stage assignment params
  assignmentFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) assignment
  parameterRow : Rd_entry_d n collapse.description.d assignment

/-- Select stages after the produced Def-colour thinning. The earlier low
coordinates lie below the later critical point, so the later collapse
reflects the comparison to membership in its original argument. -/
theoremₛ js_robust_typical_actual_low_agreement_of_original_def_colours_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B
      source R u C S T₀ D₀ term archive S₃ params parameterPool terms n alpha pattern : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (ωΩ : M.mem ω Ω)
    (hτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωτ : M.mem ω τ)
    (hS₃ : Oc_stationary_d Ω S₃) (hΩX : M.MemberSubset Ω X)
    (defOrderBound : ∀ D relation β,
      (∀ x, M.mem x D ↔ M.mem x Ω ∧ M.mem x Q) →
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y relation ↔ M.mem x D ∧ M.mem y D ∧ M.mem x y) →
      M.IsWellOrderType (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) relation D β → M.mem β τ)
    (smallPowers : ∀ α, M.mem α τ → ∃ κ, M.mem κ Ω ∧
      ∀ power, M.IsPowerSetOf power α → M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ power)
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (stages : ∀ stage, M.mem stage S₃ →
      Js_robust_typical_def_colour_original_stage_d V
        Ω ω source X R u C S T₀ D₀ K T term archive G H B params n stage sourceModel.1)
    (stageAlpha : ∀ stage hstage, (stages stage hstage).collapse.description.alpha = alpha)
    (stagePattern : ∀ stage hstage index θ,
      Rd_entry_d index θ (stages stage hstage).collapse.description.lowEnum →
      (M.mem θ ((stages stage hstage).collapse.description.sigmaMap
        (stages stage hstage).collapse.description.sigmaArgument) ↔ M.mem index pattern))
    (seedNested : ∀ ξ ν hξ hν, M.mem ξ ν →
      M.MemberSubset (stages ν hν).seed (stages ξ hξ).seed)
    (hTerms : Fn0_d ω T terms) (hParams : Fn0_d S₃ parameterPool params)
    (termRow : Rd_entry_d n term terms) :
    ∃ (ξ ν : M.Domain) (hξ : M.mem ξ S₃) (hν : M.mem ν S₃),
      M.mem ξ ν ∧ M.mem ((stages ξ hξ).collapse.description.sigmaMap ξ) ν ∧
      ∀ index θξ θν,
        Rd_entry_d index θξ (stages ξ hξ).collapse.description.lowEnum →
        Rd_entry_d index θν (stages ν hν).collapse.description.lowEnum →
        (M.mem θν ((stages ν hν).collapse.description.sigmaMap
          (stages ν hν).collapse.description.sigmaArgument) ↔
         M.mem θξ (stages ν hν).collapse.description.sigmaArgument) := by
  obtain_dep ⟨D, pairSpace, base, _, colours, _, S₄, colour, hD, hPair, hBase,
    _, _, _, _, readColours, hS₄, hS₄S₃, _, hConstant⟩ :=
    js_robust_typical_stationary_def_colour_of_original_rows_l V
      (Q := Q) (T := T) (K := K) (terms := terms) (params := params)
      hω hΩ ωΩ hτ ωτ hS₃ defOrderBound smallPowers
  obtain_dep ⟨ξ, hξ, _⟩ := hS₄.2 Ω (oc_self_club_l hΩ.isLimitOrdinal)
  have hξS₃ := hS₄S₃ ξ hξ
  let earlier := stages ξ hξS₃
  have gapBound := js_robust_typical_actual_collapse_successor_bound_l V earlier.collapse
  have hσΩ : M.mem (earlier.collapse.description.sigmaMap ξ) Ω := by
    rcases gapBound with heq | hlt
    · exact heq.symm ▸ earlier.collapse.bΩ
    · exact hΩ.isCardinal.1.transitive earlier.b earlier.collapse.bΩ _ hlt
  obtain_dep ⟨ν, hν, hξν, hσν⟩ :=
    js_robust_stationary_above_pair_l V hΩ hS₄ (hS₄.1 ξ hξ) hσΩ
  have hνS₃ := hS₄S₃ ν hν
  let later := stages ν hνS₃
  have oldHull := history.oldHulls earlier.successor earlier.seed earlier.hull
    earlier.seedRow earlier.hullRow
  have bX : M.MemberSubset earlier.b X :=
    fun x hx => hΩX x (hΩ.isCardinal.1.transitive earlier.b earlier.collapse.bΩ x hx)
  have earlierAlphaB : M.mem earlier.collapse.description.alpha earlier.b :=
    earlier.collapse.bOrdinal.transitive ξ earlier.collapse.stageBelowB _ earlier.alphaBelow
  have earlierLowB : M.MemberSubset earlier.collapse.description.low earlier.b := by
    intro x hx
    have hxSigma := earlier.lowBelowSigma x hx
    rcases gapBound with heq | hlt
    · exact heq ▸ hxSigma
    · exact earlier.collapse.bOrdinal.transitive _ hlt x hxSigma
  have earlierColour : Js_robust_original_def_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω D T K terms params base
      earlier.collapse.description.stage colour := by
    rw [earlier.collapse.stageEq]
    exact ((readColours ξ colour).mp (hConstant ξ hξ)).2
  have laterColour : Js_robust_original_def_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω D T K terms params base
      later.collapse.description.stage colour := by
    rw [later.collapse.stageEq]
    exact ((readColours ν colour).mp (hConstant ν hν)).2
  have earlierAssignment : Rd_entry_d earlier.collapse.description.stage
      earlier.assignment params := by
    rw [earlier.collapse.stageEq]
    exact earlier.assignmentRow
  have laterAssignment : Rd_entry_d later.collapse.description.stage
      later.assignment params := by
    rw [later.collapse.stageEq]
    exact later.assignmentRow
  have agreement := js_robust_typical_def_colour_agreement_below_gap_l V
    hω hΩ.isCardinal.1 history earlier.hullRow earlier.gapRow hD
    sourceModel skolem earlier.tv oldHull.2.1 bX
    earlier.collapse.description later.collapse.description
    ((stageAlpha ξ hξS₃).trans (stageAlpha ν hνS₃).symm) earlierAlphaB
    (fun i x row => oldHull.1 x (earlier.paramsInSeed i x row))
    (fun i x row => oldHull.1 x (seedNested ξ ν hξS₃ hνS₃ hξν x
      (later.paramsInSeed i x row)))
    hTerms hParams hPair hBase earlierColour laterColour termRow
    earlierAssignment laterAssignment earlier.assignmentFunction later.assignmentFunction
    earlier.parameterRow later.parameterRow
  refine ⟨ξ, ν, hξS₃, hνS₃, hξν, hσν, ?_⟩
  intro index θξ θν hθξ hθν
  have hθξLow :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) earlier.collapse.description.lowEnumFn).output_mem_of_pairMember hθξ
  have hθξBelow := earlierLowB θξ hθξLow
  have hθξν : M.mem θξ ν :=
    later.collapse.stageOrdinal.transitive _ hσν θξ (earlier.lowBelowSigma θξ hθξLow)
  have readLater : M.mem θξ (later.collapse.description.sigmaMap
      later.collapse.description.sigmaArgument) ↔
      M.mem θξ later.collapse.description.sigmaArgument := by
    simpa only [later.collapse.fixesBelow θξ hθξν] using
      later.collapse.reflectsMem θξ later.collapse.description.sigmaArgument
  have hPairedPattern := (stagePattern ν hνS₃ index θν hθν).trans
    (stagePattern ξ hξS₃ index θξ hθξ).symm
  exact hPairedPattern.trans ((agreement θξ hθξBelow).trans readLater)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
