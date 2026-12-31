import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreWeaselFirstArrow.LocalCoreComparisonBranch
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.LocalCoreCollapsingWeaselCofinality
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreRootStability.LocalCoreRootStability

/-! # The comparison-cut obstruction to instability in the local two-root phalanx

This module proves the part of Jensen–Steel Lemma 6.1 which uses the largest
cardinal of the collapsing weasel `W`.  The ambient cofinality `τ` bounds the
comparison cut, while the represented internal cofinality is retained
exactly.  Consequently the internal successor of that cofinality cannot be
at or below the cut.  The result is stated for every later row of the actual
two-root table, so it also applies to the first row produced on the weasel
branch by `js_local_core_weasel_first_arrow_l`.

This is not the full comparison theorem.  In particular, termination,
successful coiteration, and the argument that the terminal root is the
`M`-side root remain obligations of the full comparison.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The ambient comparison cut is also below the represented internal
cofinality of the largest cardinal.  No equality between the two
cofinalities is assumed. -/
theoremₛ js_local_core_comparison_cut_below_internal_cf_l
    {W η μ τ cut : M.Domain}
    (inside : Js_internal_cofinality_d W η μ)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ)
    (cutτ : cut = τ ∨ M.mem cut τ) :
    cut = η ∨ M.mem cut η := by
  have τη := inside.ambient_lower_l Z ambient
  rcases cutτ with rfl | cutτ
  · exact τη
  · rcases τη with rfl | τη
    · exact Or.inr cutτ
    · exact Or.inr (inside.ordinal.transitive τ τη cut cutτ)

/-- The successor of the represented cofinality is strictly above every
comparison cut bounded by `τ`.  This is the cutoff form of the instability
clause used in Lemma 6.1. -/
theoremₛ js_local_core_comparison_cut_successor_excluded_l
    {W η μ τ cut δ : M.Domain}
    (inside : Js_internal_cofinality_d W η μ)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ)
    (next : Js_internal_cardinal_successor_d Z W η δ)
    (cutτ : cut = τ ∨ M.mem cut τ) :
    ¬ (δ = cut ∨ M.mem δ cut) := by
  have cutη := js_local_core_comparison_cut_below_internal_cf_l Z inside ambient cutτ
  have oη := inside.ordinal
  have oCut : M.IsOrdinal cut := cutη.elim (fun eq => eq.symm ▸ oη) oη.mem
  intro δcut
  obtain_dep ⟨_, _, _, _, card⟩ := next
  have ηδ : M.mem η δ := card.2.1
  have ηcut : M.mem η cut := δcut.elim (fun eq => eq ▸ ηδ)
    (oCut.transitive δ · η ηδ)
  rcases cutη with eq | cutη
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) η (eq ▸ ηcut)
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) η (oη.transitive cut cutη η ηcut)

/-- The cutoff-stability fields obtained from the actual two-root table.
The second field is quantified over all later actual rows, not merely over
the two original roots.  It is the precise clause-(2) obstruction needed
when a comparison appends a row. -/
structure Js_local_core_two_root_append_stability_d
    (Z : M.Models ZF) (Ω one β T Q G E Applied Degrees N L D zero W μ τ : M.Domain) : Prop where
  rootsHeight : ∀ i c X R, (M.mem i one ∨ i = one) → Rd_entry_d i c Q →
    KPair_d M c X R → ¬ M.mem Ω X
  laterMeasureExcluded : ∀ {j d Y S κ δ cut U},
    M.mem zero j → Rd_entry_d j d Q → KPair_d M d Y S →
    Js_internal_cofinality_d W κ μ →
    Js_internal_cardinal_successor_d Z W κ δ →
    Rd_entry_d zero cut L → (cut = τ ∨ M.mem cut τ) →
    (δ = cut ∨ M.mem δ cut) →
    Js_phalanx_normal_measure_d Y κ U → False

/-- Produce the two-root cutoff-stability fields from the actual collapsing
weasel data.  The desired stability field is an output; it is not among the
hypotheses. -/
theoremₛ js_local_core_two_root_append_stability_l
    {ω Ω K μ τ η α W R P S w p zero one β T Q G E Applied Degrees N L D : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E Applied Degrees N L D)
    (empty : ∀ i, ¬ M.mem i zero) (nextRoot : M.SuccessorOf one zero)
    (wRow : Rd_entry_d zero w Q) (pRow : Rd_entry_d one p Q)
    (wCode : KPair_d M w W R) (pCode : KPair_d M p P S)
    (exchange : Rd_entry_d zero α L) (ατ : α = τ ∨ M.mem α τ)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K W R)
    (largest : Js_phalanx_largest_cardinal_d Z W μ)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ)
    (inside : Js_internal_cofinality_d W η μ)
    (height : Ra_height_d Ω W) (cardΩ : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω)
    (pTrans : M.TransitiveSet P)
    (smallP : ∃ ν, M.mem ν Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) P ν) :
    Js_local_core_two_root_append_stability_d Z Ω one β T Q G E Applied Degrees N L D zero W μ τ := by
  have rootInputs := js_local_core_phalanx_root_inputs_l Z tree empty nextRoot wRow pRow
    wCode pCode exchange ατ source largest ambient height cardΩ pTrans smallP
  refine ⟨rootInputs.1, ?_⟩
  intro _j _d _Y _S κ δ cut U _zeroJ _row _code cf next cutRow cutτ bound _measure
  exact (js_local_core_comparison_cut_successor_excluded_l Z cf ambient next cutτ) bound

/-- At an actual new exchange row, the same successor obstruction holds as
soon as the exact comparison bound for that row is supplied.  This theorem
keeps that bound explicit rather than inferring it from the old cut. -/
theoremₛ js_local_core_two_root_append_new_cut_excluded_l
    {ω Ω K μ τ η W R zero one β T Q G E Applied Degrees N L D s δ cut : M.Domain}
    (_tree : Js_phalanx_tables_d Z one β T Q G E Applied Degrees N L D)
    (_newIndex : M.mem zero s) (_newCut : Rd_entry_d s cut L)
    (inside : Js_internal_cofinality_d W η μ)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ)
    (next : Js_internal_cardinal_successor_d Z W η δ)
    (cutτ : cut = τ ∨ M.mem cut τ) :
    ¬ (δ = cut ∨ M.mem δ cut) := by
  exact js_local_core_comparison_cut_successor_excluded_l Z inside ambient next cutτ

/-- Consume the producer for an arbitrary actual later row.  No stability
hypothesis is supplied to this consumer. -/
theoremₛ js_local_core_two_root_append_new_row_measure_excluded_l
    {ω Ω K μ τ η α W R P S w p zero one β T Q G E Applied Degrees N L D
      i c X R' κ δ cut U : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E Applied Degrees N L D)
    (empty : ∀ i, ¬ M.mem i zero) (nextRoot : M.SuccessorOf one zero)
    (wRow : Rd_entry_d zero w Q) (pRow : Rd_entry_d one p Q)
    (wCode : KPair_d M w W R) (pCode : KPair_d M p P S)
    (exchange : Rd_entry_d zero α L) (ατ : α = τ ∨ M.mem α τ)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K W R)
    (largest : Js_phalanx_largest_cardinal_d Z W μ)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ)
    (inside : Js_internal_cofinality_d W η μ)
    (height : Ra_height_d Ω W) (cardΩ : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω)
    (pTrans : M.TransitiveSet P)
    (smallP : ∃ ν, M.mem ν Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) P ν)
    (newIndex : M.mem zero i) (newRow : Rd_entry_d i c Q)
    (newCode : KPair_d M c X R')
    (cf : Js_internal_cofinality_d W κ μ)
    (next : Js_internal_cardinal_successor_d Z W κ δ)
    (cutRow : Rd_entry_d zero cut L)
    (cutτ : cut = τ ∨ M.mem cut τ)
    (bound : δ = cut ∨ M.mem δ cut)
    (measure : Js_phalanx_normal_measure_d X κ U) : False := by
  have stable := js_local_core_two_root_append_stability_l Z tree empty nextRoot wRow pRow
    wCode pCode exchange ατ source largest ambient inside height cardΩ pTrans smallP
  exact stable.laterMeasureExcluded newIndex newRow newCode cf next cutRow cutτ bound measure

/-- Read the first appended row from the actual two-root table.  The row,
its model code, and its exchange row all come from the original tables;
the critical-point bound comes from `LocalCoreComparisonBranch`. -/
theoremₛ js_local_core_two_root_append_branch_row_l
    {ω zero one β T Q G E A Degrees N L D α t h : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (afterRoots : M.mem one t) (terminal : It_map_d G zero t h)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c) :
    ∃ s i p f g c X R newExchange,
      M.mem one s ∧ M.SuccessorOf s i ∧ It_pred_d T zero s ∧
      Rd_entry_d s t T ∧ Rd_entry_d i p E ∧
      It_map_d G zero s f ∧ It_map_d G s t g ∧
      (∀ κ ℓ F, It_payload_d p κ ℓ F → M.mem κ α) ∧
      Rd_entry_d s c Q ∧ KPair_d M c X R ∧ Rd_entry_d i newExchange L ∧
      M.mem zero s ∧
      ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z g → Rd_entry_d x z h := by
  obtain_dep ⟨s, i, p, f, g, oneS, successor, pred, st, move, hf, hg, payload, commute⟩ :=
    js_local_core_weasel_first_arrow_l Z tree maps empty second first exchange afterRoots terminal
  have sβ : M.mem s β := (tree.order.bound s t st).1
  have os := tree.order.ordinal.mem sβ
  have zeroOne : M.mem zero one := second.predecessor_mem
  have zeroS : M.mem zero s := os.transitive one oneS zero zeroOne
  obtain_dep ⟨c, row⟩ := (tree.model_domain s).mp sβ
  obtain_dep ⟨X, R, code, _⟩ := literal s c row
  obtain_dep ⟨newExchange, cut⟩ := (tree.lambda_domain i).mpr ⟨s, sβ, successor⟩
  exact ⟨s, i, p, f, g, c, X, R, newExchange, oneS, successor, pred, st, move, hf, hg,
    payload, row, code.1.1, cut, zeroS, commute⟩

/-- Actual consumer of both the stability producer and the first-arrow
producer.  It returns the first appended row and rules out the candidate
normal measure there using only the raw cardinal/cofinality data. -/
theoremₛ js_local_core_two_root_append_branch_measure_excluded_l
    {ω Ω K μ τ η α W R P S w p zero one β T Q G E Applied Degrees N L D
      t h κ δ cut U : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E Applied Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchangeNu : Rd_entry_d zero α N)
    (wRow : Rd_entry_d zero w Q) (pRow : Rd_entry_d one p Q)
    (wCode : KPair_d M w W R) (pCode : KPair_d M p P S)
    (exchange : Rd_entry_d zero α L) (ατ : α = τ ∨ M.mem α τ)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K W R)
    (largest : Js_phalanx_largest_cardinal_d Z W μ)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ)
    (inside : Js_internal_cofinality_d W η μ)
    (height : Ra_height_d Ω W) (cardΩ : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω)
    (pTrans : M.TransitiveSet P)
    (smallP : ∃ ν, M.mem ν Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) P ν)
    (afterRoots : M.mem one t) (terminal : It_map_d G zero t h)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (cf : Js_internal_cofinality_d W κ μ)
    (next : Js_internal_cardinal_successor_d Z W κ δ)
    (cutRow : Rd_entry_d zero cut L)
    (cutτ : cut = τ ∨ M.mem cut τ)
    (bound : δ = cut ∨ M.mem δ cut) :
    ∃ s i p f g c X R' newExchange,
      M.mem one s ∧ M.SuccessorOf s i ∧ It_pred_d T zero s ∧
      Rd_entry_d s t T ∧ Rd_entry_d i p E ∧
      It_map_d G zero s f ∧ It_map_d G s t g ∧
      (∀ κ ℓ F, It_payload_d p κ ℓ F → M.mem κ α) ∧
      Rd_entry_d s c Q ∧ KPair_d M c X R' ∧ Rd_entry_d i newExchange L ∧
      M.mem zero s ∧
      (∀ x y z, Rd_entry_d x y f → Rd_entry_d y z g → Rd_entry_d x z h) ∧
      ¬ Js_phalanx_normal_measure_d X κ U := by
  have stable := js_local_core_two_root_append_stability_l Z tree empty second wRow pRow
    wCode pCode exchange ατ source largest ambient inside height cardΩ pTrans smallP
  obtain_dep ⟨s, i, p, f, g, c, X, R', newExchange, oneS, successor, pred, st, move, hf, hg,
      payload, row, code, newCut, zeroS, commute⟩ :=
    js_local_core_two_root_append_branch_row_l Z tree maps empty second first exchangeNu
      afterRoots terminal literal
  refine ⟨s, i, p, f, g, c, X, R', newExchange, oneS, successor, pred, st, move, hf, hg,
    payload, row, code, newCut, zeroS, commute, ?_⟩
  intro measure
  exact stable.laterMeasureExcluded zeroS row code cf next cutRow cutτ bound measure

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
