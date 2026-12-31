import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreStablePhalanxAppend
import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackSourceAmbientCofinality
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackSourceInternalCofinality


/-! # Lemma 6.1: cofinality of the largest cardinal in the actual source

The ambient cofinality sequence makes the largest cardinal a limit ordinal in
the actual source.  The source's shortest internal cofinal graph therefore
supplies `η` without assuming it in advance.  Its domain has the same ambient
cofinality as the target, and the internal graph gives the ambient lower bound
`τ ≤ η`.  The final consumer removes the explicit internal-cofinality premise
from the actual two-root stability check. Its shortest graph pins down
the cofinality domain of any other representation on the same source.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Two shortest cofinal graphs in the same source have the same domain. -/
private theoremₛ js_local_core_same_source_shortest_domain_l
    (Z : M.Models ZF)
    {W μ η κ : M.Domain}
    (first : Js_internal_cofinality_d W η μ)
    (second : Js_internal_cofinality_d W κ μ) : η = κ := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) first.ordinal second.ordinal with eq | lt | gt
  · exact eq
  · obtain_dep ⟨f, fW, cofinal⟩ := first.cofinal
    exact (second.least η f lt fW cofinal).elim
  · obtain_dep ⟨f, fW, cofinal⟩ := second.cofinal
    exact (first.least κ f gt fW cofinal).elim

/-- Construct the cofinality of the largest cardinal in the actual source and
relate its domain to the ambient cofinality.  The ambient sequence is used to
obtain the source limit; no bound `τ ≤ η` is assumed. -/
theoremₛ js_local_core_source_largest_cofinality_l
    {ω K W R μ τ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K W R)
    (largest : Js_phalanx_largest_cardinal_d Z W μ)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ) :
    ∃ η, Js_internal_cofinality_d W η μ ∧
      M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η ∧ (τ = η ∨ M.mem τ η) ∧
      ∀ κ, Js_internal_cofinality_d W κ μ → κ = η := by
  obtain_dep ⟨c, model⟩ := source.code
  obtain ⟨_, sequence⟩ := ambient.hasCofinalSequence
  have limit : M.IsLimitOrdinal μ := sequence.isLimitOrdinal
  obtain ⟨η, inside⟩ := js_source_internal_cofinality_l Z source.omega
    source.transitive model source.theory largest.2.1 limit
  have ambientη := js_source_shortest_domain_has_ambient_cofinality_l Z
    source.omega source.transitive model source.theory largest.2.1 inside ambient
  exact ⟨η, inside, ambientη, inside.ambient_lower_l Z ambient,
    fun _ other => js_local_core_same_source_shortest_domain_l Z other inside⟩

/-- The actual two-root stability checker, with its internal-cofinality premise
discharged from the source, largest cardinal, and ambient cofinality data. -/
theoremₛ js_local_core_largest_cardinal_append_stability_l
    {ω Ω K μ τ α W R P S w p zero one β T Q G E Applied Degrees N L D : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E Applied Degrees N L D)
    (empty : ∀ i, ¬ M.mem i zero) (nextRoot : M.SuccessorOf one zero)
    (wRow : Rd_entry_d zero w Q) (pRow : Rd_entry_d one p Q)
    (wCode : KPair_d M w W R) (pCode : KPair_d M p P S)
    (exchange : Rd_entry_d zero α L) (ατ : α = τ ∨ M.mem α τ)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K W R)
    (largest : Js_phalanx_largest_cardinal_d Z W μ)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ)
    (height : Ra_height_d Ω W) (cardΩ : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω)
    (pTrans : M.TransitiveSet P)
    (smallP : ∃ ν, M.mem ν Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) P ν) :
    Js_local_core_two_root_append_stability_d Z Ω one β T Q G E Applied Degrees N L D
      zero W μ τ := by
  obtain ⟨η, inside, _, _, shortest⟩ :=
    js_local_core_source_largest_cofinality_l Z source largest ambient
  have rootInputs := js_local_core_phalanx_root_inputs_l Z tree empty nextRoot wRow pRow
    wCode pCode exchange ατ source largest ambient height cardΩ pTrans smallP
  refine ⟨rootInputs.1, ?_⟩
  intro _j _d _Y _S κ δ cut _U _zeroJ _row _code cf next _cutRow cutτ bound _measure
  have κη := shortest κ cf
  subst κ
  exact js_local_core_comparison_cut_successor_excluded_l Z inside ambient next cutτ bound

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
