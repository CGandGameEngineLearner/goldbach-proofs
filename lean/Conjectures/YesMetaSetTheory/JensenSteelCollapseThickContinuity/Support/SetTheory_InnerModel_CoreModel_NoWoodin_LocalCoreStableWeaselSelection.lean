import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender.PhalanxOverflowStability
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxSuccessorCofinality
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxTablesPrefix
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreRootStability.LocalCoreRootStability
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step


/-! # Stable collapsing weasel selection: the sequence-transport step

This leaf does not assert that a collapsing weasel is stable.  It proves the
critical-point exclusion used by Jensen–Steel 4.2(c) after an actual order-zero
ultrapower has been produced and its `Ω`-truncated sequence has been identified
with the pointwise image of the original sequence.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}
variable (Z : M.Models ZF)

include Z in
theoremₛ Js_internal_cofinality_d.unique_l {X first second target : M.Domain}
    (left : Js_internal_cofinality_d X first target)
    (right : Js_internal_cofinality_d X second target) : first = second := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) left.ordinal right.ordinal with eq | lt | gt
  · exact eq
  · obtain_dep ⟨graph, graphMem, graphMap⟩ := left.cofinal
    exact (right.least first graph lt graphMem graphMap).elim
  · obtain_dep ⟨graph, graphMem, graphMap⟩ := right.cofinal
    exact (left.least second graph gt graphMem graphMap).elim

/-- A genuine critical point is strictly moved by the actual elementary map. -/
theoremₛ Wd_crit_d.lt_l {ω c d X R Y S j κ κ' : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ κ') :
    M.mem κ κ' := by
  have subset := map.ordinal_le_l Z hω trX trY sourceCode targetCode
    crit.image crit.ordinal
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) crit.ordinal crit.ordinal_image with eq | lt | gt
  · exact (crit.moved eq).elim
  · exact lt
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ' (subset κ' gt)).elim

/-- The image of an ordinal-tagged row cannot have a tag equal to the critical point. -/
theoremₛ js_order_zero_triple_image_excludes_critical_l
    {ω c d X R Y S j κ κ' row row' ν ν' ρ G G' : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ κ')
    (hrowX : M.mem row X)
    (rowImage : Rd_entry_d row row' j)
    (sourceTag : Rd_triple_d row ν ρ G) (ordTag : M.IsOrdinal ρ)
    (targetTag : Rd_triple_d row' ν' κ G') : False := by
  obtain_dep ⟨nested, inner, outer⟩ := sourceTag
  obtain ⟨hνX, hNestedX⟩ := outer.mem_l M trX hrowX
  obtain ⟨hρX, hGX⟩ := inner.mem_l M trX hNestedX
  obtain_dep ⟨νImage, _, νImageEdge⟩ := map.1.1.2.2 ν hνX
  obtain_dep ⟨GImage, _, GImageEdge⟩ := map.1.1.2.2 G hGX
  obtain_dep ⟨ρImage, _, ρImageEdge⟩ := map.1.1.2.2 ρ hρX
  obtain_dep ⟨nestedImage, _, nestedEdge⟩ := map.1.1.2.2 nested hNestedX
  have outerImage := (map.kpair_l Z hω trX trY sourceCode targetCode
    rowImage νImageEdge nestedEdge).mp outer
  have innerImage := (map.kpair_l Z hω trX trY sourceCode targetCode
    nestedEdge ρImageEdge GImageEdge).mp inner
  obtain_dep ⟨v, hv, hrv⟩ := targetTag
  obtain ⟨_, huv⟩ := kpair_injective_l M outerImage hrv
  subst v
  have same := (kpair_injective_l M innerImage hv).1
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ordTag crit.ordinal with eq | below | above
  · subst ρ
    exact crit.moved (same.symm.trans (map.1.1.1.2 κ ρImage κ' ρImageEdge crit.image))
  · have fixed := crit.fixed ρ below
    exact KP.mem_irrefl_d (ZF.modelsKP Z) κ
      ((map.1.1.1.2 ρ ρImage ρ ρImageEdge fixed).symm.trans same ▸ below)
  · have gt := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω sourceCode targetCode map crit.image ρImageEdge).mp above
    have lt := Wd_crit_d.lt_l Z hω trX trY sourceCode targetCode map crit
    exact KP.mem_irrefl_d (ZF.modelsKP Z) κ' (crit.ordinal_image.transitive κ lt κ' (same ▸ gt))

/-- Pointwise image coverage of the truncated sequence excludes a total
extender at the critical point.  This is the substantive transport step needed
before the actual stabilization producer can invoke 4.2(c). -/
theoremₛ js_local_core_order_zero_sequence_excludes_total_l
    {ω c d X R Y S A₀ A κ κ' L F j : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ κ')
    (hA₀X : ∀ row, M.mem row A₀ → M.mem row X)
    (rowCover : ∀ row', M.mem row' A →
      ∃ row, M.mem row A₀ ∧ Rd_entry_d row row' j)
    (sourceRowsTagged : ∀ row, M.mem row A₀ →
      ∃ ν ρ G, Rd_triple_d row ν ρ G ∧ M.IsOrdinal ρ) :
    ¬ Js_phalanx_sequence_total_d ω Y A κ := by
  have trY := actual.transitive_l Z targetCode.1
  have map := actual.elementary_l Z sourceCode.1 targetCode.1
  rintro ⟨ν', row', ℓ', F', hrow', targetTag, _⟩
  obtain_dep ⟨row, hrow, rowImage⟩ := rowCover row' hrow'
  obtain_dep ⟨ν, ρ, G, sourceTag, ordTag⟩ := sourceRowsTagged row hrow
  exact js_order_zero_triple_image_excludes_critical_l Z hω trX trY
    sourceCode targetCode map crit (hA₀X row hrow)
    rowImage sourceTag ordTag targetTag

/-- Package the transported exclusion as the exact 4.2(c) predicate.  Root and
sequence uniqueness are read from the actual tables; largest-cardinal and
internal-cofinality uniqueness identify the two remaining coordinates. -/
theoremₛ js_local_core_order_zero_sequence_stable_at_l
    {ω Ω a α T Q G E Applied Degrees N L D Seq i c d X R Y S A₀ A K' γ κ κ' F j : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degrees N L D)
    (sequences : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Seq)
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X)
    (targetSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K' Y S)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ κ')
    (iRow : Rd_entry_d i d Q) (code : KPair_d M d Y S)
    (seqRow : Rd_entry_d i A Seq)
    (largest : Js_phalanx_largest_cardinal_d Z Y γ)
    (inside : Js_internal_cofinality_d Y κ γ)
    (hA₀X : ∀ row, M.mem row A₀ → M.mem row X)
    (rowCover : ∀ row', M.mem row' A →
      ∃ row, M.mem row A₀ ∧ Rd_entry_d row row' j)
    (sourceRowsTagged : ∀ row, M.mem row A₀ →
      ∃ ν ρ G, Rd_triple_d row ν ρ G ∧ M.IsOrdinal ρ) :
    Js_phalanx_sequence_stable_at_d Z ω Ω Q Seq i := by
  have excluded := js_local_core_order_zero_sequence_excludes_total_l Z hω trX
    sourceCode targetCode actual crit hA₀X rowCover sourceRowsTagged
  intro c' X' R' A' γ' θ iRow' code' seqRow' _ largest' inside'
  have cd : c' = d := tree.models.2 i c' d iRow' iRow
  subst c'
  obtain_dep ⟨rfl, rfl⟩ := kpair_injective_l M code' code
  have Aeq : A' = A := sequences.2 i A' A seqRow' seqRow
  subst A'
  have γeq : γ' = γ :=
    (Js_phalanx_largest_cardinal_d.unique_l Z targetSource largest largest').symm
  subst γ'
  have θeq : θ = κ := Js_internal_cofinality_d.unique_l Z inside' inside
  subst θ
  exact excluded

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
