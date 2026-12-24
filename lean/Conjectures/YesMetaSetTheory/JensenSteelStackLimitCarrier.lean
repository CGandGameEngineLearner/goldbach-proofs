import Conjectures.YesMetaSetTheory.JensenSteelStackSequenceComparisonAndUnion
import Conjectures.YesMetaSetTheory.JensenSteelStackLimitCarrier.StackLimitCarrier

theorem Conjectures.YesMetaSetTheory.JensenSteelStackLimitCarrier :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let quad := YesMetaZFC.SetTheory.InnerModel.Rd_quad_d (M := M)
  let triple := YesMetaZFC.SetTheory.InnerModel.Rd_triple_d (M := M)
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let isLayer := YesMetaZFC.SetTheory.InnerModel.Ra_level_d (M := M)
  let trace := YesMetaZFC.SetTheory.InnerModel.Ra_cut_d (M := M)
  let rowBelow := YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_index_below_d (M := M)
  let passiveCut := YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d (M := M)
  let topRows := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_stack_top_rows_d (M := M)
  let compared := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_stack_sequence_comparison_d (M := M)
  ∀ {C : M.Domain}
    (seed : ∃ r X η P A, M.mem r C ∧ quad r X η P A)
    (ordinal : ∀ {r X η P A}, M.mem r C → quad r X η P A → M.IsOrdinal η)
    (layers : ∀ {r X η P A}, M.mem r C → quad r X η P A →
      isLayer P X ∧ height η X)
    (higher : ∀ {r X η P A}, M.mem r C → quad r X η P A →
      ∃ s Y ζ Q B, M.mem s C ∧ quad s Y ζ Q B ∧ M.mem η ζ)
    (comparable : ∀ {r s X η P A Y ζ Q B}, M.mem r C → M.mem s C →
      quad r X η P A → quad s Y ζ Q B → compared X η P A Y ζ Q B),
    ∃ E U b δ T, M.IsLimitOrdinal b ∧ M.IsLimitOrdinal δ ∧
      level E b U ∧ height δ U ∧ trace E U T ∧ level T b U ∧
      (∀ x, M.mem x U ↔ ∃ r X η P A, M.mem r C ∧ quad r X η P A ∧ M.mem x X) ∧
      (∀ p, M.mem p E ↔ ∃ r X η P A, M.mem r C ∧ quad r X η P A ∧ M.mem p P) ∧
      (∀ p, M.mem p E → rowBelow p δ) ∧
      (∀ p κ F, triple p δ κ F → ¬ M.mem p E) ∧
      (∀ {r X η P A}, M.mem r C → quad r X η P A →
        M.mem X U ∧ M.mem η δ ∧ passiveCut E η P ∧ topRows E η A ∧
        ∃ a B, M.mem a b ∧ level E a X ∧ trace E X B ∧ trace P X B) ∧
      ∀ γ, M.mem γ δ →
        ∃ r X η P A, M.mem r C ∧ quad r X η P A ∧ M.mem γ η ∧
          ∀ i κ F p, triple p i κ F → (i = γ ∨ M.mem i γ) →
            (M.mem p E ↔ M.mem p P) := by
  intro M Z
  dsimp only
  intro C seed ordinal layers higher comparable
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_limit_carrier_l Z seed ordinal layers higher comparable
