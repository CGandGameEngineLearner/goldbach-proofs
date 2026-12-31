import Conjectures.YesMetaSetTheory.JensenSteelAmbientCofinalityOfShortestSourceDomain.Support.StackSourceAmbientCofinality

open YesMetaZFC
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.InnerModel.NoWoodin
open YesMetaZFC.SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.Internal

theorem Conjectures.YesMetaSetTheory.JensenSteelKWithoutMeasurableAmbientCoverWitness :
    ∀ {M : Structure} (Z : M.Models ZF),
    let I := kp_pair_l (ZF.modelsKP Z)
    ∀ {ω κ K L X R F c d Y S j κ' η Γ τ x : M.Domain},
      Ep_source_d I ω κ K X R →
      Smem_d I c X R →
      Smem_d I d Y S →
      Em_source_d ω κ L X F →
      It_ultra_d I ω κ L F c d j →
      Wd_crit_d I X j κ κ' →
      M.mem η X →
      M.IsLimitOrdinal η →
      Rd_entry_d η Γ j →
      M.IsCofinality I τ η →
      ¬ M.IsCofinality I τ κ →
      M.mem x Γ →
      ∃ b y, M.mem b η ∧ Rd_entry_d b y j ∧ M.mem x y := by
  intro M Z I
  intro ω κ K L X R F c d Y S j κ' η Γ τ x source mx my family actual crit hη limit image ambient forbidden xΓ
  exact js_source_ultrapower_continuous_of_ambient_cofinality_l Z source mx my family
    actual crit hη limit image ambient forbidden x xΓ
