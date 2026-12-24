import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxPrefixStabilityMeasure
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreRootStability.LocalCoreRootStability

theorem Conjectures.YesMetaSetTheory.JensenSteelLocalCoreRootStability :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let pair := YesMetaZFC.SetTheory.KPair_d M
  let tables := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let largest := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_largest_cardinal_d Z
  let cofinality := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d (M := M)
  let internalSuccessor := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z
  let measureOn := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_normal_measure_d (M := M)
  ∀ {ω Ω K μ τ α W R P S w p zero one β T Q G E A Degrees N L D : M.Domain}
    (tree : tables one β T Q G E A Degrees N L D)
    (empty : ∀ i, ¬ M.mem i zero) (nextRoot : M.SuccessorOf one zero)
    (wRow : entry zero w Q) (pRow : entry one p Q)
    (wCode : pair w W R) (pCode : pair p P S)
    (exchange : entry zero α L) (ατ : α = τ ∨ M.mem α τ)
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ω K W R)
    (largestW : largest W μ) (ambient : M.IsCofinality I τ μ)
    (heightW : height Ω W) (cardΩ : M.IsCardinal I Ω)
    (pTrans : M.TransitiveSet P) (smallP : ∃ ν, M.mem ν Ω ∧ M.CardinalLessOrEqual I P ν),
    (∀ i c X R, (M.mem i one ∨ i = one) → entry i c Q → pair c X R → ¬ M.mem Ω X) ∧
    (∀ {i j b d X R Y S γ κ δ cut U}, M.mem i j → (j = one ∨ M.mem j one) →
      entry i b Q → entry j d Q → pair b X R → pair d Y S →
      height Ω X → largest X γ → cofinality X κ γ → internalSuccessor X κ δ →
      entry i cut L → (δ = cut ∨ M.mem δ cut) → ¬ measureOn Y κ U) := by
  intro M Z
  dsimp only
  intro ω Ω K μ τ α W R P S w p zero one β T Q G E A Degrees N L D
  intro tree empty nextRoot wRow pRow wCode pCode exchange ατ source largestW ambient heightW cardΩ pTrans smallP
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_local_core_phalanx_root_inputs_l Z
    tree empty nextRoot wRow pRow wCode pCode exchange ατ source largestW ambient heightW cardΩ pTrans smallP
