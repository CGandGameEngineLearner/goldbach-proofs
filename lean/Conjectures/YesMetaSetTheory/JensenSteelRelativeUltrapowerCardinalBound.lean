import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedClosure
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import YesMetaZFC.Model.SetTheory.Source.Theory
import Conjectures.YesMetaSetTheory.JensenSteelRelativeUltrapowerCardinalBound.RelativeUltrapowerCofinality

theorem Conjectures.YesMetaSetTheory.JensenSteelRelativeUltrapowerCardinalBound :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω μ μ' K X R N V A B π κ κ' L slots F ν γ Γ c d Y S j σ Ω : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K X R) (sourceCode : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (targetCode : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S) (actual : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω μ L F c d j)
    (Ntrans : M.TransitiveSet N) (Vtrans : M.TransitiveSet V)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N A V B π) (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I N π κ κ')
    (πμ : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d μ μ' π) (supports : M.MemberSubset L μ')
    (slotV : M.MemberSubset slots V) (derived : YesMetaZFC.SetTheory.LargeCardinal.Es_family_d I π μ L slots F)
    (algebra : YesMetaZFC.SetTheory.Internal.Sc_algebra_d N) (rud : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d N)
    (oσ : M.IsOrdinal σ) (μσ : M.mem μ σ)
    (closedBelow : M.mem ν σ → YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ν N ∧ M.mem ν κ)
    (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_subset_d ω μ X N) (cf : M.IsCofinality I ν γ)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ L X F)
    (image : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d γ Γ j) (reg : M.IsRegularCardinal I Ω) (γΩ : M.mem γ Ω)
    (smallPools : ∀ b, M.mem b γ → ∃ χ G, M.mem χ Ω ∧ M.IsInfiniteCardinal I ω χ ∧
      M.CardinalLessOrEqual I L χ ∧ M.CardinalLessOrEqual I G χ ∧
      ∀ n D f, M.mem n ω → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d μ n D → M.mem f X →
        YesMetaZFC.SetTheory.InnerModel.Fn0_d D b f → M.mem f G),
    M.mem Γ Ω := by
  intro M Z
  dsimp only
  intro ω μ μ' K X R N V A B π κ κ' L slots F ν γ Γ c d Y S j σ Ω
  intro source sourceCode targetCode actual Ntrans Vtrans emb crit πμ supports slotV derived
  intro algebra rud oσ μσ closedBelow agree cf family image reg γΩ smallPools
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_relative_ultrapower_cardinal_bound_l Z source sourceCode targetCode actual Ntrans Vtrans emb crit
    πμ supports slotV derived algebra rud oσ μσ closedBelow agree cf family image reg γΩ smallPools
