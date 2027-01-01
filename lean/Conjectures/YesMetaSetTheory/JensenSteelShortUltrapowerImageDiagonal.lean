import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.CollapsingOrderZeroOmegaPrefixLargestCardinal
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.CollapsingOrderZeroOmegaPrefixTotalRow
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.CoverCriticalDownstairsMssEarlyRootRegistration
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.CoverLeastWitnessUpperActiveLocality
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.CoveringTerminalShortCutQueryClose
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.CoveringTerminalShortOrdinalRows
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.CoveringTerminalShortRepresentativeNumbering
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.CoveringTerminalShortSeedFactor
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.CoveringTerminalShortSingletonRows
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.CoveringTerminalShortSupportBound
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.LocalCoreInductiveWindowsFromOriginalStages
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.LocalCoreOldRootOppositeLeg
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.StackNonuniversalBirthStrategyRegistration
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.StackNonuniversalReflectedComparisonPrefix
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.ThickHullGapSharedCanonicalProgram
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.ThickRobustFiniteSupportMembershipTransfer
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.ThickRobustFiniteSupportOldHull
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.ThickRobustOriginalFiniteSupports
import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.ThickRobustStationaryFiniteSupportPattern

theorem Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal :
  ∀ {M : YesMetaZFC.SetTheory.Structure}
    (AM : YesMetaZFC.SetTheory.Structure.Models M YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l AM))
  ∀ {ω ν K X R μ Kμ Rμ δ κO KO O RO B F F₀ J O₀ U₀ A₀ p t V q P₀ Q₀ c d N S e
      i₀ j₀ H A G T D number C P qSquare repIndex ordinalRows powerν : YesMetaZFC.SetTheory.Structure.Domain M}
    (root : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ν K X R)
    (cover : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ Kμ X Rμ)
    (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κO KO O RO)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω ν B X F₀)
    (coherent : YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω ν B X F₀)
    (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω ν B X R F₀ J O₀ U₀ A₀ p t V)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d A₀ p t V q P₀ Q₀)
    (model : YesMetaZFC.SetTheory.Internal.Smdl_d I c P₀ Q₀)
    (target : YesMetaZFC.SetTheory.Internal.Smem_d I d N S)
    (collapse : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d P₀ N e)
    (trans : YesMetaZFC.SetTheory.Structure.TransitiveSet M N)
    (bij : YesMetaZFC.SetTheory.Structure.IsSetBijectionFromTo (ℳ := M) I e P₀ N)
    (constants : YesMetaZFC.SetTheory.LargeCardinal.Ep_constants_d X q i₀)
    (comp : YesMetaZFC.SetTheory.LargeCardinal.It_comp_d i₀ e j₀)
    (image : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ν δ j₀)
    (oμ : YesMetaZFC.SetTheory.Structure.IsOrdinal M μ)
    (hδμ : YesMetaZFC.SetTheory.Structure.mem M δ μ)
    (hωδ : YesMetaZFC.SetTheory.Structure.MemberSubset M ω δ)
    (hpower : YesMetaZFC.SetTheory.Structure.mem M powerν X)
    (power : YesMetaZFC.SetTheory.FilterZF.Source_d X ν powerν)
    (boundedPool : ∀ n E f,
      YesMetaZFC.SetTheory.Structure.mem M n ω →
      YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d ν n E → YesMetaZFC.SetTheory.Structure.mem M f X →
      YesMetaZFC.SetTheory.InnerModel.Fn0_d E powerν f → YesMetaZFC.SetTheory.Structure.mem M f G)
    (supports : YesMetaZFC.SetTheory.Fseq_space_d I ω B H)
    (restriction : YesMetaZFC.SetTheory.Structure.IsRestrictionOf (ℳ := M) I F₀ F H)
    (tests : YesMetaZFC.SetTheory.FilterZF.Source_d X K T)
    (product : YesMetaZFC.SetTheory.Structure.IsCartesianProduct (ℳ := M) I D H T)
    (index : YesMetaZFC.SetTheory.Structure.IsSetInjectionFromTo (ℳ := M) I number D μ)
    (decode : ∀ i,
      YesMetaZFC.SetTheory.Structure.mem M i C ↔ YesMetaZFC.SetTheory.Structure.mem M i μ ∧
      ∃ z row s U,
        YesMetaZFC.SetTheory.Structure.mem M z D ∧ YesMetaZFC.SetTheory.KPair_d M z row s ∧
        YesMetaZFC.SetTheory.Structure.mem M row H ∧ YesMetaZFC.SetTheory.Structure.mem M s T ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d row U F ∧ YesMetaZFC.SetTheory.Structure.mem M s U ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d z i number)
    (nodes : ∀ u,
      YesMetaZFC.SetTheory.Structure.mem M u A ↔
      ∃ a f n E,
        YesMetaZFC.SetTheory.Structure.mem M a J ∧ YesMetaZFC.SetTheory.Structure.mem M f G ∧
        YesMetaZFC.SetTheory.KPair_d M u a f ∧
        YesMetaZFC.SetTheory.Structure.mem M n ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d n B a ∧
        YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d ν n E ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d E powerν f)
    (repNumber : YesMetaZFC.SetTheory.Structure.IsSetInjectionFromTo (ℳ := M) I repIndex A δ)
    (ordinalFunction : YesMetaZFC.SetTheory.InnerModel.Fn0_d δ A ordinalRows)
    (ordinalValue : ∀ x w, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x w ordinalRows →
      ∃ b g, YesMetaZFC.SetTheory.KPair_d M w b g ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_value_d q e b g x)
    (hμO : YesMetaZFC.SetTheory.Structure.mem M μ O)
    (hνO : YesMetaZFC.SetTheory.Structure.mem M ν O)
    (hKO : YesMetaZFC.SetTheory.Structure.mem M K O)
    (hBO : YesMetaZFC.SetTheory.Structure.mem M B O)
    (hJO : YesMetaZFC.SetTheory.Structure.mem M J O)
    (hAO : YesMetaZFC.SetTheory.Structure.mem M A O)
    (hGO : YesMetaZFC.SetTheory.Structure.mem M G O)
    (hTO : YesMetaZFC.SetTheory.Structure.mem M T O)
    (hDO : YesMetaZFC.SetTheory.Structure.mem M D O)
    (hnumberO : YesMetaZFC.SetTheory.Structure.mem M number O)
    (hrepO : YesMetaZFC.SetTheory.Structure.mem M repIndex O)
    (hordinalO : YesMetaZFC.SetTheory.Structure.mem M ordinalRows O)
    (hPO : YesMetaZFC.SetTheory.Structure.mem M P O)
    (hqO : YesMetaZFC.SetTheory.Structure.mem M qSquare O)
    (hPX : YesMetaZFC.SetTheory.Structure.mem M P X)
    (hqX : YesMetaZFC.SetTheory.Structure.mem M qSquare X)
    (hCX : YesMetaZFC.SetTheory.Structure.mem M C X)
    (productP : YesMetaZFC.SetTheory.Structure.IsCartesianProduct (ℳ := M) I P μ μ)
    (squareNumber : YesMetaZFC.SetTheory.Structure.IsSetInjectionFromTo (ℳ := M) I qSquare P μ)
    (returnPower : ∀ U,
      YesMetaZFC.SetTheory.Structure.mem M U O → YesMetaZFC.SetTheory.Structure.MemberSubset M U μ →
      YesMetaZFC.SetTheory.Structure.mem M U X)
    (capture : ∀ U,
      YesMetaZFC.SetTheory.Structure.mem M U X → YesMetaZFC.SetTheory.Structure.MemberSubset M U μ →
      YesMetaZFC.SetTheory.Structure.mem M U N), False := by
  intro M AM I
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_short_query_close_at_image_l M AM
