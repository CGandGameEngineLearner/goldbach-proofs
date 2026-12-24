import Conjectures.YesMetaSetTheory.JensenSteelReturnedMeasureTestsAndCover.PhalanxMeasureTestIntersection
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxMeasureEndpoint
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderShortCollapse
import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortMeasureNormalityAndCover.PhalanxMeasureShortNormal
import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortMeasureNormalityAndCover.PhalanxMeasureUltrapowerCover

theorem Conjectures.YesMetaSetTheory.JensenSteelReturnedShortMeasureNormalityAndCover :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let node := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let subsets := YesMetaZFC.SetTheory.FilterZF.Source_d (M := M)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  (∀ {ω κ K X R L U P T B C : M.Domain}
    (source : node ω κ K X R)
    (measure : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_normal_measure_d X κ U)
    (lim : M.IsLimitOrdinal κ) (hL : M.mem L X) (succ : M.SuccessorOf L κ)
    (hP : M.mem P X) (power : subsets X κ P)
    (hT : M.mem T X) (finite : YesMetaZFC.SetTheory.Fseq_space_d I ω κ T)
    (hB : M.mem B X) (powers : subsets X T B)
    (hC : M.mem C X) (families : subsets X B C),
    ∃ F, M.mem F X ∧
      YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ec_source_d I ω κ L X F ∧
      YesMetaZFC.SetTheory.LargeCardinal.En_source_d ω κ L X F) ∧
  (∀ {ω κ ν A α β K N R J X S L Y T H U c G p C Q F : M.Domain}
    (owner : node ω κ K N R) (source : node ω κ J X S) (target : node ω κ L Y T)
    (oα : M.IsOrdinal α) (full : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α N)
    (acc : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp A α)
    (hβ : M.mem β α) (short : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A β X)
    (height : YesMetaZFC.SetTheory.InnerModel.Ra_height_d ν X)
    (oν : M.IsOrdinal ν) (κν : M.mem κ ν) (νN : M.mem ν N)
    (lim : M.IsLimitOrdinal κ)
    (cardinal : ∀ ζ f, M.mem ζ ν → M.mem f N → ¬ M.IsSetBijectionFromTo I f ζ ν)
    (smallOrdinal : ∀ μ, M.mem μ ν →
      ∃ q, M.mem q N ∧ M.IsSetInjectionFromTo I q μ κ)
    (HN : M.mem H N)
    (hereditary : let ne : Nonempty {x // M.mem x N} := ⟨⟨κ, owner.cardinal_mem⟩⟩
      YesMetaZFC.SetTheory.H_d
        (YesMetaZFC.SetTheory.Internal.rt_pair_l owner.transitive ne Z.1 (owner.algebra_l Kp).pair)
        ⟨ν, νN⟩ ⟨H, HN⟩)
    (measure : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_normal_measure_d N κ U)
    (raw : YesMetaZFC.SetTheory.InnerModel.Dj_raw_d κ X U S c G p C Q)
    (collapse : YesMetaZFC.SetTheory.Wc_iso_d C Q Y F),
    M.MemberSubset H Y ∧ ∀ B, M.mem B N → M.MemberSubset B κ →
      ∃ f q, M.mem f X ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d κ X f ∧
        entry f q p ∧ entry q B F) := by
  intro M Z
  dsimp only
  refine ⟨?_, ?_⟩
  · intro ω κ K X R L U P T B C source measure lim hL succ hP power hT finite hB powers hC families
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_measure_short_family_normal_l
      Z source measure lim hL succ hP power hT finite hB powers hC families
  · intro ω κ ν A α β K N R J X S L Y T H U c G p C Q F
      owner source target oα full acc hβ short height oν κν νN lim cardinal smallOrdinal HN
      hereditary measure raw collapse
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_returned_measure_hereditary_l
      Z owner source target oα full acc hβ short height oν κν νN lim cardinal smallOrdinal HN
      hereditary measure raw collapse
