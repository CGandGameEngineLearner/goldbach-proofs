import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxMeasureRoutes.PhalanxPrefixMeasureRoutes
import YesMetaZFC.Model.SetTheory.Source.Relation
import YesMetaZFC.SetTheory.Filter.Projection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement
import Conjectures.YesMetaSetTheory.JensenSteelReturnedMeasureTestsAndCover.PhalanxMeasureTestIntersection
import Conjectures.YesMetaSetTheory.JensenSteelReturnedMeasureTestsAndCover.PhalanxMeasureHereditaryCover

theorem Conjectures.YesMetaSetTheory.JensenSteelReturnedMeasureTestsAndCover :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let source := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  (∀ {ω Λ K X R κ U μ F G : M.Domain}
    (node : source ω Λ K X R)
    (measure : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_normal_measure_d X κ U)
    (hμκ : M.mem μ κ) (hF : M.mem F X) (hG : M.mem G X)
    (representatives : YesMetaZFC.SetTheory.InnerModel.Fn0_d μ X F)
    (tests : YesMetaZFC.SetTheory.InnerModel.Fn0_d μ X G)
    (large : ∀ i f A, entry i f F → entry i A G →
      ∃ C, M.mem C U ∧ YesMetaZFC.SetTheory.FilterZF.Pull_d κ f A C),
    ∃ C x, M.mem C U ∧ M.mem x C ∧
      ∀ v, M.mem v C ↔ M.mem v κ ∧ ∀ i f A, M.mem i μ →
        entry i f F → entry i A G → ∃ y, M.mem y A ∧ entry v y f) ∧
  (∀ {ω κ K X R K' Y S ν H : M.Domain}
    (node : source ω κ K X R) (target : source ω κ K' Y S)
    (subsets : YesMetaZFC.SetTheory.LargeCardinal.Ea_subset_d ω κ X Y)
    (ord : M.IsOrdinal κ) (hν : M.mem ν X)
    (smallOrdinal : ∀ μ, M.mem μ ν →
      ∃ q, M.mem q X ∧ M.IsSetInjectionFromTo I q μ κ)
    (present : ∀ x, M.mem x H → ∃ T μ f, M.TransitiveSet T ∧ M.mem x T ∧
      M.mem T X ∧ M.mem μ ν ∧ M.mem f X ∧ M.IsSetInjectionFromTo I f T μ),
    M.MemberSubset H Y) := by
  intro M Z
  dsimp only
  refine ⟨?_, ?_⟩
  · intro ω Λ K X R κ U μ F G node measure hμκ hF hG representatives tests large
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_measure_test_intersection_l
      Z node measure hμκ hF hG representatives tests large
  · intro ω κ K X R K' Y S ν H node target subsets ord hν smallOrdinal present
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_hereditary_cover_l
      Z node target subsets ord hν smallOrdinal present
