import Conjectures.YesMetaSetTheory.SharpDevlinErdosOmegaOne.RealPartition
import Conjectures.YesMetaSetTheory.SharpDevlinSmallColorIndiscernibles.SmallColorPartition
import Conjectures.YesMetaSetTheory.SharpDevlinSmallColorIndiscernibles.SmallLanguageIndiscernibles

theorem Conjectures.YesMetaSetTheory.SharpDevlinSmallColorIndiscernibles :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let run := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  ∀ {ω κ μ θ : M.Domain} (hw : M.IsOmega ω) (strong : M.IsStrongLimitCardinal I θ),
    let partitions := ∀ ξ, M.mem ξ θ → M.IsCardinal I ξ →
      YesMetaZFC.SetTheory.Internal.Mc_partition_d K ω κ μ ξ
    let homogeneous := fun (H F : M.Domain) =>
      ∀ n s t j D, M.mem n ω → run n H s → run n H t →
        M.IsIncreasingOrdinalSequence I s n → M.IsIncreasingOrdinalSequence I t n →
        entry j D F → (M.mem s D ↔ M.mem t D)
    (partitions ↔ ∀ ν J Q F, M.mem ν θ → M.CardinalLessOrEqual I J ν →
      M.IsSetFunctionFromTo I F J Q →
      ∃ H, M.MemberSubset H κ ∧ M.Equinumerous I μ H ∧ homogeneous H F) ∧
    (∀ ν J R, M.mem ν θ → M.CardinalLessOrEqual I J ν → partitions →
      ∃ H, M.MemberSubset H κ ∧ M.Equinumerous I μ H ∧
        ∀ n s t j, M.mem n ω → run n H s → run n H t →
          M.IsIncreasingOrdinalSequence I s n → M.IsIncreasingOrdinalSequence I t n →
          M.mem j J → (entry j s R ↔ entry j t R)) ∧
    (∀ ν c X B b, M.mem ν θ → M.IsInfiniteCardinal I ω ν → M.CardinalLessOrEqual I B ν →
      partitions → M.MemberSubset κ X → M.MemberSubset B X → M.mem b X →
      ∃ H, M.MemberSubset H κ ∧ M.Equinumerous I μ H ∧
        YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c X B b H ∧
        ∀ n m p s t, M.mem n ω → M.mem m ω → run m B p → run n H s → run n H t →
          M.IsIncreasingOrdinalSequence I s n → M.IsIncreasingOrdinalSequence I t n →
          ∃ f g, run ω X f ∧ run ω X g ∧
            (∀ a, YesMetaZFC.SetTheory.Internal.Mc_truth_d I ω c X B b n a p s ↔
              YesMetaZFC.SetTheory.Internal.Satisfies_d I ω c a f) ∧
            (∀ a, YesMetaZFC.SetTheory.Internal.Mc_truth_d I ω c X B b n a p t ↔
              YesMetaZFC.SetTheory.Internal.Satisfies_d I ω c a g) ∧
            ∀ a l G r, YesMetaZFC.SetTheory.Internal.Sformula_d I ω a l G r →
              (YesMetaZFC.SetTheory.Internal.Satisfies_d I ω c a f ↔
                YesMetaZFC.SetTheory.Internal.Satisfies_d I ω c a g)) := by
  intro M Z
  dsimp only
  intro ω κ μ θ hw strong
  refine ⟨YesMetaZFC.SetTheory.Internal.mc_small_partition_iff_family_homogeneity_l Z
    (κ := κ) (μ := μ) hw strong, ?_, ?_⟩
  · intro ν J R small bound partitions
    exact YesMetaZFC.SetTheory.Internal.mc_small_partition_truth_graph_l Z hw strong small bound partitions
  · intro ν c X B b small width base partitions hκX hBX hb
    exact YesMetaZFC.SetTheory.Internal.mc_small_partition_indiscernible_env_l Z
      hw strong small width base partitions hκX hBX hb
