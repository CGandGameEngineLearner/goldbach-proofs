import Conjectures.YesMetaSetTheory.SharpDevlinDefGeneratedWitness.DevlinDefWitnessEquivalence
import Conjectures.YesMetaSetTheory.SharpDevlinErdosOmegaOne.RealPartition
import Conjectures.YesMetaSetTheory.SharpDevlinErdosOmegaOne.PartitionPadding
import Conjectures.YesMetaSetTheory.SharpDevlinErdosOmegaOne.BinaryPartition
import Conjectures.YesMetaSetTheory.SharpDevlinErdosOmegaOne.DevlinErdos

theorem Conjectures.YesMetaSetTheory.SharpDevlinErdosOmegaOne :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC)
  {ω θ κ two : M.Domain} (hw : M.IsOmega ω) (wf : WellFounded M.mem),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  M.IsHartogsNumber I θ ω →
  M.IsCardinal I κ →
  M.IsOrdinalTwo two →
  (∀ S : M.Domain, (∀ s, M.mem s S ↔ ∃ n, M.mem n ω ∧
    YesMetaZFC.SetTheory.InnerModel.Fn0_d n κ s ∧ M.IsIncreasingOrdinalSequence I s n) →
    ∀ g, M.IsSetFunctionFromTo I g S two →
      ∃ H, M.MemberSubset H κ ∧ M.Equinumerous I θ H ∧
        ∀ n s t r r', M.mem n ω →
          YesMetaZFC.SetTheory.InnerModel.Fn0_d n H s →
          YesMetaZFC.SetTheory.InnerModel.Fn0_d n H t →
          M.IsIncreasingOrdinalSequence I s n → M.IsIncreasingOrdinalSequence I t n →
          entry s r g → entry t r' g → r = r') →
  ∃ A e H c R f : M.Domain, (∀ x, ¬ M.mem x e) ∧
    YesMetaZFC.SetTheory.InnerModel.Jpdef_value_d I
      YesMetaZFC.SetTheory.InnerModel.lp_set_membership_schema
      (YesMetaZFC.SetTheory.InnerModel.lp_set_membership_env_l e) ω κ A ∧
    YesMetaZFC.SetTheory.Internal.Smem_d I c A R ∧ M.mem e A ∧
    M.MemberSubset H κ ∧ M.MemberSubset H A ∧
    (∀ x, M.mem x H → M.IsOrdinal x) ∧ M.IsSetBijectionFromTo I f θ H ∧
    ¬ M.CardinalLessOrEqual I H ω ∧
    YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c A e e H ∧
    ∃ δ, ∃ source : YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_source_m ZC ω δ,
      Nonempty (YesMetaZFC.SetTheory.InnerModel.Sharp_remarkable_l_shift_m ZC source) := by
  intro M ZC ω θ κ two hw wf Z K I entry first κcard htwo binary
  change YesMetaZFC.SetTheory.Internal.Mc_partition_d K ω κ θ two at binary
  have self : M.CardinalLessOrEqual I ω ω :=
    YesMetaZFC.SetTheory.ZF.exists_inclusionInjection Z I (fun _ h => h)
  have θcard : M.IsUncountableCardinal I ω θ :=
    ⟨first.isCardinal Z I, (first.2 ω (hw.isOrdinal K)).mpr self⟩
  obtain ⟨p, pTwo⟩ := htwo.nonempty
  have bound := YesMetaZFC.SetTheory.Internal.mc_partition_cardinal_bound_l Z hw pTwo binary
  have wκ : M.mem ω κ := by
    rcases YesMetaZFC.SetTheory.KP.ordinal_trichotomy_l K θcard.1.1 κcard.1 with eq | lt | gt
    · exact eq ▸ θcard.2
    · exact κcard.1.transitive θ lt ω θcard.2
    · exact (YesMetaZFC.SetTheory.ZF.cardinal_not_le_member_l I Z θcard.1 gt bound).elim
  have κUncountable : M.IsUncountableCardinal I ω κ := ⟨κcard, wκ⟩
  have infinite : M.IsInfiniteCardinal I ω θ :=
    ⟨θcard.1, YesMetaZFC.SetTheory.ZF.exists_inclusionInjection Z I (θcard.1.1.transitive ω θcard.2)⟩
  obtain ⟨P, power⟩ := YesMetaZFC.SetTheory.ZF.exists_powerSet Z ω
  have realPartition :=
    YesMetaZFC.SetTheory.Internal.mc_binary_to_real_partition_l Z hw κcard.1 infinite htwo power binary
  obtain ⟨A, e, H, c, R, f, empty, layer, membership, eA, Hκ, HA, ordinals, graph, uncountable, ind⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp_devlin_real_partition_def_witness_l
      ZC hw κUncountable θcard power realPartition
  have witness : YesMetaZFC.SetTheory.InnerModel.Devlin_def_uncountable_indiscernibles_d ZC ω κ :=
    ⟨A, e, H, c, R, empty, layer, membership, eA, HA, ordinals, uncountable, ind⟩
  have equivalences := YesMetaZFC.SetTheory.InnerModel.sharp_devlin_def_witness_equivalences_l ZC hw wf
  exact ⟨A, e, H, c, R, f, empty, layer, membership, eA, Hκ, HA, ordinals, graph, uncountable, ind,
    equivalences.1.mpr (equivalences.2.mpr ⟨κ, κUncountable, witness⟩)⟩
