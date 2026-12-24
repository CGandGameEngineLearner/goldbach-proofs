import Conjectures.YesMetaSetTheory.SharpDevlinSmallColorIndiscernibles.SmallColorPartition

/-! # Devlin V.1.6 的小语言真值图

对任一已经给出的内部满足图，逐公式分离其原元组行，使用同一
齐性集保持所有公式。对现有内部隶属语法，还构造任意小命名基集
所用的实际任务族和两侧完整赋值。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 齐性集逐个公式回读给定的同一个内部满足图。
    公式池的界允许大于可数，且无须为不齐的元数另选集合。 -/
theoremₛ mc_small_partition_truth_graph_l {ω κ μ θ ν J R : M.Domain}
    (hw : M.IsOmega ω) (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP Z)) θ) (small : M.mem ν θ)
    (bound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) J ν)
    (partition : ∀ ξ, M.mem ξ θ → M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) ξ → Mc_partition_d (ZF.modelsKP Z) ω κ μ ξ) :
    ∃ H, M.MemberSubset H κ ∧ M.Equinumerous (kp_pair_l (ZF.modelsKP Z)) μ H ∧
      ∀ n s t j, M.mem n ω → Fn0_d n H s → Fn0_d n H t →
        M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n → M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t n →
        M.mem j J → (Rd_entry_d j s R ↔ Rd_entry_d j t R) := by
  obtain_dep ⟨T, space⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw κ
  obtainₛ Q, power := ⟪𝒫(T)⟫ via Z
  let I₀ := (kp_pair_l (ZF.modelsKP Z))
  obtainₛ F, ff, rows := ⟪j ∈ J ↦ D ∈ Q |
    ∀ s, s ∈ D ↔ s ∈ T ∧ rd_entry0_sat_l(j, s, R)⟫ using I₀
  case total =>
    intro j _
    obtainₛ D, entries := ⟪s ∈ T | rd_entry0_sat_l(j, s, R)⟫ via Z
    exact ⟨D, entries⟩
  case unique =>
    intro _ _ D D' hD hD'
    exact Z.1.eq_of_same_members D D' (fun s => (hD s).trans (hD' s).symm)
  case bound =>
    intro _ D _ hD
    exact (power D).mpr (fun s hs => ((hD s).mp hs).1)
  obtain_dep ⟨H, sub, size, homogeneous⟩ := mc_small_partition_family_l Z hw strong small bound ff partition
  refine ⟨H, sub, size, ?_⟩
  intro n s t j hn hs ht hsinc htinc hj
  obtain_dep ⟨D, _, jD⟩ := ff.2.2 j hj
  have read := ((rows j D).mp jD).2
  have sT := (space s).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) (hs.mono_target_l sub)⟩
  have tT := (space t).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) (ht.mono_target_l sub)⟩
  refine ⟨fun hit => ?_, fun hit => ?_⟩
  · have sD := (read s).mpr ⟨sT, hit⟩
    exact ((read t).mp ((homogeneous n s t j D hn hs ht hsinc htinc jD).mp sD)).2
  · have tD := (read t).mpr ⟨tT, hit⟩
    exact ((read s).mp ((homogeneous n s t j D hn hs ht hsinc htinc jD).mpr tD)).2

/-- 由实际全公式任务族取得带任意小命名基集的不可分辨元。 -/
theoremₛ mc_small_partition_indiscernibles_l {ω κ μ θ ν c X B b : M.Domain}
    (hw : M.IsOmega ω) (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP Z)) θ) (small : M.mem ν θ)
    (width : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω ν) (base : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) B ν)
    (partition : ∀ ξ, M.mem ξ θ → M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) ξ → Mc_partition_d (ZF.modelsKP Z) ω κ μ ξ) :
    ∃ H, M.MemberSubset H κ ∧ M.Equinumerous (kp_pair_l (ZF.modelsKP Z)) μ H ∧ Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B b H := by
  obtain_dep ⟨C, Q, T, U, V, J, A, F, family⟩ := mc_family_exists_l Z hw κ c X B b
  have numbering := family.bound_l Z hw width base
  have characterize := mc_small_partition_iff_family_homogeneity_l Z (κ := κ) (μ := μ) hw strong
  obtain_dep ⟨H, sub, size, homogeneous⟩ := characterize.mp partition ν J U F small numbering
    (fn0_function_l (ZF.modelsKP Z) family.colors)
  refine ⟨H, sub, size, ?_⟩
  intro a l G r n m p s t formula hn hm hp hs ht hsinc htinc
  obtain_dep ⟨j, hj, task, _⟩ := family.index_l Z ((family.codes a).mpr ⟨l, G, r, formula⟩)
    hn ((family.params p).mpr ⟨m, hm, fn0_function_l (ZF.modelsKP Z) hp⟩)
  obtain_dep ⟨D, _, jD⟩ := family.colors.2.1 j hj
  have readS := family.read_l Z task jD (fn0_function_l (ZF.modelsKP Z) (hs.mono_target_l sub))
  have readT := family.read_l Z task jD (fn0_function_l (ZF.modelsKP Z) (ht.mono_target_l sub))
  exact readS.symm.trans ((homogeneous n s t j D hn hs ht hsinc htinc jD).trans readT)

/-- 同一齐性集的两张实际赋值先于公式确定，统一保持命名参数和全部真值。 -/
theoremₛ mc_small_partition_indiscernible_env_l {ω κ μ θ ν c X B b : M.Domain}
    (hw : M.IsOmega ω) (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP Z)) θ) (small : M.mem ν θ)
    (width : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω ν) (base : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) B ν)
    (partition : ∀ ξ, M.mem ξ θ → M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) ξ → Mc_partition_d (ZF.modelsKP Z) ω κ μ ξ)
    (hκX : M.MemberSubset κ X) (hBX : M.MemberSubset B X) (hb : M.mem b X) :
    ∃ H, M.MemberSubset H κ ∧ M.Equinumerous (kp_pair_l (ZF.modelsKP Z)) μ H ∧ Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B b H ∧
      ∀ n m p s t, M.mem n ω → M.mem m ω → Fn0_d m B p → Fn0_d n H s → Fn0_d n H t →
        M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s n → M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t n →
        ∃ f g, Fn0_d ω X f ∧ Fn0_d ω X g ∧
          (∀ a, Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω c X B b n a p s ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a f) ∧
          (∀ a, Mc_truth_d (kp_pair_l (ZF.modelsKP Z)) ω c X B b n a p t ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a g) ∧
          ∀ a l G r, Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a l G r → (Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a f ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a g) := by
  obtain_dep ⟨H, sub, size, ind⟩ :=
    mc_small_partition_indiscernibles_l Z (c := c) (X := X) (b := b) hw strong small width base partition
  refine ⟨H, sub, size, ind, ?_⟩
  intro n m p s t hn hm hp hs ht hsinc htinc
  have params := fn0_function_l (ZF.modelsKP Z) hp
  obtain_dep ⟨f, ff, readS⟩ := mc_truth_env_l (kp_pair_l (ZF.modelsKP Z)) Z (c := c) hw hκX hBX hb hn hm
    (fn0_function_l (ZF.modelsKP Z) (hs.mono_target_l sub)) params
  obtain_dep ⟨g, fg, readT⟩ := mc_truth_env_l (kp_pair_l (ZF.modelsKP Z)) Z (c := c) hw hκX hBX hb hn hm
    (fn0_function_l (ZF.modelsKP Z) (ht.mono_target_l sub)) params
  refine ⟨f, g, fn0_of_function_l (ZF.modelsKP Z) ff, fn0_of_function_l (ZF.modelsKP Z) fg, readS, readT, ?_⟩
  intro a l G r formula
  exact (readS a).symm.trans ((ind a l G r n m p s t formula hn hm hp hs ht hsinc htinc).trans (readT a))

end YesMetaZFC.SetTheory.Internal
