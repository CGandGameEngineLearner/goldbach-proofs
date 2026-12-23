import YesMetaZFC.Model.SetTheory.EM.Indiscernibles
import YesMetaZFC.SetTheory.Card.Omega

/-! # 实数颜色分拆与全部内部公式真值

对每个递增元组收集其完整真值实数。用实际单射给公式任务编号，
同元数元组颜色相等即逐条保持内部公式真值。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
set_predicate Mc_partition_tuple_d / mc_partition_tuple_m (ω κ s) in M using (kp_pair_l K), K.1 :=
  ⟪∃ n ∈ ω, Fn0_d(n, κ, s) ∧ Formula.satisfies_isIncreasingOrdinalSequence_iff(s, n)⟫

/-- 在全部实际内部有限递增元组上同时齐化，每一元数允许不同的颜色。 -/
noncomputable def Mc_partition_d (K : M.Models KP) (ω κ μ P : M.Domain) : Prop :=
  ∀ S, (∀ s, M.mem s S ↔ Mc_partition_tuple_d K ω κ s) →
    ∀ g, M.IsSetFunctionFromTo (kp_pair_l K) g S P →
    ∃ H, M.MemberSubset H κ ∧ M.Equinumerous (kp_pair_l K) μ H ∧
      ∀ n s t r r', M.mem n ω → Fn0_d n H s → Fn0_d n H t →
        M.IsIncreasingOrdinalSequence (kp_pair_l K) s n →
        M.IsIncreasingOrdinalSequence (kp_pair_l K) t n →
        Rd_entry_d s r g → Rd_entry_d t r' g → r = r'

private set_predicate Mc_real_bit_d / mc_real_bit_m (e F i s) in M :=
  ⟪∃ j D, rd_entry0_sat_l(j, i, e) ∧ rd_entry0_sat_l(j, D, F) ∧ s ∈ D⟫

variable (Z : M.Models ZF)

/-- 从内部有限序列全池分离全部递增元组。 -/
theoremₛ mc_partition_tuple_pool_l {ω κ T : M.Domain} (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω κ T) :
    ∃ S, ∀ s, M.mem s S ↔ Mc_partition_tuple_d (ZF.modelsKP Z) ω κ s := by
  obtainₛ S, sep := ⟪s ∈ T | Mc_partition_tuple_d(ω, κ, s)⟫ via Z
  refine ⟨S, fun s => (sep s).trans ⟨And.right, ?_⟩⟩
  intro hs
  have pool : M.mem s T := by
    obtain_dep ⟨n, hn, fs, _⟩ := hs
    exact (space s).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) fs⟩
  exact ⟨pool, hs⟩

/-- 全部实数颜色用唯一值替代组成一张实际函数图。 -/
theoremₛ mc_real_colors_exists_l {ω S P J Q e F : M.Domain}
    (power : M.IsPowerSetOf P ω) (numbering : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e J ω)
    (family : Fn0_d J Q F) :
    ∃ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g S P ∧
      ∀ s r j i D, Rd_entry_d s r g → Rd_entry_d j i e → Rd_entry_d j D F →
        (M.mem i r ↔ M.mem s D) := by
  let I₀ := (kp_pair_l (ZF.modelsKP Z))
  obtainₛ g, function, rows := ⟪s ∈ S ↦ r ∈ P |
    ∀ i, i ∈ r ↔ i ∈ ω ∧ Mc_real_bit_d(e, F, i, s)⟫ using I₀
  case total =>
    intro s _
    obtainₛ r, hr := ⟪i ∈ ω | Mc_real_bit_d(e, F, i, s)⟫ via Z
    exact ⟨r, hr⟩
  case unique =>
    intro _ _ r r' hr hr'
    exact Z.1.eq_of_same_members r r' (fun i => (hr i).trans (hr' i).symm)
  case bound =>
    intro _ r _ hr
    exact (power r).mpr (fun i hi => ((hr i).mp hi).1)
  refine ⟨g, function, ?_⟩
  intro s r j i D sr ji jD
  have spec := ((rows s r).mp sr).2
  constructor
  · intro hit
    obtain_dep ⟨_, j', D', j'i, j'D', sD'⟩ := (spec i).mp hit
    have same := numbering.2 j' j i j'i ji
    subst j'
    exact ((fn0_function_l (ZF.modelsKP Z) family).1.2 j D' D j'D' jD) ▸ sD'
  · intro hit
    exact (spec i).mpr ⟨numbering.1.output_mem_of_pairMember ji, j, D, ji, jD, hit⟩

/-- Devlin V.1.6(ii) 给出纯隶属结构的实际不可分辨子集。
    同一构造允许任意已有内部可数界的基集参数。 -/
theoremₛ mc_real_partition_indiscernibles_l {ω κ μ P c X B b : M.Domain}
    (hw : M.IsOmega ω) (power : M.IsPowerSetOf P ω) (partition : Mc_partition_d (ZF.modelsKP Z) ω κ μ P)
    (base : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) B ω) :
    ∃ H, M.MemberSubset H κ ∧ M.Equinumerous (kp_pair_l (ZF.modelsKP Z)) μ H ∧ Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B b H := by
  obtain_dep ⟨C, Q, T, U, V, J, A, F, family⟩ := mc_family_exists_l Z hw κ c X B b
  have self : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) ω ω :=
    ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (fun _ h => h)
  have infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω ω := ⟨ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z hw, self⟩
  obtain_dep ⟨e, numbering⟩ := family.bound_l Z hw infinite base
  obtain_dep ⟨S, tuples⟩ := mc_partition_tuple_pool_l Z family.tuples
  obtain_dep ⟨g, fn, read⟩ := mc_real_colors_exists_l Z (S := S) power numbering family.colors
  obtain_dep ⟨H, sub, size, homogeneous⟩ := partition S tuples g fn
  refine ⟨H, sub, size, ?_⟩
  intro a l G r n m p s t formula hn hm hp hs ht hsinc htinc
  have hsκ := hs.mono_target_l sub
  have htκ := ht.mono_target_l sub
  have ss := (tuples s).mpr ⟨n, hn, hsκ, hsinc⟩
  have ts := (tuples t).mpr ⟨n, hn, htκ, htinc⟩
  obtain_dep ⟨rₛ, _, sr⟩ := fn.2.2 s ss
  obtain_dep ⟨rₜ, _, tr⟩ := fn.2.2 t ts
  have same := homogeneous n s t rₛ rₜ hn hs ht hsinc htinc sr tr
  subst rₜ
  obtain_dep ⟨j, hj, task, _⟩ := family.index_l Z ((family.codes a).mpr ⟨l, G, r, formula⟩)
    hn ((family.params p).mpr ⟨m, hm, fn0_function_l (ZF.modelsKP Z) hp⟩)
  obtain_dep ⟨i, _, ji⟩ := numbering.1.2.2 j hj
  obtain_dep ⟨D, _, jD⟩ := family.colors.2.1 j hj
  exact (family.read_l Z task jD (fn0_function_l (ZF.modelsKP Z) hsκ)).symm.trans
    ((read s rₛ j i D sr ji jD).symm.trans
      ((read t rₛ j i D tr ji jD).trans (family.read_l Z task jD (fn0_function_l (ZF.modelsKP Z) htκ))))

end YesMetaZFC.SetTheory.Internal
