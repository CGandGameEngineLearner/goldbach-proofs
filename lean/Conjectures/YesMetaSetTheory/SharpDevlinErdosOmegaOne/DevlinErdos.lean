import Conjectures.YesMetaSetTheory.SharpDevlinErdosOmegaOne.BinaryPartition
import Conjectures.YesMetaSetTheory.SharpDevlinDefGeneratedWitness.DevlinDefWitnessEquivalence
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # Devlin V.1.6(ii) 与 V.2.16–2.17

在空谓词的原 Def 层生成同一个不可数不可分辨集及其实际基数图。
该见证直接启动原 Def 呈示和全 L 移位构造。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 分拆得到的是原层的点及同一个不可分辨集的内部双射。 -/
theoremₛ sharp_devlin_real_partition_def_witness_l {ω κ μ P : M.Domain}
    (hw : M.IsOmega ω) (κcard : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ)
    (μcard : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω μ) (power : M.IsPowerSetOf P ω)
    (partition : Mc_partition_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ μ P) :
    ∃ A e H c R f, (∀ x, ¬ M.mem x e) ∧
      Jpdef_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) lp_set_membership_schema (lp_set_membership_env_l e) ω κ A ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c A R ∧ M.mem e A ∧ M.MemberSubset H κ ∧ M.MemberSubset H A ∧
      (∀ x, M.mem x H → M.IsOrdinal x) ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) f μ H ∧
      ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H ω ∧ Mc_indiscernible_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c A e e H := by
  obtain_dep ⟨e, empty, ew⟩ := hw.1.1
  obtain ⟨A, layer⟩ := jpdef_value_exists_l (ZFC.models_zf_l ZC) lp_set_membership_schema (lp_set_membership_env_l e) ω κcard.1.1
  have inside (x : M.Domain) (xκ : M.mem x κ) : M.mem x A :=
    (jpdef_ordinal_height_zf_l (ZFC.models_zf_l ZC) lp_set_membership_schema (lp_set_membership_env_l e)
      hw κcard.1.1 layer (κcard.1.1.mem xκ)).mpr xκ
  have eA := inside e (κcard.1.1.transitive ω κcard.2 e ew)
  obtain_dep ⟨c, R, model, membership⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) (X := A) ⟨e, eA⟩
  have base : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) e ω :=
    ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun x hx => (empty x hx).elim)
  obtain_dep ⟨H, Hκ, size, ind⟩ :=
    mc_real_partition_indiscernibles_l (ZFC.models_zf_l ZC) (c := c) (X := A) (b := e) hw power partition base
  obtain ⟨f, fn⟩ := size
  have uncountable : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) H ω := by
    rintro ⟨g, hg⟩
    exact ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) μcard.1 μcard.2
      (ZF.exists_compositionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) fn.1 hg)
  exact ⟨A, e, H, c, R, f, empty, layer, ⟨model, membership⟩, eA, Hκ,
    fun x hx => inside x (Hκ x hx), fun x hx => κcard.1.1.mem (Hκ x hx), fn, uncountable, ind⟩

/-- 采用 V.1.6(ii) 的分拆假设，V.2.17 产出原 remarkable 源及全 L 初等移位。 -/
theoremₛ sharp_devlin_real_partition_full_l_l {ω κ μ P : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem)
    (κcard : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ) (μcard : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω μ)
    (power : M.IsPowerSetOf P ω) (partition : Mc_partition_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ μ P) :
    ∃ δ, ∃ source : Sharp_remarkable_source_m ZC ω δ, Nonempty (Sharp_remarkable_l_shift_m ZC source) := by
  obtain_dep ⟨A, e, H, c, R, _, empty, layer, membership, eA, _, inside, ordinals, _, uncountable, ind⟩ :=
    sharp_devlin_real_partition_def_witness_l ZC hw κcard μcard power partition
  have witness : Devlin_def_uncountable_indiscernibles_d ZC ω κ :=
    ⟨A, e, H, c, R, empty, layer, membership, eA, inside, ordinals, uncountable, ind⟩
  have equivalences := sharp_devlin_def_witness_equivalences_l ZC hw wf
  exact equivalences.1.mpr (equivalences.2.mpr ⟨κ, κcard, witness⟩)

/-- 二色分拆已足以启动 V.2.17。原分拆基数的不可数性由常值着色推出。 -/
theoremₛ sharp_devlin_binary_partition_full_l_l {ω κ μ two : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem) (κcard : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ)
    (μcard : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω μ) (htwo : M.IsOrdinalTwo two)
    (binary : Mc_partition_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ μ two) :
    ∃ δ, ∃ source : Sharp_remarkable_source_m ZC ω δ, Nonempty (Sharp_remarkable_l_shift_m ZC source) := by
  obtain ⟨p, pTwo⟩ := htwo.nonempty
  have bound := mc_partition_cardinal_bound_l (ZFC.models_zf_l ZC) hw pTwo binary
  have wκ : M.mem ω κ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) μcard.1.1 κcard.1 with eq | earlier | later
    · exact eq ▸ μcard.2
    · exact κcard.1.transitive μ earlier ω μcard.2
    · exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (ZFC.models_zf_l ZC) μcard.1 later bound).elim
  have infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω μ :=
    ⟨μcard.1, ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (μcard.1.1.transitive ω μcard.2)⟩
  obtainₛ P, power := ⟪𝒫(ω)⟫ via (ZFC.models_zf_l ZC)
  exact sharp_devlin_real_partition_full_l_l ZC hw wf ⟨κcard, wκ⟩ μcard power
    (mc_binary_to_real_partition_l (ZFC.models_zf_l ZC) hw κcard.1 infinite htwo power binary)

/-- Devlin V.2.17。用 Hartogs 数刻画内部 ω₁，通过 Erdős 二色分拆得到 0♯。 -/
theoremₛ sharp_devlin_erdos_omega_one_l {ω θ κ two : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem) (first : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) θ ω)
    (κcard : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ) (htwo : M.IsOrdinalTwo two) (binary : Mc_partition_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω κ θ two) :
    ∃ δ, ∃ source : Sharp_remarkable_source_m ZC ω δ, Nonempty (Sharp_remarkable_l_shift_m ZC source) := by
  have self : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω := ZF.exists_inclusionInjection (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) (fun _ h => h)
  have θcard : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω θ :=
    ⟨first.isCardinal (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))), (first.2 ω (hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC)))).mpr self⟩
  exact sharp_devlin_binary_partition_full_l_l ZC hw wf κcard θcard htwo binary

end YesMetaZFC.SetTheory.InnerModel
