import Conjectures.YesMetaSetTheory.SharpDevlinErdosOmegaOne.RealPartition
import YesMetaZFC.SetTheory.Card.OrdinalCardinality
import YesMetaZFC.SetTheory.Card.PowerBound

/-! # 强极限以下的颜色族与同时齐性

用同一个原元组的全部真值作幂集颜色。强极限界和实际内部单射
将该颜色搬到较小基数。反过来，原着色的纤维组成实际查询族，
同时齐性从同一个纤维的命中读回原颜色。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 沿实际内部单射搬运颜色，保持原齐性集及原元组。 -/
theoremₛ Mc_partition_d.embed_colors_l {ω κ μ P V e : M.Domain}
    (partition : Mc_partition_d (ZF.modelsKP Z) ω κ μ V) (embedding : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e P V) :
    Mc_partition_d (ZF.modelsKP Z) ω κ μ P := by
  intro S tuples g fg
  obtain_dep ⟨d, fd, colors⟩ := ZF.exists_compositionFunction Z (kp_pair_l (ZF.modelsKP Z)) fg embedding.1
  obtain_dep ⟨H, sub, size, homogeneous⟩ := partition S tuples d fd
  refine ⟨H, sub, size, ?_⟩
  intro n s t r r' hn hs ht hsinc htinc sr tr'
  obtain_dep ⟨c, _, rc⟩ := embedding.1.2.2 r (fg.output_mem_of_pairMember sr)
  obtain_dep ⟨c', _, r'c'⟩ := embedding.1.2.2 r' (fg.output_mem_of_pairMember tr')
  have sc := (colors s c).mpr ⟨fg.input_mem_of_pairMember sr, r, sr, rc⟩
  have tc' := (colors t c').mpr ⟨fg.input_mem_of_pairMember tr', r', tr', r'c'⟩
  have same := homogeneous n s t c c' hn hs ht hsinc htinc sc tc'
  subst c'
  exact embedding.2 r r' c rc r'c'

/-- 同一元组的全部正查询组成一个实际的幂集颜色。 -/
private theoremₛ mc_family_truth_vectors_l {S J Q P F : M.Domain}
    (power : M.IsPowerSetOf P J) (family : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F J Q) :
    ∃ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g S P ∧
      ∀ s r j D, Rd_entry_d s r g → Rd_entry_d j D F → (M.mem j r ↔ M.mem s D) := by
  let I₀ := (kp_pair_l (ZF.modelsKP Z))
  obtainₛ g, fg, colors := ⟪s ∈ S ↦ r ∈ P |
    ∀ j, j ∈ r ↔ j ∈ J ∧ ∃ D, rd_entry0_sat_l(j, D, F) ∧ s ∈ D⟫ using I₀
  case total =>
    intro s _
    obtainₛ r, entries := ⟪j ∈ J | ∃ D, rd_entry0_sat_l(j, D, F) ∧ s ∈ D⟫ via Z
    exact ⟨r, entries⟩
  case unique =>
    intro _ _ r r' hr hr'
    exact Z.1.eq_of_same_members r r' (fun j => (hr j).trans (hr' j).symm)
  case bound =>
    intro _ r _ hr
    exact (power r).mpr (fun j hj => ((hr j).mp hj).1)
  refine ⟨g, fg, ?_⟩
  intro s r j D sr jD
  have entries := ((colors s r).mp sr).2
  constructor
  · intro hit
    obtain_dep ⟨_, D', jD', sD'⟩ := (entries j).mp hit
    exact (family.1.2 j D' D jD' jD) ▸ sD'
  · intro hit
    exact (entries j).mpr ⟨family.input_mem_of_pairMember jD, D, jD, hit⟩

/-- 相同内部元数的递增元组逐条同意同一查询图的全部行。 -/
noncomputable def Mc_family_homogeneous_d (hKP : M.Models KP) (ω H F : M.Domain) : Prop :=
  ∀ n s t j D, M.mem n ω → Fn0_d n H s → Fn0_d n H t →
    M.IsIncreasingOrdinalSequence (kp_pair_l hKP) s n →
    M.IsIncreasingOrdinalSequence (kp_pair_l hKP) t n →
    Rd_entry_d j D F → (M.mem s D ↔ M.mem t D)

/-- 小颜色分拆在同一个齐性集上保持任意实际小查询族。
    幂集色码最终进入强极限以下的一个实际初始序数。 -/
theoremₛ mc_small_partition_family_l {ω κ μ θ ν J Q F : M.Domain}
    (hw : M.IsOmega ω) (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP Z)) θ) (small : M.mem ν θ)
    (bound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) J ν) (family : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F J Q)
    (partition : ∀ ξ, M.mem ξ θ → M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) ξ → Mc_partition_d (ZF.modelsKP Z) ω κ μ ξ) :
    ∃ H, M.MemberSubset H κ ∧ M.Equinumerous (kp_pair_l (ZF.modelsKP Z)) μ H ∧ Mc_family_homogeneous_d (ZF.modelsKP Z) ω H F := by
  obtainₛ P, power := ⟪𝒫(J)⟫ via Z
  obtain_dep ⟨β, smallβ, e, he⟩ := ZF.strong_power_bound_l (kp_pair_l (ZF.modelsKP Z)) Z strong small bound power
  have ordβ : M.IsOrdinal β := strong.1.1.mem smallβ
  obtain_dep ⟨ξ, representative, _⟩ := ZF.ordinalCardinal_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ordβ
  have smallξ : M.mem ξ θ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) representative.1.1 ordβ with eq | earlier | later
    · exact eq.symm ▸ smallβ
    · exact strong.1.1.transitive β smallβ ξ earlier
    · exact (representative.1.2 β later (representative.2.symm Z (kp_pair_l (ZF.modelsKP Z)))).elim
  obtain ⟨d, hd⟩ := representative.2.symm Z (kp_pair_l (ZF.modelsKP Z))
  obtain ⟨f, hf⟩ := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) he hd.1
  have chooseColors := Mc_partition_d.embed_colors_l Z (partition ξ smallξ representative.1) hf
  obtain_dep ⟨T, space⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw κ
  obtain_dep ⟨S, tuples⟩ := mc_partition_tuple_pool_l Z space
  obtain_dep ⟨g, fg, colors⟩ := mc_family_truth_vectors_l Z (S := S) power family
  obtain_dep ⟨H, sub, size, homogeneous⟩ := chooseColors S tuples g fg
  refine ⟨H, sub, size, ?_⟩
  intro n s t j D hn hs ht hsinc htinc jD
  have ss := (tuples s).mpr ⟨n, hn, hs.mono_target_l sub, hsinc⟩
  have ts := (tuples t).mpr ⟨n, hn, ht.mono_target_l sub, htinc⟩
  obtain_dep ⟨r, _, sr⟩ := fg.2.2 s ss
  obtain_dep ⟨r', _, tr'⟩ := fg.2.2 t ts
  have same := homogeneous n s t r r' hn hs ht hsinc htinc sr tr'
  subst r'
  exact (colors s r j D sr jD).symm.trans (colors t r j D tr' jD)

/-- 齐化原颜色的实际纤维族即可恢复原着色的同元数齐性。 -/
theoremₛ mc_partition_of_family_homogeneity_l {ω κ μ P : M.Domain}
    (homogenize : ∀ Q F, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F P Q →
      ∃ H, M.MemberSubset H κ ∧ M.Equinumerous (kp_pair_l (ZF.modelsKP Z)) μ H ∧ Mc_family_homogeneous_d (ZF.modelsKP Z) ω H F) :
    Mc_partition_d (ZF.modelsKP Z) ω κ μ P := by
  intro S tuples g fg
  obtainₛ Q, power := ⟪𝒫(S)⟫ via Z
  let I₀ := (kp_pair_l (ZF.modelsKP Z))
  obtainₛ F, ff, fibers := ⟪r ∈ P ↦ D ∈ Q |
    ∀ s, s ∈ D ↔ s ∈ S ∧ rd_entry0_sat_l(s, r, g)⟫ using I₀
  case total =>
    intro r _
    obtainₛ D, read := ⟪s ∈ S | rd_entry0_sat_l(s, r, g)⟫ via Z
    exact ⟨D, read⟩
  case unique =>
    intro _ _ D D' hD hD'
    exact Z.1.eq_of_same_members D D' (fun s => (hD s).trans (hD' s).symm)
  case bound =>
    intro _ D _ hD
    exact (power D).mpr (fun s hs => ((hD s).mp hs).1)
  obtain_dep ⟨H, sub, size, homogeneous⟩ := homogenize Q F ff
  refine ⟨H, sub, size, ?_⟩
  intro n s t r r' hn hs ht hsinc htinc sr tr'
  obtain_dep ⟨D, _, rD⟩ := ff.2.2 r (fg.output_mem_of_pairMember sr)
  have fiber := ((fibers r D).mp rD).2
  have sD : M.mem s D := (fiber s).mpr ⟨fg.input_mem_of_pairMember sr, sr⟩
  have tD := (homogeneous n s t r D hn hs ht hsinc htinc rD).mp sD
  exact fg.1.2 t r r' ((fiber t).mp tD).2 tr'

/-- 小基数原着色的分拆与小查询族同时齐性等价。 -/
theoremₛ mc_small_partition_iff_family_homogeneity_l {ω κ μ θ : M.Domain}
    (hw : M.IsOmega ω) (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP Z)) θ) :
    (∀ ξ, M.mem ξ θ → M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) ξ → Mc_partition_d (ZF.modelsKP Z) ω κ μ ξ) ↔
      ∀ ν J Q F, M.mem ν θ → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) J ν → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F J Q →
        ∃ H, M.MemberSubset H κ ∧ M.Equinumerous (kp_pair_l (ZF.modelsKP Z)) μ H ∧ Mc_family_homogeneous_d (ZF.modelsKP Z) ω H F := by
  constructor
  · intro partition ν J Q F small bound family
    exact mc_small_partition_family_l Z hw strong small bound family partition
  · intro homogenize ξ small _
    have self : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) ξ ξ :=
      ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (fun _ h => h)
    exact mc_partition_of_family_homogeneity_l Z (fun Q F => homogenize ξ ξ Q F small self)

end YesMetaZFC.SetTheory.Internal
