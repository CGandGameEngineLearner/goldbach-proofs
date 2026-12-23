import Conjectures.YesMetaSetTheory.SharpDevlinErdosOmegaOne.RealPartition
import Conjectures.YesMetaSetTheory.SharpDevlinErdosOmegaOne.PartitionPadding
import YesMetaZFC.SetTheory.Ord.Code.NaturalBound

/-! # 从二色分拆到实数颜色分拆

用内部自然数配对为「原元数、实数位」分配互异的补长元数。二色齐性
在指定序型初段上逐位恢复原实数颜色。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M)

private set_predicate Mc_encoded_bit_d / mc_encoded_bit_m (ω κ g t) in M using J :=
  ⟪∃ m ∈ ω, ∃ n ∈ ω, ∃ i ∈ ω, ∃ s r, Fn0_d(m, κ, t) ∧ Oc_pair_d(n, i, m) ∧
    Formula.satisfies_isRestriction_iff(s, t, n) ∧ rd_entry0_sat_l(s, r, g) ∧ i ∈ r⟫

variable (Z : M.Models ZF)

/-- 对常值着色作齐化，给出目标基数到原分拆序数的内部单射。 -/
theoremₛ mc_partition_cardinal_bound_l {ω κ μ P p : M.Domain}
    (hw : M.IsOmega ω) (pP : M.mem p P) (partition : Mc_partition_d (ZF.modelsKP Z) ω κ μ P) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) μ κ := by
  obtain_dep ⟨T, space⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw κ
  obtain_dep ⟨S, tuples⟩ := mc_partition_tuple_pool_l Z space
  obtain ⟨f, fn, _⟩ := ZF.exists_constantFunction Z (kp_pair_l (ZF.modelsKP Z)) (source := S) pP
  obtain_dep ⟨H, sub, size, _⟩ := partition S tuples f fn
  obtain ⟨u, hu⟩ := size
  obtain ⟨v, hv⟩ := ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) sub
  exact ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) hu.1 hv

/-- 对补到配对元数的实元组，编码位读取唯一前缀的原颜色。 -/
private theoremₛ mc_encoded_bit_read_l {ω κ g S P m n i t s r : M.Domain}
    (hw : M.IsOmega ω) (hn : M.mem n ω) (hi : M.mem i ω)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g S P) (code : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) n i m)
    (ft : Fn0_d m κ t) (cut : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s t n) (color : Rd_entry_d s r g) :
    Mc_encoded_bit_d (kp_pair_l (ZF.modelsKP Z)) ω κ g t ↔ M.mem i r := by
  constructor
  · rintro ⟨m', _, n', _, i', _, s', r', ft', code', cut', color', hit⟩
    have em := ft'.domain_eq_l Z.1 ft
    subst m'
    obtain ⟨rfl, rfl⟩ := oc_pair_injective_l (kp_pair_l (ZF.modelsKP Z)) Z code' code
    have es := cut'.1.eq_of_pairMember_iff Z.1 cut.1
      (fun j x => (cut'.2 j x).trans (cut.2 j x).symm)
    subst s'
    exact (fn.1.2 s r' r color' color) ▸ hit
  · intro hit
    exact ⟨m, oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw hn hi code, n, hn, i, hi, s, r, ft, code, cut, color, hit⟩

/-- Devlin V.1.6(i) 到 (ii)。在同一个内部元组域上把原颜色图改读成二色图。 -/
theoremₛ mc_binary_to_real_partition_l {ω κ μ two P : M.Domain}
    (hw : M.IsOmega ω) (oκ : M.IsOrdinal κ) (infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω μ)
    (htwo : M.IsOrdinalTwo two) (power : M.IsPowerSetOf P ω)
    (binary : Mc_partition_d (ZF.modelsKP Z) ω κ μ two) : Mc_partition_d (ZF.modelsKP Z) ω κ μ P := by
  intro S tuples g fg
  obtain_dep ⟨one, hone, second⟩ := htwo
  obtain_dep ⟨zero, empty, first⟩ := hone
  have different : zero ≠ one := fun eq => empty zero (eq.symm ▸ first.predecessor_mem)
  have zeroTwo : M.mem zero two := (second zero).mpr (Or.inl first.predecessor_mem)
  have oneTwo : M.mem one two := second.predecessor_mem
  have limit := ZF.infiniteCardinal_isLimitOrdinal Z (kp_pair_l (ZF.modelsKP Z)) hw (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z hw) infinite
  let I₀ := (kp_pair_l (ZF.modelsKP Z))
  obtainₛ d, fd, read := ⟪t ∈ S ↦ b ∈ two |
    (Mc_encoded_bit_d(ω, κ, g, t) ∧ b = one) ∨ (¬ Mc_encoded_bit_d(ω, κ, g, t) ∧ b = zero)⟫ using I₀
  case total =>
    intro t _
    by_cases hit : Mc_encoded_bit_d (kp_pair_l (ZF.modelsKP Z)) ω κ g t
    · exact ⟨one, Or.inl ⟨hit, rfl⟩⟩
    · exact ⟨zero, Or.inr ⟨hit, rfl⟩⟩
  case unique =>
    intro _ _ x y hx hy
    rcases hx with ⟨hit, hx⟩ | ⟨miss, hx⟩ <;> rcases hy with ⟨hy', hy⟩ | ⟨hy', hy⟩
    · exact hx.trans hy.symm
    · exact (hy' hit).elim
    · exact (miss hy').elim
    · exact hx.trans hy.symm
  case bound =>
    intro _ b _ hb
    exact hb.elim (fun h => h.2.symm ▸ oneTwo) (fun h => h.2.symm ▸ zeroTwo)
  have bit {t b} (row : Rd_entry_d t b d) : Mc_encoded_bit_d (kp_pair_l (ZF.modelsKP Z)) ω κ g t ↔ b = one := by
    rcases ((read t b).mp row).2 with ⟨hit, same⟩ | ⟨miss, same⟩
    · exact ⟨fun _ => same, fun _ => hit⟩
    · exact ⟨fun h => (miss h).elim, fun h => (different (same.symm.trans h)).elim⟩
  obtain_dep ⟨H, Hκ, size, homogeneous⟩ := binary S tuples d fd
  obtain_dep ⟨U, E, UH, enumeration, increasing⟩ := mc_partition_trim_l Z oκ infinite.1 Hκ size
  have Uκ : M.MemberSubset U κ := fun x hx => Hκ x (UH x hx)
  refine ⟨U, Uκ, ⟨E, enumeration⟩, ?_⟩
  intro n s t r r' hn hs ht hsinc htinc sr tr'
  have rP := fg.output_mem_of_pairMember sr
  have r'P := fg.output_mem_of_pairMember tr'
  apply Z.1.eq_of_same_members r r'
  intro i
  by_cases hi : M.mem i ω
  · have ow := hw.isOrdinal (ZF.modelsKP Z)
    obtain ⟨m, code⟩ := oc_pair_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ow.mem hn) (ow.mem hi)
    have hm := oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw hn hi code
    have nm := oc_pair_left_bound_l (kp_pair_l (ZF.modelsKP Z)) Z hw hn hi code
    obtain_dep ⟨v, fv, vinc, sv⟩ := mc_partition_pad_l Z hw limit hn hm nm enumeration increasing
      (fn0_function_l (ZF.modelsKP Z) hs) hsinc
    obtain_dep ⟨w, fw, winc, tw⟩ := mc_partition_pad_l Z hw limit hn hm nm enumeration increasing
      (fn0_function_l (ZF.modelsKP Z) ht) htinc
    have vU := fn0_of_function_l (ZF.modelsKP Z) fv
    have wU := fn0_of_function_l (ZF.modelsKP Z) fw
    have vκ := vU.mono_target_l Uκ
    have wκ := wU.mono_target_l Uκ
    obtain_dep ⟨a, _, va⟩ := fd.2.2 v ((tuples v).mpr ⟨m, hm, vκ, vinc⟩)
    obtain_dep ⟨b, _, wb⟩ := fd.2.2 w ((tuples w).mpr ⟨m, hm, wκ, winc⟩)
    have same := homogeneous m v w a b hm (vU.mono_target_l UH) (wU.mono_target_l UH) vinc winc va wb
    have agree : Mc_encoded_bit_d (kp_pair_l (ZF.modelsKP Z)) ω κ g v ↔ Mc_encoded_bit_d (kp_pair_l (ZF.modelsKP Z)) ω κ g w :=
      (bit va).trans ⟨fun h => (bit wb).mpr (same.symm.trans h), fun h => same.trans ((bit wb).mp h)⟩
    exact (mc_encoded_bit_read_l Z hw hn hi fg code vκ sv sr).symm.trans
      (agree.trans (mc_encoded_bit_read_l Z hw hn hi fg code wκ tw tr'))
  · exact iff_of_false (fun ir => hi ((power r).mp rP i ir))
      (fun ir => hi ((power r').mp r'P i ir))

end YesMetaZFC.SetTheory.Internal
