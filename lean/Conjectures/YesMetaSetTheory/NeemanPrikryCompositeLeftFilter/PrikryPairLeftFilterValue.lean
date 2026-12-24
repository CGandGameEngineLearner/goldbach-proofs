import Conjectures.YesMetaSetTheory.NeemanPrikryNestedNameValues.PrikryPairInternalFilter

/-! # 复合力迫商中的原左滤子

对原合成分支的规范茎并名求值，再用地模型的日程图得到原左茎并。
左滤子是同一个力迫商中的集合，由原左偏序和该茎并确定。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

/-- Neeman 4.6.10(5),(10) 的内部回读。索引表和实际有限前缀使用同一个
    旧自然数码。结论保留合成茎并及规范地模型嵌入。 -/
theoremₛ prikry_join_left_filter_value_l (Z : M.Models ZF)
    {ω X F T B G P R X₀ F₀ T₀ P₀ L : M.Domain}
    {path leftPath : M.Domain → Prop} (hw : M.IsOmega ω)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F)
    (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F T B G)
    (branch : PrikryPath_d F T path) (order : Cond_order_d M P R P)
    (members : ∀ p, M.mem p P ↔ ∃ c C, KPair_d M p c C ∧
      PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G c C)
    (generic : Generic_d M P R P (PrikryBranchFilter_d P path))
    {split first : Nat} {cut : Nat → Nat} (g f : Nat → M.Domain) (candidate : M.Domain)
    (index prefixAt leftAt : Nat → M.Domain) (pos : Nat → Nat)
    (indexInj : Function.Injective index)
    (indexRead : ∀ a, M.mem a ω ↔ ∃ i, index i = a)
    (leftPos : ∀ i, prikryJoinTurnAt_l split cut (pos i) = .left ∧ prikryJoinLeft_l split cut (pos i) = i)
    (slot : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) L)
    (slotRead : ∀ i n, Entry_d M i n L ↔ ∃ k, index k = i ∧ index (pos k) = n)
    (prefixes : ∀ s, path s ↔ ∃ n, prefixAt n = s)
    (entries : ∀ n a, M.mem a (prefixAt n) ↔ ∃ k, k < n ∧
      KPair_d M a (index k) (prikryJoinValue_l split cut first g f candidate k))
    (leftSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X₀ F₀)
    (leftTree : Tree_d F₀ T₀) (leftBranch : PrikryPath_d F₀ T₀ leftPath)
    (leftPairs : ∀ p, M.mem p P₀ → ∃ c C, KPair_d M p c C)
    (leftPrefixes : ∀ s, leftPath s ↔ ∃ n, leftAt n = s)
    (leftLengths : ∀ n, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) (leftAt n) (index n) X₀)
    (leftEntries : ∀ n a, M.mem a (leftAt n) ↔ ∃ k, k < n ∧ KPair_d M a (index k) (g k)) :
    let U := PrikryBranchFilter_d P path
    let E := extension_l M Z P R P U
    ∃ τ h, Qval_d M P R P U τ h ∧
      ∃ e : M.Domain → E.Domain, Function.Injective e ∧
        (∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) ∧
        (∀ a, Gval_d M P R P U a (e a)) ∧
        ∃ Y H : E.Domain,
          (∀ a, E.mem (e a) Y ↔ ∃ s, leftPath s ∧ M.mem a s) ∧
          E.MemberSubset H (e P₀) ∧
          ∀ p, PrikryBranchFilter_d P₀ leftPath p ↔ E.mem (e p) H := by
  let U := PrikryBranchFilter_d P path
  let E := extension_l M Z P R P U
  let ZE := preserves_zf_l order Z generic
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨τ, h, vh, e₀, _, ground₀, readsH⟩ :=
    prikry_branch_stem_union_value_l Z hw space pair branch order members generic
  obtain ⟨b, hb⟩ := generic.inhabited
  obtain ⟨e, checks, full, inj⟩ := check_map_l order Z generic hb
  have identifies : e₀ = e := funext fun a =>
    ((gval_check_map_l order Z generic hb e checks a (e₀ a)).mp (ground₀ a)).symm
  subst e₀
  have queries i a x (code : KPair_d M a (index (pos i)) x) : E.mem (e a) h ↔ x = g i := by
    have readLeft := leftPos i
    have coord : prikryJoinValue_l split cut first g f candidate (pos i) = g i := by
      simp only [prikryJoinValue_l, readLeft.1, readLeft.2]
    constructor
    · intro ha
      obtain ⟨s, b, hs, hsB, same⟩ := (readsH (e a)).mp ha
      have ab := inj same
      subst b
      obtain ⟨n, hn⟩ := (prefixes s).mp hs
      subst s
      obtain ⟨k, _, ck⟩ := (entries n a).mp hsB
      obtain ⟨firstEq, secondEq⟩ := kpair_injective_l M code ck
      have same := indexInj firstEq
      subst k
      exact secondEq.trans coord
    · rintro rfl
      have hc : KPair_d M a (index (pos i)) (prikryJoinValue_l split cut first g f candidate (pos i)) :=
        coord.symm ▸ code
      let n := pos i + 1
      exact (readsH (e a)).mpr ⟨prefixAt n, a, (prefixes _).mpr ⟨n, rfl⟩,
        (entries n a).mpr ⟨pos i, Nat.lt_succ_self _, hc⟩, rfl⟩
  have leftIn i : M.mem (g i) X₀ := by
    obtain ⟨a, code⟩ := I.total (index i) (g i)
    have ha := (leftEntries (i + 1) a).mpr ⟨i, Nat.lt_succ_self i, code⟩
    exact (leftLengths (i + 1)).output_mem_of_pairMember ⟨a, code, ha⟩
  obtain ⟨Y, projection⟩ := prikry_join_projected_union_l Z ZE e inj full
    index (fun i => index (pos i)) g (fun i => (indexRead _).mpr ⟨i, rfl⟩) leftIn slot slotRead queries
  have readLeft a : E.mem (e a) Y ↔ ∃ s, leftPath s ∧ M.mem a s := by
    refine (projection a).trans ⟨?_, ?_⟩
    · rintro ⟨i, code⟩
      exact ⟨leftAt (i + 1), (leftPrefixes _).mpr ⟨i + 1, rfl⟩,
        (leftEntries (i + 1) a).mpr ⟨i, Nat.lt_succ_self i, code⟩⟩
    · rintro ⟨s, hs, ha⟩
      obtain ⟨n, rfl⟩ := (leftPrefixes s).mp hs
      obtain ⟨i, _, code⟩ := (leftEntries n a).mp ha
      exact ⟨i, code⟩
  have lengths n (hn : M.mem n ω) : ∃ s, leftPath s ∧ M.IsSetFunctionFromTo I s n X₀ := by
    obtain ⟨i, rfl⟩ := (indexRead n).mp hn
    exact ⟨leftAt i, (leftPrefixes _).mpr ⟨i, rfl⟩, leftLengths i⟩
  obtain ⟨H, bounded, hits⟩ :=
    prikry_filter_from_union_l Z ZE e inj full leftSpace leftTree leftBranch lengths leftPairs readLeft
  exact ⟨τ, h, vh, e, inj, full, ground₀, Y, H, readLeft, bounded, hits⟩

end YesMetaZFC.SetTheory.LargeCardinal
