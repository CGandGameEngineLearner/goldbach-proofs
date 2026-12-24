import Conjectures.YesMetaSetTheory.NeemanPrikryNestedNameValues.PrikryPairSchedule
import Conjectures.YesMetaSetTheory.NeemanPrikryStemBound.PrikryStemUnion

/-! # 从复合泛型的规范茎并名回读两枝

用同一复合枝的内部有限函数图给规范名赋权。左枝、候选四元组和右尾
的查询由合成日程选出，查询的对象属于实际名称商。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 4.6.10(10) 的茎并名解码。有限图按原内部自然数编码，候选项与右尾分开读取。 -/
theorem prikry_join_stem_union_read_l {ω X F T B G P R : M.Domain}
    {path : M.Domain → Prop} (hw : M.IsOmega ω)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F T B G)
    (branch : PrikryPath_d F T path) (O : Cond_order_d M P R P)
    (members : ∀ p, M.mem p P ↔ ∃ c C, KPair_d M p c C ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G c C)
    (generic : Generic_d M P R P (PrikryBranchFilter_d P path))
    {split first : Nat} {cut : Nat → Nat} (start : split ≤ cut 0) (gap : ∀ i, cut i < cut (i + 1))
    (g f : Nat → M.Domain) (candidate : M.Domain)
    (index prefixAt : Nat → M.Domain) (indexInj : Function.Injective index)
    (prefixes : ∀ s, path s ↔ ∃ n, prefixAt n = s)
    (entries : ∀ n a, M.mem a (prefixAt n) ↔ ∃ k, k < n ∧
      KPair_d M a (index k) (prikryJoinValue_l split cut first g f candidate k)) :
    let H := PrikryBranchFilter_d P path
    ∃ τ h, Qval_d M P R P H τ h ∧
      ∃ (e : M.Domain → Name_quot_l M P R P H) (p q : Nat → Nat),
        Function.Injective e ∧ (∀ a, Gval_d M P R P H a (e a)) ∧
        (∀ i a x, KPair_d M a (index (p i)) x → (e a ∈ h ↔ x = g i)) ∧
        (∀ i a x, KPair_d M a (index (q i)) x → (e a ∈ h ↔ x = f (first + i))) ∧
        (∀ a x, KPair_d M a (index split) x → (e a ∈ h ↔ x = candidate)) := by
  let H := PrikryBranchFilter_d P path
  obtain ⟨τ, h, value, e, injective, ground, read⟩ :=
    prikry_branch_stem_union_value_l Z hw space pair branch O members generic
  have query k a x (code : KPair_d M a (index k) x) :
      e a ∈ h ↔ x = prikryJoinValue_l split cut first g f candidate k := by
    constructor
    · intro member
      obtain ⟨s, b, hs, hb, ea⟩ := (read (e a)).mp member
      have eq := injective ea
      subst b
      obtain ⟨n, hn⟩ := (prefixes s).mp hs
      subst s
      obtain ⟨j, _, code'⟩ := (entries n a).mp hb
      obtain ⟨ij, out⟩ := kpair_injective_l M code code'
      have same : k = j := indexInj ij
      exact same.symm ▸ out
    · intro same
      subst x
      exact (read (e a)).mpr ⟨prefixAt (k + 1), a, (prefixes _).mpr ⟨k + 1, rfl⟩,
        (entries (k + 1) a).mpr ⟨k, Nat.lt_succ_self k, code⟩, rfl⟩
  obtain ⟨p, q, left, right, pick⟩ :=
    prikry_join_decodes_l (first := first) (g := g) (f := f) (candidate := candidate) start gap
  refine ⟨τ, h, value, e, p, q, injective, ground, ?_, ?_, ?_⟩
  · intro i a x code
    rw [query (p i) a x code, (left i).2.2]
  · intro i a x code
    rw [query (q i) a x code, (right i).2.2.2]
  · intro a x code
    rw [query split a x code, pick]

end YesMetaZFC.SetTheory.LargeCardinal
