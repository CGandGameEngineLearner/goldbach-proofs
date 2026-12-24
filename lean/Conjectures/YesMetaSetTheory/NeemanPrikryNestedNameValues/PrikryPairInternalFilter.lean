import Conjectures.YesMetaSetTheory.NeemanPrikryNestedNameValues.PrikryPairStemRead

/-! # 内部恢复复合茎并的投影滤子

用原地模型的定位图读取同一个复合茎并值。投影结果是扩张内部集合，
可用原偏序分离整条分支的实际接受集。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 在同一有限树上，任意节点是分支前缀当且仅当它的每条图记录
    都出现在分支的某个前缀中。反向选定与该节点同长度的原前缀。 -/
theorem prikry_path_of_union_l (Z : M.Models ZF) {ω X F T : M.Domain}
    {path : M.Domain → Prop}
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F)
    (tree : Tree_d F T) (branch : PrikryPath_d F T path)
    (lengths : ∀ n, M.mem n ω → ∃ s, path s ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X) :
    ∀ s, path s ↔ M.mem s T ∧
      ∀ a, M.mem a s → ∃ t, path t ∧ M.mem a t := by
  let I := kp_pair_l (ZF.modelsKP Z)
  intro s
  refine ⟨fun hs => ⟨branch.nodes s hs, fun a ha => ⟨s, hs, ha⟩⟩, ?_⟩
  rintro ⟨sT, cover⟩
  have sF := tree.1 s sT
  obtain ⟨n, nω, fn⟩ := (space s).mp sF
  obtain ⟨d, hd, df⟩ := lengths n nω
  apply branch.initial d s hd sF
  intro a ha
  obtain ⟨t, ht, entryT⟩ := cover a ha
  rcases branch.linear t d ht hd with td | dt
  · exact td a entryT
  · obtain ⟨i, x, ax⟩ := fn.1.1 a ha
    have ix : M.PairMember I i x s := ⟨a, ax, ha⟩
    obtain ⟨y, _, b, byCode, bd⟩ := df.2.2 i (fn.input_mem_of_pairMember ix)
    obtain ⟨m, _, tf⟩ := (space t).mp (tree.1 t (branch.nodes t ht))
    have same := tf.1.2 i x y ⟨a, ax, entryT⟩ ⟨b, byCode, dt b bd⟩
    subst y
    exact I.unique byCode ax ▸ bd

/-- 只用原地模型的定位图在目标 ZF 模型中形成完整投影图。目标中的原图
    对依同一规范嵌入识别，目标茎并按给定原位读取。 -/
theoremₛ prikry_join_projected_union_l (Z : M.Models ZF) (W : N.Models ZF)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ω X L : M.Domain} {h : N.Domain}
    (sourceIndex targetIndex g : Nat → M.Domain)
    (indexIn : ∀ n, M.mem (sourceIndex n) ω) (valuesIn : ∀ n, M.mem (g n) X)
    (slots : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) L)
    (slotRead : ∀ i n, Entry_d M i n L ↔ ∃ k, sourceIndex k = i ∧ targetIndex k = n)
    (queries : ∀ k a x, KPair_d M a (targetIndex k) x → (N.mem (e a) h ↔ x = g k)) :
    ∃ Y : N.Domain, ∀ a, N.mem (e a) Y ↔ ∃ k, KPair_d M a (sourceIndex k) (g k) := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ D, product := ⟪ω × X⟫ using I
  let imageD := e D
  let imageL := e L
  obtainₛ Y, read := ⟪a ∈ imageD | ∃ i x n b,
    KPair_d(a, i, x) ∧ entry_sat_l(i, n, imageL) ∧ KPair_d(b, n, x) ∧ b ∈ h⟫
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  refine ⟨Y, fun a => (read (e a)).trans ?_⟩
  constructor
  · rintro ⟨aD, i, x, n, b, code, lookup, projected, wanted⟩
    obtain ⟨i₀, hi, x₀, hx, old⟩ := (product a).mp (mem.mp aD)
    obtain ⟨eqI, eqX⟩ := kpair_injective_l N code (image_kpair_l e full old)
    subst i x
    obtain ⟨i, n₀, edge, eqI, eqN⟩ := (image_entries_l e full slots.1 (e i₀) n).mp lookup
    have same := inj eqI
    subst i n
    obtain ⟨k, ki, kn⟩ := (slotRead i₀ n₀).mp edge
    subst i₀ n₀
    obtain ⟨b₀, oldPair⟩ := I.total (targetIndex k) x₀
    have same := kpair_unique_l N W.1 projected (image_kpair_l e full oldPair)
    have value := (queries k b₀ x₀ oldPair).mp (same ▸ wanted)
    exact ⟨k, value ▸ old⟩
  · rintro ⟨k, old⟩
    obtain ⟨b, pb⟩ := I.total (targetIndex k) (g k)
    have edge := (slotRead (sourceIndex k) (targetIndex k)).mpr ⟨k, rfl, rfl⟩
    have moved := (image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) W.1
      (sourceIndex k) (targetIndex k) L).mp edge
    exact ⟨mem.mpr ((product a).mpr ⟨sourceIndex k, indexIn k, g k, valuesIn k, old⟩),
      e (sourceIndex k), e (g k), e (targetIndex k), e b, image_kpair_l e full old, moved,
      image_kpair_l e full pb, (queries k b (g k) pb).mpr rfl⟩

/-- 由同一投影图构造实际分支前缀集和整个原接受集。接受条件必须用其原
    茎和条件树通过全部分支前缀检验。 -/
theoremₛ prikry_filter_from_union_l (Z : M.Models ZF) (W : N.Models ZF)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ω X F T P : M.Domain} {h : N.Domain} {path : M.Domain → Prop}
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F)
    (tree : Tree_d F T) (branch : PrikryPath_d F T path)
    (lengths : ∀ n, M.mem n ω → ∃ s, path s ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X)
    (pairs : ∀ p, M.mem p P → ∃ c C, KPair_d M p c C)
    (reads : ∀ a, N.mem (e a) h ↔ ∃ t, path t ∧ M.mem a t) :
    ∃ H : N.Domain, N.MemberSubset H (e P) ∧
      ∀ p, PrikryBranchFilter_d P path p ↔ N.mem (e p) H := by
  let imageT := e T
  obtainₛ A, abranch := ⟪s ∈ imageT | ∀ a ∈ s, a ∈ h⟫
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  have atBranch s : N.mem (e s) A ↔ path s := by
    refine (abranch (e s)).trans ((prikry_path_of_union_l Z space tree branch lengths s).trans ?_).symm
    constructor
    · rintro ⟨sT, covered⟩
      refine ⟨mem.mpr sT, fun v hv => ?_⟩
      obtain ⟨a, ha, rfl⟩ := (full s v).mp hv
      exact (reads a).mpr (covered a ha)
    · rintro ⟨sT, covered⟩
      exact ⟨mem.mp sT, fun a ha => (reads a).mp (covered (e a) (mem.mpr ha))⟩
  let imageP := e P
  obtainₛ H, hH := ⟪p ∈ imageP | ∃ c C, KPair_d(p, c, C) ∧ c ∈ A ∧ ∀ t ∈ A, t ∈ C⟫
  refine ⟨H, fun p hp => ((hH p).mp hp).1, ?_⟩
  intro p
  constructor
  · rintro ⟨pP, c, C, code, hc, agrees⟩
    refine (hH (e p)).mpr ⟨mem.mpr pP, e c, e C, image_kpair_l e full code, (atBranch c).mpr hc, ?_⟩
    intro y hy
    obtain ⟨t, _, rfl⟩ := (full T y).mp ((abranch y).mp hy).1
    exact mem.mpr (agrees t ((atBranch t).mp hy))
  · intro hp
    obtain ⟨pP, c, C, code, hc, agrees⟩ := (hH (e p)).mp hp
    obtain ⟨d, D, source⟩ := pairs p (mem.mp pP)
    obtain ⟨stemEq, treeEq⟩ := kpair_injective_l N code (image_kpair_l e full source)
    subst c C
    exact ⟨mem.mp pP, d, D, source, (atBranch d).mp hc,
      fun t ht => mem.mp (agrees (e t) ((atBranch t).mpr ht))⟩

end YesMetaZFC.SetTheory.LargeCardinal
