import Conjectures.YesMetaSetTheory.SharpNondomesticBoundedCopyAgreement.TopExtenderSuccessorCopyUnique
import Conjectures.YesMetaSetTheory.SharpNondomesticBoundedCopyAgreement.TopExtenderLimitCopyRows

/-! # 原顶迭代有界复制运行的共同前段 -/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 给定原顶迭代、目标阶段表和根复制，内部图按原后继代表及原极限
    入腿逐阶段求值。不同长度的运行可用不同的后继超幂呈示。 -/
structure Nd_top_bounded_copy_d {ω c₀ : M.Domain} (history : Nd_top_prefix_family_d Z ω c₀)
    (H seed α U : M.Domain) : Prop where
  ordinal : M.IsOrdinal α
  function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) U
  domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α U
  target : ∀ i, M.mem i α → ∃ k, M.IsOrdinal k ∧ Rd_entry_d i k H
  root : ∀ t, Rd_entry_d history.root.val t U → t = seed
  copy : ∀ (i k : {i : M.Domain // M.IsOrdinal i}) t, Rd_entry_d i.val k.val H → Rd_entry_d i.val t U →
    Nd_top_payload_copy_d Z (history.stage i) (history.stage k) t
  successor : ∀ (i k i₁ k₁ : {i : M.Domain // M.IsOrdinal i}) s t, M.SuccessorOf i₁.val i.val →
    Rd_entry_d i.val k.val H → Rd_entry_d i₁.val k₁.val H →
    Rd_entry_d i.val s U → Rd_entry_d i₁.val t U →
    M.SuccessorOf k₁.val k.val ∧ Nd_top_successor_copy_row_d Z (history.stage i) (history.stage k)
      (history.stage i₁) (history.stage k₁) s t
  limit : ∀ (i k : {i : M.Domain // M.IsOrdinal i}) t, M.IsLimitOrdinal i.val → Rd_entry_d i.val k.val H → Rd_entry_d i.val t U →
    ∃ P R T, Nd_top_limit_copy_d Z ω (history.stage i).code (history.stage i).carrier
        (history.stage k).code (history.stage k).carrier P R H T t ∧
      (∀ j f, Rd_entry_d j f P ↔ M.mem j i.val ∧ history.edge j i.val f) ∧
      (∀ l g, Rd_entry_d l g R ↔ M.mem l k.val ∧ history.edge l k.val g) ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) T U i.val

private set_predicate Nd_top_copy_disagreement_d / nd_top_copy_disagreement_m (i β U V) in M using Z.1 :=
  ⟪i ∈ β ∧ ∃ s t, rd_entry0_sat_l(i, s, U) ∧ rd_entry0_sat_l(i, t, V) ∧
    ¬ s = t⟫

private theoremₛ nd_top_limit_copy_eq_l {ω c₀ H U V t t' : M.Domain}
    (history : Nd_top_prefix_family_d Z ω c₀) (i k : {i : M.Domain // M.IsOrdinal i})
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) t (history.stage i).carrier (history.stage k).carrier)
    (fn' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) t' (history.stage i).carrier (history.stage k).carrier)
    (left : ∀ x y, Rd_entry_d x y t ↔ Nd_top_limit_copy_row_d Z history i.val k.val H U x y)
    (right : ∀ x y, Rd_entry_d x y t' ↔ Nd_top_limit_copy_row_d Z history i.val k.val H V x y)
    (earlier : ∀ j s, M.mem j i.val → Rd_entry_d j s U → Rd_entry_d j s V) :
    t = t' := by
  apply (fn0_of_function_l (ZF.modelsKP Z) fn).ext_l Z.1 (fn0_of_function_l (ZF.modelsKP Z) fn')
  intro x hx
  obtain_dep ⟨y, _, xy⟩ := fn.2.2 x hx
  obtain_dep ⟨j, l, f, g, s, a, b, ji, lk, jl, js, jf, lg, ax, ab, by'⟩ := (left x y).mp xy
  exact ⟨y, xy, (right x y).mpr ⟨j, l, f, g, s, a, b, ji, lk, jl,
    earlier j s ji js, jf, lg, ax, ab, by'⟩⟩

/-- 两个内部有界运行在共同阶段取同一个图。在对象模型内分离最早分歧，
    后继使用原超幂呈示无关性，极限使用同一原入腿。 -/
theoremₛ Nd_top_bounded_copy_d.overlap_l
    {ω c₀ H seed α β U V : M.Domain} {history : Nd_top_prefix_family_d Z ω c₀}
    (left : Nd_top_bounded_copy_d Z history H seed α U)
    (right : Nd_top_bounded_copy_d Z history H seed β V) :
    ∀ i t t', Rd_entry_d i t U → Rd_entry_d i t' V → t = t' := by
  intro i t t' it it'
  apply Classical.byContradiction
  intro different
  obtainₛ D, read := ⟪j ∈ α | Nd_top_copy_disagreement_d(j, β, U, V)⟫
  have inside j (hj : M.mem j D) : M.mem j α := ((read j).mp hj).1
  have bad : M.mem i D := (read i).mpr
    ⟨(left.domain i).mpr ⟨t, it⟩, (right.domain i).mpr ⟨t', it'⟩, t, t', it, it',
      fun same => different (Z.1.eq_of_same_members t t' same)⟩
  obtain_dep ⟨j, jD, least⟩ := left.ordinal.wellOrder.least D inside ⟨i, bad⟩
  obtain_dep ⟨jα, jβ, r, r', jr, jr', unequal⟩ := (read j).mp jD
  have oj := left.ordinal.mem jα
  have earlier l (lj : M.mem l j) s s' (ls : Rd_entry_d l s U) (ls' : Rd_entry_d l s' V) :
      s = s' := by
    apply Classical.byContradiction
    intro disagree
    have lD : M.mem l D := (read l).mpr ⟨left.ordinal.transitive j jα l lj,
      right.ordinal.transitive j jβ l lj, s, s', ls, ls',
      fun same => disagree (Z.1.eq_of_same_members s s' same)⟩
    rcases least l lD with same | jl
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) j ((Z.1.eq_of_same_members j l same).symm ▸ lj)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) j (oj.transitive l lj j jl)
  obtain_dep ⟨k, ok, jk⟩ := left.target j jα
  let atJ : {i : M.Domain // M.IsOrdinal i} := ⟨j, oj⟩
  let atK : {i : M.Domain // M.IsOrdinal i} := ⟨k, ok⟩
  have copy₁ := left.copy atJ atK r jk jr
  have copy₂ := right.copy atJ atK r' jk jr'
  suffices equal : r = r' by
    exact unequal (fun x => by rw [equal])
  rcases oj.classify Z.1 with empty | ⟨m, om, succ⟩ | lim
  · have eq : j = history.root.val :=
      Z.1.eq_of_same_members j history.root.val (fun x => iff_of_false (empty x) (history.root_empty x))
    exact (left.root r (eq ▸ jr)).trans (right.root r' (eq ▸ jr')).symm
  · have mj := succ.predecessor_mem
    have mα := left.ordinal.transitive j jα m mj
    have mβ := right.ordinal.transitive j jβ m mj
    obtain_dep ⟨l, ol, ml⟩ := left.target m mα
    obtain_dep ⟨s, ms⟩ := (left.domain m).mp mα
    obtain_dep ⟨s', ms'⟩ := (right.domain m).mp mβ
    have shared := earlier m mj s s' ms ms'
    subst s'
    let atM : {i : M.Domain // M.IsOrdinal i} := ⟨m, om⟩
    let atL : {i : M.Domain // M.IsOrdinal i} := ⟨l, ol⟩
    have previous := left.copy atM atL s ml ms
    obtain ⟨targetSucc, rule⟩ := left.successor atM atL atJ atK s r succ ml jk ms jr
    have rule' := (right.successor atM atL atJ atK s r' succ ml jk ms' jr').2
    exact history.successor_copy_row_unique_l Z atM atL atJ atK succ targetSucc previous
      (fn0_of_function_l (ZF.modelsKP Z) copy₁.map.1.1) (fn0_of_function_l (ZF.modelsKP Z) copy₂.map.1.1) rule rule'
  · obtain_dep ⟨_, _, _, limit₁, in₁, out₁, cut₁⟩ := left.limit atJ atK r lim jk jr
    obtain_dep ⟨_, _, _, limit₂, in₂, out₂, cut₂⟩ := right.limit atJ atK r' lim jk jr'
    apply nd_top_limit_copy_eq_l Z history atJ atK limit₁.map.1.1 limit₂.map.1.1
      (limit₁.original_rows_l Z history in₁ out₁ cut₁)
      (limit₂.original_rows_l Z history in₂ out₂ cut₂)
    intro m s mj ms
    obtain_dep ⟨s', ms'⟩ := (right.domain m).mp (right.ordinal.transitive j jβ m mj)
    exact (earlier m mj s s' ms ms').symm ▸ ms'

/-- 切到较短长度时仍得到同一规则的运行。极限方程只查询自身之前的行。 -/
theoremₛ Nd_top_bounded_copy_d.restrict_l
    {ω c₀ H seed α β U : M.Domain} {history : Nd_top_prefix_family_d Z ω c₀}
    (run : Nd_top_bounded_copy_d Z history H seed α U)
    (ord : M.IsOrdinal β) (sub : M.MemberSubset β α) :
    ∃ V, M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) V U β ∧ Nd_top_bounded_copy_d Z history H seed β V := by
  obtain_dep ⟨V, cut⟩ := ZF.exists_restriction Z (kp_pair_l (ZF.modelsKP Z)) U β
  have old i t (it : Rd_entry_d i t V) := ((cut.2 i t).mp it).2
  have fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) V := ⟨cut.1, fun i x y ix iy => run.function.2 i x y (old i x ix) (old i y iy)⟩
  have domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) β V := fun i =>
    ⟨fun hi => ((run.domain i).mp (sub i hi)).imp fun t it => (cut.2 i t).mpr ⟨hi, it⟩,
      fun ⟨t, it⟩ => ((cut.2 i t).mp it).1⟩
  refine ⟨V, cut, ⟨ord, fn, domain, fun i hi => run.target i (sub i hi),
    fun t ht => run.root t (old _ t ht),
    fun i k t ik it => run.copy i k t ik (old _ t it),
    fun i k j l s t succ ik jl is jt => run.successor i k j l s t succ ik jl (old _ s is) (old _ t jt),
    ?_⟩⟩
  intro i k t lim ik it
  have iβ := (domain i.val).mpr ⟨t, it⟩
  obtain_dep ⟨P, R, T, copy, source, target, restricted⟩ := run.limit i k t lim ik (old _ t it)
  refine ⟨P, R, T, copy, source, target, ⟨restricted.1, fun j s => ?_⟩⟩
  exact (restricted.2 j s).trans (and_congr_right fun ji =>
    ⟨fun js => (cut.2 j s).mpr ⟨ord.transitive i.val iβ j ji, js⟩, old j s⟩)

/-- 任意较短运行就是任意较长运行的实际内部限制。 -/
theoremₛ Nd_top_bounded_copy_d.restriction_of_l
    {ω c₀ H seed α β U V : M.Domain} {history : Nd_top_prefix_family_d Z ω c₀}
    (left : Nd_top_bounded_copy_d Z history H seed α U)
    (right : Nd_top_bounded_copy_d Z history H seed β V)
    (sub : M.MemberSubset α β) :
    M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) U V α := by
  refine ⟨left.function.1, fun i t => ?_⟩
  constructor
  · intro it
    have hi := (left.domain i).mpr ⟨t, it⟩
    obtain_dep ⟨s, is⟩ := (right.domain i).mp (sub i hi)
    exact ⟨hi, (left.overlap_l Z right i t s it is).symm ▸ is⟩
  · rintro ⟨hi, it⟩
    obtain_dep ⟨s, is⟩ := (left.domain i).mp hi
    exact left.overlap_l Z right i s t is it ▸ is

end YesMetaZFC.SetTheory.LargeCardinal
