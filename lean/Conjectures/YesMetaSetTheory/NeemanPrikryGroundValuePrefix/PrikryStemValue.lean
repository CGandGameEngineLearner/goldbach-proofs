import Conjectures.YesMetaSetTheory.NeemanPrikryBranchGenericOfTail.PrikryBranchFilter
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! # Neeman 4.6.10 的同茎迫值

茎迫使一个名称取地模型值，意思是存在具有该茎的条件迫使名称等于规范名字。
规范名字可以以该条件为基点。同茎公共加强使不同基点下的取值唯一。
沿实际分支使用滤子中的决定条件，可以在任意已给前缀之后作出同一个决定。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate PrikryStemValue_d / prikry_stem_value_m (P R c τ x) in M using Z.1 :=
  ⟪∃ p ∈ P, ∃ C σ, kpair_sat_l(p, c, C) ∧ check_sat_l(p, x, σ) ∧
    eq_force_sat_l(P, R, P, p, τ, σ)⟫

include Z in
private theorem prikry_stem_ground_rebase_l {P R p q b τ x σ : M.Domain}
    (order : Cond_order_d M P R P) (name : Name_d M P τ) (hb : M.mem b P)
    (pq : Below_d M P R P p q) (pb : Entry_d M p b R) (checked : Check_d M b x σ)
    (forced : Eq_force_d M P R P q τ σ) :
    ∃ t, Check_d M p x t ∧ Eq_force_d M P R P p τ t := by
  have named := check_name_l M (check_range_l M Z) hb checked
  obtain ⟨t, ht, tn, _⟩ := zf_check_l M Z pq.1 x
  have atP := eq_force_lower_l order Z name named q p forced.1 pq forced
  have same := check_force_bases_l order Z hb pq.1 checked ht pq.1 pb (order.refl p pq.1)
  exact ⟨t, ht, eq_force_trans_l order Z name named tn atP same⟩

/-- 两个同茎的决定在原条件交上给出相同的地模型值。 -/
theoremₛ prikry_stem_value_unique_l {ω F T B G P R c τ x y : M.Domain}
    (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F T B G) (O : Cond_order_d M P R P)
    (members : ∀ p, M.mem p P ↔ ∃ s C, KPair_d M p s C ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G s C)
    (below : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ PrikryLe_d p q)
    (named : Name_d M P τ)
    (left : PrikryStemValue_d P R c τ x) (right : PrikryStemValue_d P R c τ y) : x = y := by
  obtain ⟨p, hp, C, σ, pc, checkX, fx⟩ := left
  obtain ⟨q, hq, D, t, qc, checkY, fy⟩ := right
  obtain ⟨c₀, C₀, codeP, conditionP⟩ := (members p).mp hp
  obtain ⟨c₁, C₁, codeQ, conditionQ⟩ := (members q).mp hq
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M codeP pc
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M codeQ qc
  obtain ⟨r, _, hr, _, _, rp, rq, _⟩ :=
    prikry_same_stem_refine_l Z pair members below pc qc conditionP conditionQ
  have positive : r ≠ P := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hr)
  obtain ⟨a, ca, fa⟩ := prikry_stem_ground_rebase_l Z O named hp ⟨hr, positive, rp⟩ rp checkX fx
  obtain ⟨b, cb, fb⟩ := prikry_stem_ground_rebase_l Z O named hq ⟨hr, positive, rq⟩ rq checkY fy
  have na := check_name_l M (check_range_l M Z) hr ca
  have nb := check_name_l M (check_range_l M Z) hr cb
  have equal := eq_force_trans_l O Z na named nb (eq_force_symm_l Z named na fa) fb
  exact check_force_reflect_l O Z hr ca cb (below_refl_l O hr positive) equal

/-- 两个被接受的原条件有一个公共加强，其茎延长给定的原分支前缀。 -/
theoremₛ prikry_branch_refine_prefix_l {ω X F T B G P R q b c : M.Domain}
    {path : M.Domain → Prop}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F T B G)
    (branch : PrikryPath_d F T path) (O : Cond_order_d M P R P)
    (members : ∀ p, M.mem p P ↔ ∃ s C, KPair_d M p s C ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G s C)
    (below : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ PrikryLe_d p q)
    (generic : Generic_d M P R P (PrikryBranchFilter_d P path))
    (hq : PrikryBranchFilter_d P path q) (hb : PrikryBranchFilter_d P path b)
    (hc : path c) :
    ∃ s p C, PrikryBranchFilter_d P path p ∧ KPair_d M p s C ∧
      path s ∧ M.MemberSubset c s ∧ Entry_d M p q R ∧ Entry_d M p b R := by
  obtain ⟨a, A, ha, ac⟩ := (prikry_branch_stems_l Z hw space pair branch members).mpr hc
  obtain ⟨d, hd, dq, db⟩ := generic.directed q b hq hb
  obtain ⟨p, hp, pd, pa⟩ := generic.directed d a hd ha
  have pq := O.trans p d q hp.1 hd.1 hq.1 pd dq
  have pb := O.trans p d b hp.1 hd.1 hb.1 pd db
  obtain ⟨s, C, code, hs, _⟩ := hp.2
  obtain ⟨s', C', c', A', code', ac', covers, _⟩ := ((below p a).mp pa).2.2
  obtain ⟨sameStem, sameSupport⟩ := kpair_injective_l M code' code
  subst s'
  subst C'
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M ac' ac
  exact ⟨s, p, C, hp, code, hs, covers, pq, pb⟩

/-- 若给定名称在实际泛型中取地模型值，则从任意已给原分支前缀出发，
    可以沿同一滤子找到一个决定该值的茎。决定使用此条件自己的规范名字。 -/
theoremₛ prikry_ground_value_after_prefix_l {ω X F T B G P R τ x c : M.Domain}
    {path : M.Domain → Prop}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F T B G)
    (branch : PrikryPath_d F T path) (O : Cond_order_d M P R P)
    (members : ∀ p, M.mem p P ↔ ∃ s C, KPair_d M p s C ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G s C)
    (below : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ PrikryLe_d p q)
    (generic : Generic_d M P R P (PrikryBranchFilter_d P path))
    (hc : path c) {value : (extension_l M Z P R P (PrikryBranchFilter_d P path)).Domain}
    (nameValue : Qval_d M P R P (PrikryBranchFilter_d P path) τ value)
    (groundValue : Gval_d M P R P (PrikryBranchFilter_d P path) x value) :
    ∃ s p C σ, PrikryBranchFilter_d P path p ∧ KPair_d M p s C ∧
      path s ∧ M.MemberSubset c s ∧ Check_d M p x σ ∧ Eq_force_d M P R P p τ σ := by
  obtain ⟨b, t, hb, checked, qt⟩ := groundValue
  obtain ⟨q, hq, forced⟩ := (qval_eq_l O Z generic nameValue qt).mpr rfl
  obtain ⟨s, p, C, hp, code, hs, covers, pq, pb⟩ :=
    prikry_branch_refine_prefix_l Z hw space pair branch O members below generic hq hb hc
  obtain ⟨σ, checked', forced'⟩ := prikry_stem_ground_rebase_l Z O (qval_name_l nameValue) hb.1
    ⟨hp.1, (generic.proper p hp).2, pq⟩ pb checked forced
  exact ⟨s, p, C, σ, hp, code, hs, covers, checked', forced'⟩

/-- 在原条件树取更晚原枝前缀的锥，仍得到被同一分支接受的加强。 -/
theoremₛ prikry_branch_cone_refine_l {ω X F T G P R p c C s : M.Domain}
    {path : M.Domain → Prop}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (branch : PrikryPath_d F T path)
    (members : ∀ p, M.mem p P ↔ ∃ d D, KPair_d M p d D ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G d D)
    (below : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ PrikryLe_d p q)
    (hp : PrikryBranchFilter_d P path p) (code : KPair_d M p c C)
    (hs : path s) (cs : M.MemberSubset c s) :
    ∃ q D, PrikryBranchFilter_d P path q ∧ KPair_d M q s D ∧ Entry_d M q p R := by
  obtain ⟨d, E, code', condition⟩ := (members p).mp hp.1
  obtain ⟨sameStem, sameSupport⟩ := kpair_injective_l M code' code
  subst d
  subst E
  have trace := (hp.read_l code).2
  obtain ⟨D, hD, read⟩ := PrikryCondition_d.cone_l (kp_pair_l (ZF.modelsKP Z)) Z hw space condition (trace s hs) cs
  obtain ⟨q, sq⟩ := ((kp_pair_l (ZF.modelsKP Z))).total s D
  have hq := (members q).mpr ⟨s, D, sq, hD⟩
  have qp := (below q p).mpr ⟨hq, hp.1, s, D, c, C, sq, code, cs, fun v hv => ((read v).mp hv).1⟩
  exact ⟨q, D, ⟨hq, s, D, sq, hs, fun v hv => (read v).mpr ⟨trace v hv, branch.linear s v hs hv⟩⟩,
    sq, qp⟩

/-- 已被原分支滤子接受的决定可移到任意更晚的原分支茎。同一个名称和地模型参数保持不变。 -/
theoremₛ prikry_ground_value_extend_stem_l {ω X F T G P R τ x p c C σ s : M.Domain}
    {path : M.Domain → Prop}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (branch : PrikryPath_d F T path)
    (O : Cond_order_d M P R P)
    (members : ∀ p, M.mem p P ↔ ∃ d D, KPair_d M p d D ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G d D)
    (below : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ PrikryLe_d p q)
    (name : Name_d M P τ) (hp : PrikryBranchFilter_d P path p) (code : KPair_d M p c C)
    (checked : Check_d M p x σ) (forced : Eq_force_d M P R P p τ σ)
    (hs : path s) (cs : M.MemberSubset c s) :
    ∃ q D t, PrikryBranchFilter_d P path q ∧ KPair_d M q s D ∧
      Entry_d M q p R ∧ Check_d M q x t ∧ Eq_force_d M P R P q τ t := by
  obtain ⟨q, D, hq, sq, qp⟩ := prikry_branch_cone_refine_l Z hw space branch members below hp code hs cs
  have positive : q ≠ P := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hq.1)
  obtain ⟨t, ht, force⟩ := prikry_stem_ground_rebase_l Z O name hp.1 ⟨hq.1, positive, qp⟩ qp checked forced
  exact ⟨q, D, t, hq, sq, qp, ht, force⟩

end YesMetaZFC.SetTheory.LargeCardinal
