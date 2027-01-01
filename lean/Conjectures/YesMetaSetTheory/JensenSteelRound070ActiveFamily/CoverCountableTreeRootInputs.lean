import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxTablesPrefix
import YesMetaZFC.SetTheory.Card.CountablePair

/-! # §5.22 坍塌坏树的两根编号

在同一个可数坍塌中，从原模型列读取两根，从给定的公共低段截点分离两根共有的元素。
公共低段使用相同编号，右根其余项使用不同的标签。每根的原对象都能
从编号唯一恢复。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Jbt_tag_d / jbt_tag_m (H z o Code x i) in M :=
  ⟪∃ t p, ((x ∈ H ∧ t = z) ∨ (x ∉ H ∧ t = o)) ∧
    kpair0_sat_l(p, t, x) ∧ rd_entry0_sat_l(p, i, Code)⟫

private theoremₛ jbt_number_root_l {ω Hull W Code X H z o : M.Domain}
    (square : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) W ω Hull) (code : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) Code W ω)
    (inside : M.MemberSubset X Hull) (hz : M.mem z ω) (ho : M.mem o ω) :
    ∃ E, Fn0_d X ω E ∧ ∀ x i, Rd_entry_d x i E ↔ M.mem x X ∧ Jbt_tag_d H z o Code x i := by
  classical
  obtainₛ E, fn, read := ⟪x ∈ X ↦ i ∈ ω | Jbt_tag_d(H, z, o, Code, x, i)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x hx
    have number t (ht : M.mem t ω) (tag : (M.mem x H ∧ t = z) ∨ (¬ M.mem x H ∧ t = o)) :
        ∃ i, Jbt_tag_d H z o Code x i := by
      obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total t x
      obtain_dep ⟨i, _, pi⟩ := code.1.2.2 p ((square p).mpr ⟨t, ht, x, inside x hx, pair⟩)
      refine ⟨i, t, p, ?_, pair, pi⟩
      rcases tag with ⟨hxH, rfl⟩ | ⟨hxH, rfl⟩
      · exact Or.inl ⟨hxH, fun _ => Iff.rfl⟩
      · exact Or.inr ⟨hxH, fun _ => Iff.rfl⟩
    by_cases xH : M.mem x H
    · exact number z hz (Or.inl ⟨xH, rfl⟩)
    · exact number o ho (Or.inr ⟨xH, rfl⟩)
  case unique =>
    intro x _ i j hi hj
    obtain_dep ⟨t, p, tag, pair, pi⟩ := hi
    obtain_dep ⟨s, q, tag', pair', qj⟩ := hj
    have eq : t = s := by
      rcases tag with ⟨inH, tz⟩ | ⟨out, tOne⟩ <;> rcases tag' with ⟨inH', sz⟩ | ⟨out', so⟩
      · exact (Z.1.eq_of_same_members t z tz).trans (Z.1.eq_of_same_members s z sz).symm
      · exact (out' inH).elim
      · exact (out inH').elim
      · exact (Z.1.eq_of_same_members t o tOne).trans (Z.1.eq_of_same_members s o so).symm
    subst s
    have same := kpair_unique_l M Z.1 pair pair'
    exact code.1.1.2 p i j pi (same.symm ▸ qj)
  case bound =>
    intro x i _ hi
    obtain_dep ⟨_, _, _, _, pi⟩ := hi
    exact code.1.output_mem_of_pairMember pi
  exact ⟨E, fn0_of_function_l (ZF.modelsKP Z) fn, read⟩

/-- 编号来自同一个实际配对单射。两个编号在且仅在同一个公共低段元素上相等。 -/
structure Js_countable_tree_root_indices_d (ω Hull β a Q δ X₀ X₁ H E₀ E₁ : M.Domain) : Prop where
  own₀ : ∃ c R, Rd_entry_d β c Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c X₀ R
  own₁ : ∃ c R, Rd_entry_d a c Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c X₁ R
  in_hull₀ : M.mem X₀ Hull
  in_hull₁ : M.mem X₁ Hull
  low : ∀ x, M.mem x H ↔ M.mem x δ ∧ M.mem x X₀ ∧ M.mem x X₁
  left : Fn0_d X₀ ω E₀
  right : Fn0_d X₁ ω E₁
  left_injective : ∀ x y i, Rd_entry_d x i E₀ → Rd_entry_d y i E₀ → x = y
  right_injective : ∀ x y i, Rd_entry_d x i E₁ → Rd_entry_d y i E₁ → x = y
  indices : ∀ x y i j, Rd_entry_d x i E₀ → Rd_entry_d y j E₁ →
    (i = j ↔ x = y ∧ M.mem y H)

/-- 从同一可数坍塌的模型列构造两根及确切的公共低段。 -/
theoremₛ js_cover_countable_tree_root_indices_l
    {ω Hull β a α T Q G E A K N L D δ : M.Domain}
    (hw : M.IsOmega ω) (hull : M.TransitiveSet Hull) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) Hull ω)
    (tree : Js_phalanx_tables_d Z a α T Q G E A K N L D) (prior : M.mem β a)
    (hQ : M.mem Q Hull) (models : ∀ i c, Rd_entry_d i c Q → ∃ X R, Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) :
    ∃ X₀ X₁ H E₀ E₁, Js_countable_tree_root_indices_d Z ω Hull β a Q δ X₀ X₁ H E₀ E₁ := by
  obtain_dep ⟨c₀, row₀⟩ := (tree.model_domain β).mp (tree.order.ordinal.transitive a tree.last_root β prior)
  obtain_dep ⟨c₁, row₁⟩ := (tree.model_domain a).mp tree.last_root
  obtain_dep ⟨X₀, R₀, model₀⟩ := models β c₀ row₀
  obtain_dep ⟨X₁, R₁, model₁⟩ := models a c₁ row₁
  have x₀H := (model₀.1.1.mem_l M hull (rd_entry_transitive_l hull hQ row₀).2).1
  have x₁H := (model₁.1.1.mem_l M hull (rd_entry_transitive_l hull hQ row₁).2).1
  obtainₛ H, low := ⟪x ∈ δ | x ∈ X₀ ∧ x ∈ X₁⟫
  obtain_dep ⟨o, ⟨z, _, zo⟩, ho⟩ := hw.exists_ordinalOne_mem
  have hz := hw.transitive (ZF.modelsKP Z) o ho z zo.predecessor_mem
  have zoNe : z ≠ o := fun eq =>
    (hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.irrefl o ho (eq ▸ zo.predecessor_mem)
  obtainₛ W, square := ⟪ω × Hull⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ Id, identity := ⟪idₛ(ω)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨Code, code⟩ := ZF.countable_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw ⟨Id, identity.1⟩ small square
  obtain_dep ⟨E₀, left, read₀⟩ := jbt_number_root_l Z (H := X₀) square code (hull X₀ x₀H) hz ho
  obtain_dep ⟨E₁, right, read₁⟩ := jbt_number_root_l Z (H := H) square code (hull X₁ x₁H) hz ho
  have sees {X J F : M.Domain}
      (read : ∀ x i, Rd_entry_d x i F ↔ M.mem x X ∧ Jbt_tag_d J z o Code x i)
      (x y i : M.Domain) (xi : Rd_entry_d x i F) (yi : Rd_entry_d y i F) : x = y := by
    obtain_dep ⟨_, t, p, _, pair, pi⟩ := (read x i).mp xi
    obtain_dep ⟨_, s, q, _, pair', qi⟩ := (read y i).mp yi
    have same := code.2 p q i pi qi
    exact (kpair_injective_l M pair (same.symm ▸ pair')).2
  refine ⟨X₀, X₁, H, E₀, E₁,
    ⟨⟨c₀, R₀, row₀, model₀⟩, ⟨c₁, R₁, row₁, model₁⟩, x₀H, x₁H, low, left, right,
      sees read₀, sees read₁, ?_⟩⟩
  intro x y i j xi yj
  obtain_dep ⟨hx, t, p, tp, pair, pi⟩ := (read₀ x i).mp xi
  obtain_dep ⟨_, s, q, sq, pair', qj⟩ := (read₁ y j).mp yj
  have tz : t = z := tp.elim (fun h => Z.1.eq_of_same_members t z h.2) (fun h => (h.1 hx).elim)
  constructor
  · intro ij
    have same := code.2 p q i pi (ij.symm ▸ qj)
    obtain ⟨ts, xy⟩ := kpair_injective_l M pair (same.symm ▸ pair')
    refine ⟨xy, sq.elim And.left (fun h => ?_)⟩
    have so := Z.1.eq_of_same_members s o h.2
    exact (zoNe (tz.symm.trans (ts.trans so))).elim
  · rintro ⟨xy, yH⟩
    have sz : s = z := sq.elim (fun h => Z.1.eq_of_same_members s z h.2) (fun h => (h.1 yH).elim)
    subst y
    subst t
    subst s
    have same := kpair_unique_l M Z.1 pair pair'
    exact code.1.1.2 p i j pi (same.symm ▸ qj)

/-- 一个公共名字在普通代表的两列中读取相同的支撑和同一函数。 -/
theoremₛ Js_countable_tree_root_indices_d.same_rows_l
    {ω Hull β a Q δ X₀ X₁ H E₀ E₁ S U A G : M.Domain}
    (roots : Js_countable_tree_root_indices_d Z ω Hull β a Q δ X₀ X₁ H E₀ E₁)
    (supports : Fn0_d ω S A) (graphs : Fn0_d ω U G) :
    ∀ x, M.mem x H → ∀ i j b c h e,
      Rd_entry_d x i E₀ → Rd_entry_d x j E₁ → Rd_entry_d i b A → Rd_entry_d j c A →
      Rd_entry_d i h G → Rd_entry_d j e G → b = c ∧ h = e := by
  intro x hx i j b c h e xi xj ib jc ih je
  have same := (roots.indices x x i j xi xj).mpr ⟨rfl, hx⟩
  subst j
  exact ⟨(fn0_function_l (ZF.modelsKP Z) supports).1.2 i b c ib jc, (fn0_function_l (ZF.modelsKP Z) graphs).1.2 i h e ih je⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
