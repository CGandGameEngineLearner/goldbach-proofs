import Conjectures.YesMetaSetTheory.JensenSteelRound070ActiveFamily.CoverCountableTreeRootInputs

/-! # §5.22 由原根对象编排普通代表

逐根保留按原对象索引的支撑、测试及函数图。共同低段的编号读取左根同一
原对象的三项数据，另一侧其余编号读右根。未被根使用的编号读取固定左根
对象，因此整张自然数列的测试命中可沿原行追溯。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Jbn_left_d / jbn_left_m (E₀ E₁ e i x) in M :=
  ⟪rd_entry0_sat_l(x, i, E₀) ∨ (x = e ∧
    (¬ (∃ y, rd_entry0_sat_l(y, i, E₀))) ∧ (¬ (∃ y, rd_entry0_sat_l(y, i, E₁))))⟫

private set_predicate Jbn_right_d / jbn_right_m (E₀ E₁ i x) in M :=
  ⟪rd_entry0_sat_l(x, i, E₁) ∧ (¬ (∃ y, rd_entry0_sat_l(y, i, E₀)))⟫

private set_predicate Jbn_value_d / jbn_value_m (E₀ E₁ e F₀ F₁ i v) in M :=
  ⟪(∃ x, Jbn_left_d(E₀, E₁, e, i, x) ∧ rd_entry0_sat_l(x, v, F₀)) ∨
    (∃ x, Jbn_right_d(E₀, E₁, i, x) ∧ rd_entry0_sat_l(x, v, F₁))⟫

private theoremₛ jbn_select_l {ω Hull β a Q cut X₀ X₁ H E₀ E₁ e : M.Domain}
    (roots : Js_countable_tree_root_indices_d Z ω Hull β a Q cut X₀ X₁ H E₀ E₁)
    (he : M.mem e X₀) (i : M.Domain) :
    (∃ x, M.mem x X₀ ∧ Jbn_left_d E₀ E₁ e i x) ∨
    (∃ x, M.mem x X₁ ∧ Jbn_right_d E₀ E₁ i x) := by
  classical
  by_cases li : ∃ x, Rd_entry_d x i E₀
  · obtain ⟨x, xi⟩ := li
    exact Or.inl ⟨x, (roots.left.bound_l xi).1, Or.inl xi⟩
  by_cases ri : ∃ x, Rd_entry_d x i E₁
  · obtain ⟨x, xi⟩ := ri
    exact Or.inr ⟨x, (roots.right.bound_l xi).1, xi, li⟩
  · exact Or.inl ⟨e, he, Or.inr ⟨fun _ => Iff.rfl, li, ri⟩⟩

private theoremₛ jbn_column_l {ω Hull β a Q cut X₀ X₁ H E₀ E₁ e P F₀ F₁ : M.Domain}
    (roots : Js_countable_tree_root_indices_d Z ω Hull β a Q cut X₀ X₁ H E₀ E₁)
    (he : M.mem e X₀) (f₀ : Fn0_d X₀ P F₀) (f₁ : Fn0_d X₁ P F₁) :
    ∃ F, Fn0_d ω P F ∧
      (∀ i x v, M.mem i ω → Jbn_left_d E₀ E₁ e i x → (Rd_entry_d i v F ↔ Rd_entry_d x v F₀)) ∧
      (∀ i x v, M.mem i ω → Jbn_right_d E₀ E₁ i x → (Rd_entry_d i v F ↔ Rd_entry_d x v F₁)) := by
  have left_unique {i x y : M.Domain}
      (h : Jbn_left_d E₀ E₁ e i x) (g : Jbn_left_d E₀ E₁ e i y) : x = y := by
    rcases h with h | ⟨eq, hx, _⟩
    · rcases g with g | ⟨_, hy, _⟩
      · exact roots.left_injective x y i h g
      · exact (hy ⟨x, h⟩).elim
    · rcases g with g | ⟨eq', _, _⟩
      · exact (hx ⟨y, g⟩).elim
      · exact (Z.1.eq_of_same_members x e eq).trans (Z.1.eq_of_same_members y e eq').symm
  have cross {i x y : M.Domain}
      (h : Jbn_left_d E₀ E₁ e i x) (g : Jbn_right_d E₀ E₁ i y) : False :=
    h.elim (fun h => g.2 ⟨x, h⟩) (fun h => h.2.2 ⟨y, g.1⟩)
  have left_read {i x v : M.Domain}
      (h : Jbn_left_d E₀ E₁ e i x) : Jbn_value_d E₀ E₁ e F₀ F₁ i v ↔ Rd_entry_d x v F₀ := by
    constructor
    · rintro (⟨y, hy, yv⟩ | ⟨y, hy, _⟩)
      · exact left_unique hy h ▸ yv
      · exact (cross h hy).elim
    · exact fun xv => Or.inl ⟨x, h, xv⟩
  have right_read {i x v : M.Domain}
      (h : Jbn_right_d E₀ E₁ i x) : Jbn_value_d E₀ E₁ e F₀ F₁ i v ↔ Rd_entry_d x v F₁ := by
    constructor
    · rintro (⟨_, hy, _⟩ | ⟨y, hy, yv⟩)
      · exact (cross hy h).elim
      · exact roots.right_injective y x i hy.1 h.1 ▸ yv
    · exact fun xv => Or.inr ⟨x, h, xv⟩
  obtainₛ F, fn, read := ⟪i ∈ ω ↦ v ∈ P | Jbn_value_d(E₀, E₁, e, F₀, F₁, i, v)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i _
    rcases jbn_select_l Z roots he i with ⟨x, hx, pick⟩ | ⟨x, hx, pick⟩
    · obtain_dep ⟨v, _, xv⟩ := f₀.2.1 x hx
      exact ⟨v, (left_read pick).mpr xv⟩
    · obtain_dep ⟨v, _, xv⟩ := f₁.2.1 x hx
      exact ⟨v, (right_read pick).mpr xv⟩
  case unique =>
    intro i _ v w vi wi
    rcases jbn_select_l Z roots he i with ⟨x, _, pick⟩ | ⟨x, _, pick⟩
    · exact (fn0_function_l (ZF.modelsKP Z) f₀).1.2 x v w ((left_read pick).mp vi) ((left_read pick).mp wi)
    · exact (fn0_function_l (ZF.modelsKP Z) f₁).1.2 x v w ((right_read pick).mp vi) ((right_read pick).mp wi)
  case bound =>
    intro i v _ hi
    rcases hi with ⟨_, _, hv⟩ | ⟨_, _, hv⟩
    · exact (f₀.bound_l hv).2
    · exact (f₁.bound_l hv).2
  exact ⟨F, fn0_of_function_l (ZF.modelsKP Z) fn,
    fun i x v hi pick => ((read i v).trans (and_iff_right hi)).trans (left_read pick),
    fun i x v hi pick => ((read i v).trans (and_iff_right hi)).trans (right_read pick)⟩

/-- 一个根的普通代表使用三张实际的、以根元素为输入的函数图。 -/
structure Js_countable_root_names_d (X S C U A B G : M.Domain) : Prop where
  support : Fn0_d X S A
  test : Fn0_d X C B
  graph : Fn0_d X U G

/-- 把两根各自的代表按从坍塌得到的编号放入共同列。每个用到的编号精确读回
同一个原对象的支撑、测试与函数。公共低段选择左根的代表。 -/
theoremₛ js_cover_countable_tree_names_l
    {ω Hull β a Q cut X₀ X₁ H E₀ E₁ S C U A₀ B₀ G₀ A₁ B₁ G₁ π : M.Domain}
    (roots : Js_countable_tree_root_indices_d Z ω Hull β a Q cut X₀ X₁ H E₀ E₁)
    (left : Js_countable_root_names_d X₀ S C U A₀ B₀ G₀)
    (right : Js_countable_root_names_d X₁ S C U A₁ B₁ G₁)
    (hit₀ : ∀ x a T, Rd_entry_d x a A₀ → Rd_entry_d x T B₀ →
      ∃ T', Rd_entry_d T T' π ∧ M.mem a T')
    (hit₁ : ∀ x a T, Rd_entry_d x a A₁ → Rd_entry_d x T B₁ →
      ∃ T', Rd_entry_d T T' π ∧ M.mem a T') :
    ∃ A B G, Js_countable_root_names_d ω S C U A B G ∧
      (∀ i a T, Rd_entry_d i a A → Rd_entry_d i T B → ∃ T', Rd_entry_d T T' π ∧ M.mem a T') ∧
      (∀ x i a T h, Rd_entry_d x i E₀ → Rd_entry_d i a A → Rd_entry_d i T B → Rd_entry_d i h G →
        Rd_entry_d x a A₀ ∧ Rd_entry_d x T B₀ ∧ Rd_entry_d x h G₀) ∧
      ∀ x i a T h, Rd_entry_d x i E₁ → Rd_entry_d i a A → Rd_entry_d i T B → Rd_entry_d i h G →
        (M.mem x H ∧ Rd_entry_d x a A₀ ∧ Rd_entry_d x T B₀ ∧ Rd_entry_d x h G₀) ∨
        (¬ M.mem x H ∧ Rd_entry_d x a A₁ ∧ Rd_entry_d x T B₁ ∧ Rd_entry_d x h G₁) := by
  classical
  obtain_dep ⟨_, _, _, model⟩ := roots.own₀
  obtain_dep ⟨e, he⟩ := model.1.2.1
  obtain_dep ⟨A, fA, la, ra⟩ := jbn_column_l Z roots he left.support right.support
  obtain_dep ⟨B, fB, lb, rb⟩ := jbn_column_l Z roots he left.test right.test
  obtain_dep ⟨G, fG, lg, rg⟩ := jbn_column_l Z roots he left.graph right.graph
  refine ⟨A, B, G, ⟨fA, fB, fG⟩, ?_, ?_, ?_⟩
  · intro i a T ia iT
    have hi := (fA.bound_l ia).1
    rcases jbn_select_l Z roots he i with ⟨x, _, pick⟩ | ⟨x, _, pick⟩
    · exact hit₀ x a T ((la i x a hi pick).mp ia) ((lb i x T hi pick).mp iT)
    · exact hit₁ x a T ((ra i x a hi pick).mp ia) ((rb i x T hi pick).mp iT)
  · intro x i a T h xi ia it ih
    have hi := (roots.left.bound_l xi).2
    have pick : Jbn_left_d E₀ E₁ e i x := Or.inl xi
    exact ⟨(la i x a hi pick).mp ia, (lb i x T hi pick).mp it, (lg i x h hi pick).mp ih⟩
  · intro x i a T h xi ia it ih
    have hi := (roots.right.bound_l xi).2
    by_cases hx : M.mem x H
    · obtain_dep ⟨j, _, xj⟩ := roots.left.2.1 x ((roots.low x).mp hx).2.1
      have same := (roots.indices x x j i xj xi).mpr ⟨rfl, hx⟩
      have pick : Jbn_left_d E₀ E₁ e i x := Or.inl (same ▸ xj)
      exact Or.inl ⟨hx, (la i x a hi pick).mp ia, (lb i x T hi pick).mp it, (lg i x h hi pick).mp ih⟩
    · have pick : Jbn_right_d E₀ E₁ i x := ⟨xi, fun ⟨y, yi⟩ => hx ((roots.indices y x i i yi xi).mp rfl).2⟩
      exact Or.inr ⟨hx, (ra i x a hi pick).mp ia, (rb i x T hi pick).mp it, (rg i x h hi pick).mp ih⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
