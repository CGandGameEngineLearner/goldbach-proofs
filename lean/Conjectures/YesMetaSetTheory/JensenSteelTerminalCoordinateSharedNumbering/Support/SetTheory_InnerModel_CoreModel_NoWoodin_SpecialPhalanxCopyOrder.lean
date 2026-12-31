import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_SpecialPhalanxRootRows

/-! # 特殊复制中的树序同步

Jensen–Steel 5.16、MSS 3.17。共享后继前驱和旧极限的共同共尾前驱
决定同一树序列。末端可由任一共同共尾部分确定全体严格前驱。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

structure Js_cover_copy_successor_d (T U D D' j : M.Domain) : Prop where
  predecessor : ∃ k, It_pred_d T k j ∧ It_pred_d U k j
  reflects_drop : M.mem j D' → M.mem j D

/-- 两张实际施加行的共同前驱和施加源相等性控制上方下降。
    在早根复制产生的上方行中，两个源代码相同。 -/
theoremₛ Js_phalanx_applied_step_d.copy_geometry_l
    {T Q E A K D U Q' E' A' K' D' i j k
      c b b₀ d p κ L F degree c' b' b₀' d' p' κ' L' F' degree' : M.Domain}
    (old : Js_phalanx_applied_step_d T Q E A K D i j k c b b₀ d p κ L F degree)
    (copied : Js_phalanx_applied_step_d U Q' E' A' K' D' i j k c' b' b₀' d' p' κ' L' F' degree')
    (same_source : b₀ = b → b₀' = b') :
    Js_cover_copy_successor_d T U D D' j :=
  ⟨⟨k, old.predecessor, copied.predecessor⟩,
    fun h => old.drop_iff.mpr (fun eq => copied.drop_iff.mp h (same_source eq))⟩

private theoremₛ js_cover_order_forward_l (Z : M.Models ZF) {α T i j : M.Domain}
    (order : It_order_d α T) (earlier : M.mem i j)
    (comparable : Rd_entry_d i j T ∨ Rd_entry_d j i T) : Rd_entry_d i j T := by
  rcases comparable with edge | reverse
  · exact edge
  rcases order.forward j i reverse with eq | later
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ earlier)).elim
  · have oi := order.ordinal.mem (order.bound j i reverse).2
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (oi.transitive j later i earlier)).elim

variable (Z : M.Models ZF)

private set_predicate Js_cover_copy_column_d / js_cover_copy_column_m (s T U j) in M using Z.1 :=
  ⟪j ∈ s → ∀ i, Rd_entry_d(i, j, T) ↔ Rd_entry_d(i, j, U)⟫

/-- 原表和上方表的旧树序列相同。极限列的每个前驱都在一个共同的
    更晚前驱以下，因此可以从归纳假设读回。 -/
theoremₛ js_cover_copy_order_l
    {a s T Q G E A K N L D α U Q' G' E' A' K' N' L' D' : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E A K N L D)
    (copied : Js_phalanx_tables_d Z a α U Q' G' E' A' K' N' L' D')
    (inside : M.MemberSubset s α)
    (steps : ∀ i j, M.mem j s → M.mem a j → M.SuccessorOf j i →
      Js_cover_copy_successor_d T U D D' j)
    (limits : ∀ δ, M.mem δ s → M.mem a δ → M.IsLimitOrdinal δ → ∀ i, M.mem i δ →
      ∃ j, M.mem j δ ∧ Rd_entry_d j δ T ∧ Rd_entry_d j δ U ∧ (i = j ∨ M.mem i j)) :
    ∀ i j, M.mem j s → (Rd_entry_d i j T ↔ Rd_entry_d i j U) := by
  let ρ : Env M 3 := ⟨Fin.cases s (Fin.cases T (fun _ => U)), fun _ => s⟩
  let φ : UnarySchema 3 := { code := closedₛ js_cover_copy_column_m (.bound 1) (.bound 2) (.bound 3) .newest }
  have sat j : φ.denote ρ j ↔ (M.mem j s → ∀ i, Rd_entry_d i j T ↔ Rd_entry_d i j U) := by
    change φ.denote ρ j ↔ Js_cover_copy_column_d s T U j
    exact readₛ js_cover_copy_column_sat_l Z (ρ.push j) ..
  have step j (ih : ∀ k, M.mem k j → φ.denote ρ k) : φ.denote ρ j := by
    apply (sat j).mpr
    intro hj i
    have old k (hk : M.mem k j) := (sat k).mp (ih k hk) (tree.order.ordinal.transitive j hj k hk) i
    have root (hr : M.mem j a ∨ j = a) : Rd_entry_d i j T ↔ Rd_entry_d i j U := by
      constructor
      · intro edge
        rcases tree.order.forward i j edge with eq | strict
        · subst i
          exact copied.order.refl j (inside j hj)
        · exact copied.root_order i j hr strict
      · intro edge
        rcases copied.order.forward i j edge with eq | strict
        · subst i
          exact tree.order.refl j hj
        · exact tree.root_order i j hr strict
    have oj := tree.order.ordinal.mem hj
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oj (tree.order.ordinal.mem tree.last_root) with eq | ja | aj
    · exact root (Or.inr eq)
    · exact root (Or.inl ja)
    rcases oj.classify Z.1 with empty | ⟨n, _, succ⟩ | lim
    · exact (empty a aj).elim
    · obtain_dep ⟨k, low, up⟩ := (steps n j hj aj succ).predecessor
      exact (low.2 i).trans ((or_congr Iff.rfl (old k low.1)).trans (up.2 i).symm)
    · have above x (hx : M.mem x j) :
          ∃ k, M.mem k j ∧ M.mem x k ∧ Rd_entry_d k j T ∧ Rd_entry_d k j U := by
        obtain_dep ⟨p, hp, xp⟩ := lim.2.2 x hx
        obtain_dep ⟨k, hk, low, up, pk⟩ := limits j hj aj lim p hp
        exact ⟨k, hk, pk.elim (fun eq => eq ▸ xp)
          (fun edge => (lim.1.mem hk).transitive p edge x xp), low, up⟩
      constructor
      · intro edge
        by_cases eq : i = j
        · subst i
          exact copied.order.refl j (inside j hj)
        have ij := (tree.order.forward i j edge).resolve_left eq
        obtain_dep ⟨k, hk, ik, low, up⟩ := above i ij
        have before := js_cover_order_forward_l Z tree.order ik (tree.order.chain i k j edge low)
        exact copied.order.trans i k j ((old k hk).mp before) up
      · intro edge
        by_cases eq : i = j
        · subst i
          exact tree.order.refl j hj
        have ij := (copied.order.forward i j edge).resolve_left eq
        obtain_dep ⟨k, hk, ik, low, up⟩ := above i ij
        have before := js_cover_order_forward_l Z copied.order ik (copied.order.chain i k j edge up)
        exact tree.order.trans i k j ((old k hk).mpr before) low
  intro i j hj
  exact (sat j).mp (ZF.mem_ind_l M Z (kp_pair_l (ZF.modelsKP Z)) φ ρ step j) hj i

include Z in
/-- 给定两树在旧列上的同步，共同共尾部分随全枝的向下闭包扩展。
    上方新极限的严格前驱恰好是同一原枝的指标。 -/
theoremₛ js_cover_copy_limit_branch_l
    {s α T U b : M.Domain}
    (lower : It_order_d s T) (upper : It_order_d α U)
    (limit : M.IsLimitOrdinal s) (branch : It_branch_d s T b)
    (sync : ∀ i j, M.mem j s → (Rd_entry_d i j T ↔ Rd_entry_d i j U))
    (selected : ∀ i, M.mem i s →
      ∃ j, M.mem j b ∧ Rd_entry_d j s U ∧ (i = j ∨ M.mem i j)) :
    ∀ i, M.mem i b ↔ M.mem i s ∧ Rd_entry_d i s U := by
  have above i (hi : M.mem i s) : ∃ j, M.mem j b ∧ Rd_entry_d j s U ∧ M.mem i j := by
    obtain_dep ⟨p, hp, ip⟩ := limit.2.2 i hi
    obtain_dep ⟨j, hj, js, pj⟩ := selected p hp
    exact ⟨j, hj, js, pj.elim (fun eq => eq ▸ ip)
      (fun edge => (limit.1.mem (branch.subset j hj)).transitive p edge i ip)⟩
  intro i
  constructor
  · intro hi
    have his := branch.subset i hi
    obtain_dep ⟨j, hj, js, ij⟩ := above i his
    have forward := js_cover_order_forward_l Z lower ij (branch.chain i j hi hj)
    exact ⟨his, upper.trans i j s ((sync i j (branch.subset j hj)).mp forward) js⟩
  · rintro ⟨his, isEdge⟩
    obtain_dep ⟨j, hj, js, ij⟩ := above i his
    have forward := js_cover_order_forward_l Z upper ij (upper.chain i j s isEdge js)
    exact branch.down i j ((sync i j (branch.subset j hj)).mpr forward) hj

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
