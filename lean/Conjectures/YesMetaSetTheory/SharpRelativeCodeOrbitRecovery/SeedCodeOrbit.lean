import Conjectures.YesMetaSetTheory.SharpRelativeMeasuredSeedClassShift.SeedCodeStageCoherence
import YesMetaZFC.SetTheory.DependentChoice

/-! # 原相对层图上的生成元轨道 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Relative
universe u
variable {M : Structure.{u}} {Z : M.Models ZF}

namespace SharpSeedCodeStage_m
variable {ω B T Δ S α : M.Domain} (stage : SharpSeedCodeStage_m Z ω B T Δ S α)

/-- 将原项商的同一坍塌值作为全相对类的元素。 -/
noncomputable def termInClass_m (t : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B α T) : ((fun S : M.Domain => la_model_l S (ZF.models_kpi_l Z)) S).Domain :=
  let x := stage.collapse (stage.quotient.term t)
  ⟨x.val, stage.height, stage.U, ⟨stage.layer.height, stage.layer.level⟩, x.property⟩

/-- 全类图在原层上的实际边逐项实现原重编号。 -/
theoremₛ term_action_l {j : ((fun S : M.Domain => la_model_l S (ZF.models_kpi_l Z)) S).Domain → ((fun S : M.Domain => la_model_l S (ZF.models_kpi_l Z)) S).Domain}
    (read : ∀ x y : ((fun S : M.Domain => la_model_l S (ZF.models_kpi_l Z)) S).Domain, Rd_entry_d x.val y.val stage.graph → j x = y)
    (t : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B α T) :
    j (stage.termInClass_m t) = stage.termInClass_m (bl_rename_m Z stage.next t) := by
  apply read
  change Rd_entry_d (stage.collapse (stage.quotient.term t)).val
    (stage.collapse (stage.quotient.term (bl_rename_m Z stage.next t))).val stage.graph
  rw [← stage.action t]
  exact stage.graphRead (stage.quotient.term t)

/-- 指定生成元的指标从原后继表反复读取。 -/
def orbitIndex_m (start : (fun X : M.Domain => {x // M.mem x X}) α) : Nat → (fun X : M.Domain => {x // M.mem x X}) α :=
  Nat.rec start (fun _ i => stage.next i)

/-- 轨道点是原生成元的实际坍塌值。 -/
noncomputable def orbitPoint_m (start : (fun X : M.Domain => {x // M.mem x X}) α) (n : Nat) : ((fun S : M.Domain => la_model_l S (ZF.models_kpi_l Z)) S).Domain :=
  stage.termInClass_m (.gen (.inr (stage.orbitIndex_m start n)))

/-- 在 M 内沿原层图递推。每一行给出同一个全类 j 的真实后继，
    并保留长商中初始生成元的后继指标。 -/
theoremₛ orbit_graph_l (hw : M.IsOmega ω) (standard : Omega_std_d ω) (start : (fun X : M.Domain => {x // M.mem x X}) α)
    {j : ((fun S : M.Domain => la_model_l S (ZF.models_kpi_l Z)) S).Domain → ((fun S : M.Domain => la_model_l S (ZF.models_kpi_l Z)) S).Domain}
    (read : ∀ x y : ((fun S : M.Domain => la_model_l S (ZF.models_kpi_l Z)) S).Domain, Rd_entry_d x.val y.val stage.graph → j x = y) :
    ∃ O, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) O ω stage.U ∧ M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) O ω ∧
      (∀ n i, Num_d n i → Rd_entry_d i (stage.orbitPoint_m start n).val O) ∧
      (∀ n, j (stage.orbitPoint_m start n) = stage.orbitPoint_m start (n + 1)) ∧
      ∀ b : (fun X : M.Domain => {x // M.mem x X}) B, j (stage.termInClass_m (.gen (.inl b))) = stage.termInClass_m (.gen (.inl b)) := by
  let index := stage.orbitIndex_m start
  let v := stage.orbitPoint_m start
  have move (n : Nat) : j (v n) = v (n + 1) :=
    stage.term_action_l read (.gen (.inr (index n)))
  have localNext (n : Nat) : Rd_entry_d (v n).val (v (n + 1)).val stage.graph := by
    change Rd_entry_d (stage.collapse (stage.quotient.term (.gen (.inr (index n))))).val
      (stage.collapse (stage.quotient.term (.gen (.inr (stage.next (index n)))))).val stage.graph
    have edge := stage.graphRead (stage.quotient.term (.gen (.inr (index n))))
    rw [stage.action] at edge
    exact edge
  have startU : M.mem (v 0).val stage.U :=
    (stage.collapse (stage.quotient.term (.gen (.inr start)))).property
  obtain ⟨O, graph, first, next⟩ := ZFC.iterate_l (kp_pair_l (ZF.modelsKP Z)) Z hw stage.layer.graph startU
  have rows : ∀ n i, Num_d n i → Rd_entry_d i (v n).val O := by
    intro n
    induction n with
    | zero => intro i ni; exact first i ni
    | succ n ih =>
      intro i ni
      obtain ⟨h, nh, step⟩ := ni
      obtain ⟨x, _, ix⟩ := graph.2.2 i (num_mem_l Z.1 hw (show Num_d (n + 1) i from ⟨h, nh, step⟩))
      have eq := stage.layer.graph.1.2 (v n).val x (v (n + 1)).val
        (next h i (v n).val x step (ih h nh) ix) (localNext n)
      exact eq ▸ ix
  have ordinal (n : Nat) : M.IsOrdinal (v n).val := stage.generatorOrdinal (index n)
  have order {a b : Nat} (lt : a < b) : M.mem (v a).val (v b).val := by
    induction b with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ b ih =>
      have step : M.mem (v b).val (v (b + 1)).val :=
        stage.generatorIncreasing (index b) (stage.next (index b)) (stage.nextSpec (index b)).predecessor_mem
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | below
      · exact eq.symm ▸ step
      · exact (ordinal (b + 1)).transitive _ step _ (ih below)
  have naturalRow {i x : M.Domain} (ix : Rd_entry_d i x O) :
      ∃ n, Num_d n i ∧ x = (v n).val := by
    obtain ⟨n, ni⟩ := standard i (graph.input_mem_of_pairMember ix)
    exact ⟨n, ni, graph.1.2 i x (v n).val ix (rows n i ni)⟩
  refine ⟨O, graph, ⟨⟨⟨hw.isOrdinal (ZF.modelsKP Z), graph.1, graph.2.1⟩, ?_⟩, ?_⟩, rows, move, ?_⟩
  · intro i _ x ix
    obtain ⟨n, _, rfl⟩ := naturalRow ix
    exact ordinal n
  · intro i _ k _ ik x y ix ky
    obtain ⟨a, na, rfl⟩ := naturalRow ix
    obtain ⟨b, nb, rfl⟩ := naturalRow ky
    exact order ((num_lt_iff_l (ZF.modelsKP Z) na nb).mp ik)
  · intro b
    exact stage.term_action_l read (.gen (.inl b))

end SharpSeedCodeStage_m
end YesMetaZFC.SetTheory.InnerModel
