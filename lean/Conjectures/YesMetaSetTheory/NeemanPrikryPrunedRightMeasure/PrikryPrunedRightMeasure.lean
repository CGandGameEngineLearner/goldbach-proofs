import Conjectures.YesMetaSetTheory.NeemanPrikryPrunedRightMeasure.PrikryPairCandidateMeasure
import Conjectures.YesMetaSetTheory.NeemanPrikrySupportedGameRankedControl.PrikrySupportCondition

/-! # 原右步的有支撑修剪

原右步的合法后继均来自同一个原后继集。若实际后继集由当前支撑计算，
且原分支的下一项留在该集，则完全延伸和该项的支撑命中排除测度一的反例。
返回的是原测度一集合，及原部分测度在该集合上的实际限制。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u v w
variable {M : Structure.{u}} {L : Structure.{v}}

private def prikry_prune_witness_body_m (positive : Bool) : Formula 1 3 :=
  Formula.forallMem .newest
    (if positive then .mem .newest (.bound 2) else .neg (.mem .newest (.bound 2)))

private theorem prikry_prune_witness_body_closed_l (positive : Bool) :
    (prikry_prune_witness_body_m positive).FreeClosed := by
  cases positive <;> exact (Formula.forallMem_freeClosed _ _).mpr ⟨rfl, rfl, rfl⟩

private theorem prikry_prune_witness_body_sat_l {N : Structure.{w}} (ρ : Env N 3)
    (positive : Bool) :
    Formula.satisfies ρ (prikry_prune_witness_body_m positive) ↔
      ∀ x, N.mem x (ρ.bound 0) → if positive then N.mem x (ρ.bound 1) else ¬ N.mem x (ρ.bound 1) := by
  cases positive <;>
    simp [prikry_prune_witness_body_m, Formula.satisfies_forallMem_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff] <;> rfl

private def prikry_prune_witness_m (positive : Bool) : Formula 1 2 :=
  Formula.existsMem (.bound 1) (prikry_prune_witness_body_m positive)

private theorem prikry_prune_witness_sat_l {N : Structure.{w}} (ρ : Env N 2) (positive : Bool) :
    Formula.satisfies ρ (prikry_prune_witness_m positive) ↔
      ∃ W, N.mem W (ρ.bound 1) ∧
        ∀ x, N.mem x W → if positive then N.mem x (ρ.bound 0) else ¬ N.mem x (ρ.bound 0) := by
  simp only [prikry_prune_witness_m, Formula.satisfies_existsMem_iff, prikry_prune_witness_body_sat_l]
  rfl

/-- 把原测度一见证选在同一个支撑的像中。返回的包含或不交仍量化目标的全部元素。 -/
private theorem prikry_prune_witness_in_range_l (j : L.Domain → M.Domain) (elementary : Pe_d j)
    (positive : Bool) {U E : L.Domain}
    (witness : ∃ W, M.mem W (j U) ∧
      ∀ x, M.mem x W → if positive then M.mem x (j E) else ¬ M.mem x (j E)) :
    ∃ W, M.mem (j W) (j U) ∧
      ∀ x, M.mem x (j W) → if positive then M.mem x (j E) else ¬ M.mem x (j E) := by
  let ρ : Env L 2 := ⟨Fin.cases E (fun _ => U), fun _ => E⟩
  have closed : (prikry_prune_witness_m positive).FreeClosed :=
    (Formula.existsMem_freeClosed _ _).mpr ⟨rfl, prikry_prune_witness_body_closed_l positive⟩
  have target := (prikry_prune_witness_sat_l (image_env_l j ρ) positive).mpr witness
  obtain ⟨W, wU, inside⟩ := (prikry_prune_witness_sat_l ρ positive).mp
    ((elementary (prikry_prune_witness_m positive) closed ρ).mpr target)
  have sourceBody := (prikry_prune_witness_body_sat_l (ρ.push W) positive).mpr inside
  have moved := (elementary (prikry_prune_witness_body_m positive)
    (prikry_prune_witness_body_closed_l positive) (ρ.push W)).mp sourceBody
  rw [image_env_push_l] at moved
  exact ⟨W, (em_member_l j elementary W U).mp wU,
    (prikry_prune_witness_body_sat_l ((image_env_l j ρ).push (j W)) positive).mp moved⟩

variable (Z : M.Models ZF) (ZL : L.Models ZF)

include ZL in
/-- 4.6.10 的一个实际右后继行在修剪后保留原测度一子载体。给定叶须
    是原树的后继，且实际分支下一项沿原支撑命中。若修剪后的整个后继集
    已经属于原容许代数，它本身也由原测度赋值为一。 -/
theoremₛ prikry_pruned_right_measure_l (j : L.Domain → M.Domain) (elementary : Pe_d j)
    {ω S s U : L.Domain} {T D B E next : M.Domain}
    (treeCut : M.MemberSubset (j S) T)
    (original : PrikrySucc_d (kp_pair_l (ZF.modelsKP Z)) (j ω) T (j s) D)
    (pruned : PrikrySucc_d (kp_pair_l (ZF.modelsKP Z)) (j ω) (j S) (j s) E)
    (measure : FilterZF.Rel_ultra_d D B (j U)) (complete : PrikryMeasureComplete_d D (j U))
    (survives : M.mem next E)
    (hit : ∀ W, M.mem (j W) (j U) → M.mem next (j W)) :
    ∃ W C V, M.mem (j W) (j U) ∧ M.mem next (j W) ∧ M.MemberSubset (j W) E ∧
      (∀ x, M.mem x (j W) → ∃ t, M.mem t (j S) ∧ Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) (j ω) t (j s) x) ∧
      FilterZF.Rel_ultra_d (j W) C V ∧ PrikryMeasureComplete_d (j W) V ∧
      (∀ A, M.mem A C ↔ M.mem A B ∧ M.MemberSubset A (j W)) ∧
      (∀ A, M.mem A V ↔ M.mem A (j U) ∧ M.MemberSubset A (j W)) ∧
      (M.mem E B → M.mem E (j U)) := by
  have ED : M.MemberSubset E D := by
    intro x xE
    obtain ⟨t, tS, ending⟩ := (pruned x).mp xE
    exact (original x).mpr ⟨t, treeCut t tS, ending⟩
  obtain ⟨e, imageE⟩ := prikry_successor_support_l ZL Z j elementary pruned
  have positive : PrikryLarge_d (j U) E := by
    rcases complete E ED with large | ⟨W, wU, outside⟩
    · exact large
    · have negative : ∃ W, M.mem W (j U) ∧
          ∀ x, M.mem x W → if false then M.mem x (j e) else ¬ M.mem x (j e) :=
        ⟨W, wU, fun x hx he => (outside x hx).2 (imageE ▸ he)⟩
      obtain ⟨w, wu, disjoint⟩ := prikry_prune_witness_in_range_l j elementary false negative
      exact (disjoint next (hit w wu) (imageE.symm ▸ survives)).elim
  obtain ⟨W, wU, sub⟩ := positive
  have inCut : ∃ W, M.mem W (j U) ∧
      ∀ x, M.mem x W → if true then M.mem x (j e) else ¬ M.mem x (j e) :=
    ⟨W, wU, fun x hx => imageE.symm ▸ sub x hx⟩
  obtain ⟨w, wu, keeps⟩ := prikry_prune_witness_in_range_l j elementary true inCut
  have wE : M.MemberSubset (j w) E := fun x hx => imageE ▸ keeps x hx
  obtain ⟨C, V, relative, full, readC, readV⟩ :=
    prikry_candidate_measure_restrict_l (ZF.modelsKP Z) measure wu complete
  exact ⟨w, C, V, wu, hit w wu, wE, fun x hx => (pruned x).mp (wE x hx),
    relative, full, readC, readV, fun eB => measure.upward (j w) E wu eB wE⟩

end YesMetaZFC.SetTheory.LargeCardinal
