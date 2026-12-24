import Conjectures.YesMetaSetTheory.NeemanPrikryBranchRefinement.PrikryMeasure
import YesMetaZFC.Model.Forcing.Embedding.Rank

/-! # Neeman 4.6.10 的候选后继测度

在切点先确认候选后继集具有测度一，再将同一个容许代数和超滤限制到
该集。对有旧模型原像的测度一测试，原种子的测度等式给出实际候选项。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Model.Forcing.Internal

universe u v
variable {M : Structure.{u}}

/-- 测度一的确认集保留相对超滤和完全延伸。限制后的测试保持原测度一见证。 -/
theoremₛ prikry_candidate_measure_restrict_l (k : M.Models KP) {D B U E : M.Domain}
    (measure : FilterZF.Rel_ultra_d D B U) (confirmed : M.mem E U)
    (complete : PrikryMeasureComplete_d D U) :
    ∃ C V, FilterZF.Rel_ultra_d E C V ∧ PrikryMeasureComplete_d E V ∧
      (∀ A, M.mem A C ↔ M.mem A B ∧ M.MemberSubset A E) ∧
      (∀ A, M.mem A V ↔ M.mem A U ∧ M.MemberSubset A E) := by
  obtainₛ C, readC := ⟪A ∈ B | A ⊆ E⟫
  obtainₛ V, readV := ⟪A ∈ U | A ⊆ E⟫
  have EB := measure.admissible E confirmed
  have ED := measure.base.bounds E confirmed
  have EE : M.MemberSubset E E := fun _ h => h
  have cutInter {A F J : M.Domain} (a : M.mem A U) (f : M.mem F U) (j : M.mem J B)
      (inter : ∀ x, M.mem x J ↔ M.mem x A ∧ M.mem x F) : M.mem J U := by
    obtain ⟨W, hW, sub⟩ := PrikryLarge_d.inter_l measure.base
      (show PrikryLarge_d U A from ⟨A, a, fun _ h => h⟩)
      (show PrikryLarge_d U F from ⟨F, f, fun _ h => h⟩) inter
    exact measure.upward W J hW j sub
  have complement {A : M.Domain} (a : M.mem A B) :
      ∃ W J, M.mem W B ∧ M.mem J C ∧
        (∀ x, M.mem x W ↔ M.mem x D ∧ ¬ M.mem x A) ∧
        (∀ x, M.mem x J ↔ M.mem x E ∧ M.mem x W) ∧
        (∀ x, M.mem x J ↔ M.mem x E ∧ ¬ M.mem x A) := by
    obtain ⟨W, w, oldDiff⟩ := measure.field.diff A a
    obtain ⟨J, j, cut⟩ := measure.field.inter E W EB w
    have diff x : M.mem x J ↔ M.mem x E ∧ ¬ M.mem x A :=
      (cut x).trans ⟨fun ⟨hx, hw⟩ => ⟨hx, ((oldDiff x).mp hw).2⟩,
        fun ⟨hx, hxA⟩ => ⟨hx, (oldDiff x).mpr ⟨ED x hx, hxA⟩⟩⟩
    exact ⟨W, J, w, (readC J).mpr ⟨j, fun x hx => ((cut x).mp hx).1⟩, oldDiff, cut, diff⟩
  have field : FilterZF.Field_d E C := by
    refine ⟨fun A hA => ((readC A).mp hA).2, (readC E).mpr ⟨EB, EE⟩, ?_, ?_⟩
    · intro A a
      obtain ⟨_, J, _, hJ, _, _, diff⟩ := complement ((readC A).mp a).1
      exact ⟨J, hJ, diff⟩
    · intro A F a f
      obtain ⟨J, hJ, inter⟩ := measure.field.inter A F ((readC A).mp a).1 ((readC F).mp f).1
      exact ⟨J, (readC J).mpr ⟨hJ, fun x hx => ((readC A).mp a).2 x ((inter x).mp hx).1⟩, inter⟩
  have base : FilterZF.Base_d E V := by
    refine ⟨fun A a => ((readV A).mp a).2, (readV E).mpr ⟨confirmed, EE⟩, ?_⟩
    intro A F a f
    obtain ⟨W, hW, wa, wf⟩ := measure.base.meet A F ((readV A).mp a).1 ((readV F).mp f).1
    exact ⟨W, (readV W).mpr ⟨hW, fun x hx => ((readV A).mp a).2 x (wa x hx)⟩, wa, wf⟩
  have restricted : FilterZF.Rel_ultra_d E C V := by
    refine ⟨field, base, ?_, ?_, (fun A a => measure.proper A ((readV A).mp a).1), ?_⟩
    · intro A a
      obtain ⟨ua, ea⟩ := (readV A).mp a
      exact (readC A).mpr ⟨measure.admissible A ua, ea⟩
    · intro A F a f af
      obtain ⟨bf, ef⟩ := (readC F).mp f
      exact (readV F).mpr ⟨measure.upward A F ((readV A).mp a).1 bf af, ef⟩
    · intro A F a f diff
      have ba := ((readC A).mp a).1
      obtain ⟨W, J, bw, cj, oldDiff, cut, diff'⟩ := complement ba
      rcases measure.decides A W ba bw oldDiff with ua | uw
      · exact Or.inl ((readV A).mpr ⟨ua, ((readC A).mp a).2⟩)
      · have same : F = J := k.1.eq_of_same_members F J (fun x => (diff x).trans (diff' x).symm)
        exact Or.inr ((readV F).mpr ⟨same.symm ▸ cutInter confirmed uw ((readC J).mp cj).1 cut,
          ((readC F).mp f).2⟩)
  refine ⟨C, V, restricted, ?_, readC, readV⟩
  intro A AE
  rcases complete A (fun x hx => ED x (AE x hx)) with large | ⟨W, hW, outside⟩
  · obtain ⟨W, hW, WA⟩ := large
    exact Or.inl ⟨W, (readV W).mpr ⟨hW, fun x hx => AE x (WA x hx)⟩, WA⟩
  · obtain ⟨J, hJ, JE, JW⟩ := measure.base.meet E W confirmed hW
    exact Or.inr ⟨J, (readV J).mpr ⟨hJ, JE⟩, fun x hx => ⟨JE x hx, (outside x (JW x hx)).2⟩⟩

/-- 4.6.15 的切点一支。确认集限制完成后，带切点支撑的测试沿原嵌入
    反射到源测度，再由选中四元组定义的种子取回成员资格。 -/
theoremₛ prikry_candidate_measure_seed_l (k : M.Models KP) {L : Structure.{v}}
    (j : L.Domain → M.Domain) (elementary : Pe_d j) {D B E tuple : M.Domain} {U : L.Domain}
    (measure : FilterZF.Rel_ultra_d D B (j U)) (confirmed : M.mem E (j U))
    (complete : PrikryMeasureComplete_d D (j U))
    (Supported : M.Domain → Prop) (preimage : ∀ A, Supported A → ∃ a, j a = A)
    (seed : ∀ a, L.mem a U → M.mem tuple (j a)) :
    ∃ C V, FilterZF.Rel_ultra_d E C V ∧ PrikryMeasureComplete_d E V ∧
      (∀ A, M.mem A C ↔ M.mem A B ∧ M.MemberSubset A E) ∧
      (∀ A, M.mem A V ↔ M.mem A (j U) ∧ M.MemberSubset A E) ∧
      ∀ A, Supported A → M.mem A V → M.mem tuple A := by
  obtain ⟨C, V, relative, comp, readC, readV⟩ :=
    prikry_candidate_measure_restrict_l k measure confirmed complete
  refine ⟨C, V, relative, comp, readC, readV, ?_⟩
  intro A supported large
  obtain ⟨a, rfl⟩ := preimage A supported
  exact seed a ((em_member_l j elementary a U).mpr ((readV (j a)).mp large).1)

end YesMetaZFC.SetTheory.LargeCardinal
