import YesMetaZFC.SetTheory.Card.FiniteSequenceEnd
import YesMetaZFC.SetTheory.Filter.Relative
import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import Conjectures.YesMetaSetTheory.NeemanPrikryPrunedRightMeasure.PrikryPrunedRightMeasure

theorem Conjectures.YesMetaSetTheory.NeemanPrikryPrunedRightMeasure :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {L : YesMetaZFC.SetTheory.Structure}
    (Z : M.Models YesMetaZFC.SetTheory.ZF) (ZL : L.Models YesMetaZFC.SetTheory.ZF)
    (j : L.Domain → M.Domain) (elementary : YesMetaZFC.SetTheory.Pe_d j)
    {ω S s U : L.Domain} {T D B E next : M.Domain},
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let End := YesMetaZFC.SetTheory.Fseq_end_d I (j ω)
  let Successors := fun (tree A : M.Domain) =>
    ∀ x, M.mem x A ↔ ∃ t, M.mem t tree ∧ End t (j s) x
  let Complete := fun (carrier measure : M.Domain) =>
    ∀ A, M.MemberSubset A carrier →
      (∃ W, M.mem W measure ∧ M.MemberSubset W A) ∨
        ∃ W, M.mem W measure ∧ ∀ x, M.mem x W → M.mem x carrier ∧ ¬ M.mem x A
  ∀ (treeCut : M.MemberSubset (j S) T)
    (original : Successors T D) (pruned : Successors (j S) E)
    (measure : YesMetaZFC.SetTheory.FilterZF.Rel_ultra_d D B (j U))
    (complete : Complete D (j U)) (survives : M.mem next E)
    (hit : ∀ W, M.mem (j W) (j U) → M.mem next (j W)),
    ∃ W C V, M.mem (j W) (j U) ∧ M.mem next (j W) ∧ M.MemberSubset (j W) E ∧
      (∀ x, M.mem x (j W) → ∃ t, M.mem t (j S) ∧ End t (j s) x) ∧
      YesMetaZFC.SetTheory.FilterZF.Rel_ultra_d (j W) C V ∧ Complete (j W) V ∧
      (∀ A, M.mem A C ↔ M.mem A B ∧ M.MemberSubset A (j W)) ∧
      (∀ A, M.mem A V ↔ M.mem A (j U) ∧ M.MemberSubset A (j W)) ∧
      (M.mem E B → M.mem E (j U)) := by
  intro M L Z ZL j elementary ω S s U T D B E next
  dsimp only
  intro treeCut original pruned measure complete survives hit
  exact YesMetaZFC.SetTheory.LargeCardinal.prikry_pruned_right_measure_l
    (Z := Z) (ZL := ZL) j elementary treeCut original pruned measure complete survives hit
