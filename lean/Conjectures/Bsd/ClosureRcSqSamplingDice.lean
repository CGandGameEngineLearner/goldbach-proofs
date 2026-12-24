import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega

theorem Conjectures.Bsd.ClosureRcSqSamplingDice : (∀ [Conjectures.Bsd.RcSqVfMega.SQ.Soundness], Conjectures.Bsd.RcSqVfMega.SQ.SamplingRegisterAndDiceCov) := by
  intro _
  unfold Conjectures.Bsd.RcSqVfMega.SQ.SamplingRegisterAndDiceCov
  refine ⟨?_, ?_, ?_⟩
  · intro n P
    rw [P.start.count_eq, P.finish.count_eq]
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hi ⊢
    exact ⟨P.active i hi.1, (P.stable i hi.1).symm.trans hi.2⟩
  · intro I _ S W
    exact W.total_le.trans W.escrow_le
  · intro I w
    obtain ⟨i, hi⟩ := w.exists_optimal
    exact ⟨i, hi, w.cost_nonneg i⟩
