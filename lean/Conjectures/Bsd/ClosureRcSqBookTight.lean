import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega

theorem Conjectures.Bsd.ClosureRcSqBookTight : (∀ [Conjectures.Bsd.RcSqVfMega.SQ.Soundness] [Conjectures.Bsd.RcSqVfMega.SQ.BookBankAPI], Conjectures.Bsd.RcSqVfMega.SQ.BookSingletonAndTight) := by
  intro _ h
  refine ⟨?_, ?_⟩
  · intro z k I bank i _ Z C hc
    exact ⟨h.singleton_depicts k (bank.good i) hc, h.singleton_rebate k (bank.good i) hc⟩
  · exact ⟨h.short_loss_nonneg, h.short_loss_debt, h.source_ceiling, h.regular_below, h.enter_spec, h.singleton_depicts, h.singleton_rebate⟩
