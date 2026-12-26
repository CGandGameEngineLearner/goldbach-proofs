import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15
import Conjectures.Bsd.ClosureLowerWaveDV1
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Realization

theorem Conjectures.Cuts.Refute8d60be312f37557b2278a8c9 : ¬ (Conjectures.Bsd.LowerWaveDV1.BookCastingTheory) := by
  intro h
  obtain ⟨T, pages⟩ := Conjectures.Bsd.BookModel.paged_exists
  exact CastingBoundary.rev_obstruction h T pages
