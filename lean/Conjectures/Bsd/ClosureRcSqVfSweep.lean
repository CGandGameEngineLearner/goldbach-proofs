import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega


theorem Conjectures.Bsd.ClosureRcSqVfSweep : (∀ [Conjectures.Bsd.RcSqVfMega.SQ.Soundness] [Conjectures.Bsd.RcSqVfMega.SQ.Tight] [Conjectures.Bsd.RcSqVfMega.SQ.TrioRunAPI], Conjectures.Bsd.RcSqVfMega.SQ.VfSweepProvider) := by
  intro _ _ _
  -- The trio witness supplies all three functions, with exactly the
  -- pointwise response required by the sweep for every pair of targets.
  refine ⟨?_⟩
  intro z k q I inst H L
  exact Conjectures.Bsd.RcSqVfMega.SQ.TrioRunAPI.run_trio q I H L
