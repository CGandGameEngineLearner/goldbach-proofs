import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega

theorem Conjectures.Bsd.ClosureRcSqEndgameEngine : (∀ [Conjectures.Bsd.RcSqVfMega.SQ.Soundness] [Conjectures.Bsd.RcSqVfMega.SQ.Tight] [Conjectures.Bsd.RcSqVfMega.SQ.EndgameRefAPI], Conjectures.Bsd.RcSqVfMega.SQ.EndgameAwardAndEngine) := by
  intro _ _ h
  constructor
  intro z k I inst Q m ε lam b τ a X Y x y hv
  obtain ⟨R,hbox,hcost,hnear,hsingle⟩ := h.exists_ref (τ:=τ) hv
  exact ⟨R,⟨hbox,hcost,hnear,hsingle⟩⟩
