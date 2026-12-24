import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega

theorem Conjectures.Bsd.ClosureRcVfForgeSleet : (∀ [Conjectures.Bsd.RcSqVfMega.PlaceAPI] [Conjectures.Bsd.RcSqVfMega.SQ.Soundness] [Conjectures.Bsd.RcSqVfMega.SQ.Tight] [Conjectures.Bsd.RcSqVfMega.SQ.VFSweep] [Conjectures.Bsd.RcSqVfMega.VF.Forge.FireAPI], Conjectures.Bsd.RcSqVfMega.VF.Forge.ForgeFiredAndProducer) := by
  intro _ _ _ _ h
  classical
  have prod : ∀ {z : Conjectures.Bsd.RcSqVfMega.Archive} {X} {Z : Conjectures.Bsd.RcSqVfMega.VF.Forge.Core z}, Conjectures.Bsd.RcSqVfMega.VF.Forge.Fired z X Z → Conjectures.Bsd.RcSqVfMega.VF.Produced z X Z.out := by
    intro z X Z f
    exact { toDawn := f.kindled.dawn, forecast := f.forecast, height := f.kindled.height }
  refine ⟨prod, ⟨?_⟩⟩
  intro z I inst X
  let Y := fun i => if H : Conjectures.Bsd.RcSqVfMega.VF.Ready z (X i) then Classical.choose (h.round_high z (X i) H) else X i
  obtain ⟨Z,hZ⟩ := h.fire z I Y
  refine ⟨fun i => (Z i).out, ?_⟩
  intro i hi
  have hy := Classical.choose_spec (h.round_high z (X i) hi)
  have hyi : Y i = Classical.choose (h.round_high z (X i) hi) := by
    dsimp [Y]
    rw [dite_eq_left hi]
  rw [←hyi] at hy
  exact h.lift_produced z hi hy.1 (prod (hZ i hy.2))
