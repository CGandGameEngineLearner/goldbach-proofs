import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15
import Conjectures.Bsd.ClosureLowerWaveDV1

theorem Conjectures.Bsd.LowerP317FeeBridgeAndFinal : (Conjectures.Bsd.LowerWaveDV1.GlueBookFeeBridge ∧ Conjectures.Bsd.LowerWaveDV1.GlueCastToC15Final ∧ Conjectures.Bsd.LowerWaveDV1.GlueCompactToC15Final) := by
  refine ⟨?_, ?_, ?_⟩
  · intro api
    constructor
    · intro W mt st tc back ops B h α e
      exact ⟨(h.register e).neutral, (h.register e).pos⟩
    · intro W mt st tc back ops B h α β e r hr
      obtain ⟨read, host, free, law, _⟩ := h.readings
      exact ⟨read e r, host e r, (free e hr).free, law e hr⟩
  · intro cast T W core here Ps a S pag supply pos sat scal good aux
    exact ⟨pos, sat, cast.cast pag supply, scal, good, aux⟩
  · intro comp ι U ul Ws cores T W core here Ps a witness ev pos sat scal good aux
    exact ⟨pos, sat, comp.limit witness ev, scal, good, aux⟩
