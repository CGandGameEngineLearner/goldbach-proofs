import Conjectures.Bsd.ClosureExportRadcomStServices
import Conjectures.Bsd.ClosureStFinishService.StFinish
import Conjectures.Bsd.ClosureStFinishService.CosetProof

/-!
Unconditional proof of `Conjectures.Bsd.ClosureStFinishService`
(`L-bsd-closure-st-finish-service`, 133 pt).
Ported from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
`OAI/NumberTheory/BSD/RADCOM/ST/Services.lean:50`, `ST/Finish.lean`,
`ST/PNT.lean`, `ST/CosetService.lean`, and dependencies.
-/

noncomputable section

namespace Conjectures.Bsd.StFinishMain

private theorem finishService_impl [Conjectures.Bsd.SeedC04.EvalTheory] :
    Conjectures.Bsd.RadcomSt.FinishService := by
  letI : Conjectures.Bsd.ClosureStFinishService.LocalAux.SlotTheory :=
    Conjectures.Bsd.ClosureStFinishService.LocalAux.slotTheory
  letI : Conjectures.Bsd.ClosureStFinishService.LocalAux.LocalTheory :=
    Conjectures.Bsd.ClosureStFinishService.LocalAux.localTheory
  letI : Conjectures.Bsd.ClosureStFinishService.LocalAux.KernelTheory :=
    Conjectures.Bsd.ClosureStFinishService.LocalAux.kernelTheory
  letI : Conjectures.Bsd.ClosureStFinishService.LocalAux.PrSlotTheory :=
    Conjectures.Bsd.ClosureStFinishService.LocalAux.prSlotTheory
  letI : Conjectures.Bsd.ClosureStFinishService.LocalAux.CheapService :=
    Conjectures.Bsd.ClosureStFinishService.LocalAux.cheapProof
  refine Conjectures.Bsd.StFinishAssembly.finishService_of_providers ?_ ?_
    Conjectures.Bsd.ClosureStFinishService.CosetProof.provide
  · intro W _ S G F R h w hw
    have tl := Conjectures.Bsd.ClosureStFinishService.LocalAux.valid_tapeLaws h.toValid hw
    exact ⟨tl.width_pos, tl.ρ_pos, tl.bot, tl.sup, tl.lip, tl.frame, tl.separate⟩
  · intro W _ S G F R h U hU w hw P hP b hb hsupp ε hε
    exact Conjectures.Bsd.ClosureStFinishService.LocalAux.CheapService.cheap
      h hU hw P hP b hb hsupp ε hε

end Conjectures.Bsd.StFinishMain

theorem Conjectures.Bsd.ClosureStFinishService :
    ∀ [Conjectures.Bsd.SeedC04.EvalTheory], Conjectures.Bsd.RadcomSt.FinishService := by
  intro _
  exact Conjectures.Bsd.StFinishMain.finishService_impl
