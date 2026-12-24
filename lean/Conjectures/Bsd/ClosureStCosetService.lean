import Conjectures.Bsd.ClosureExportRadcomStServices
import Conjectures.Bsd.ClosureStCosetService.CosetProof

/-!
Unconditional proof of `Conjectures.Bsd.ClosureStCosetService`
(`L-bsd-closure-st-coset-service`, 59 pt).
Ported from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
`OAI/NumberTheory/BSD/RADCOM/ST/CosetService.lean` and dependencies.
-/

noncomputable section

theorem Conjectures.Bsd.ClosureStCosetService :
    ∀ [Conjectures.Bsd.SeedC04.EvalTheory], Conjectures.Bsd.RadcomSt.CosetService := by
  intro _
  exact Conjectures.Bsd.ClosureStCosetService.CosetProof.provide
