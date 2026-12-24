import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_EllipticRank_Statement
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Arithmetic
import Conjectures.Bsd.ClosureOaiPort08.OAI_NumberTheory_RankCircuits_Analytic_HW_Radial

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/EllipticRank/UpperOfArithmetic.lean
   Original module: OAI.NumberTheory.EllipticRank.UpperOfArithmetic -/
namespace OAI.NumberTheory.EllipticRank

open OAI.NumberTheory.RankCircuits

 
theorem upper_of_arithmetic (hex : CompletionExistence) (har : Arithmetic) : Upper := by
  intro E hE
  constructor
  · obtain ⟨L, _, hL⟩ := hex E hE
    exact ⟨L, hL.1, fun _ h => OAI.NumberTheory.RankCircuits.HW.IsLFunction.unique h hL.1⟩
  intro L hL
  obtain ⟨hb, _, hr⟩ := har E hE
  exact ⟨fun _ hs => hr.nonzero (OAI.NumberTheory.RankCircuits.HW.IsLFunction.continued hL) (by linarith), hb L hL⟩

end OAI.NumberTheory.EllipticRank
