import Conjectures.Bsd.ClosureOaiPort06.OAI_NumberTheory_EllipticRank_Statement

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/BSD/Statement.lean
   Original module: OAI.NumberTheory.BSD.Statement -/
section
namespace OAI.NumberTheory.BSD

 
def MainStatement : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    (∃! L : ℂ → ℂ, EllipticRank.IsLFunction E L) ∧
    ∀ L : ℂ → ℂ, EllipticRank.IsLFunction E L →
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧
        EllipticRank.pointRank E = (a : Cardinal)

 
def Lower : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∀ L : ℂ → ℂ, EllipticRank.IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        (m : Cardinal) ≤ EllipticRank.pointRank E

end OAI.NumberTheory.BSD
