import Conjectures.Goldbach.BsdClosureExportArithTests

/- Source: openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Apache-2.0. Statement adapted from OAI/NumberTheory/RankCircuits/Analytic/HW/Scalar.lean.
   Private statement type-check only. -/
namespace DotTwoWeakBSD

def KernelFactsProviderStatement : Prop :=
  ∀ S : Set Nat.Primes,
    Set.Finite {p : Nat.Primes | p ∉ S} →
      Conjectures.Bsd.SeedTests.Window.KernelFacts S

end DotTwoWeakBSD
