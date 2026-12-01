import FiniteGaussian
import ModelRoute

open MeasureTheory Real TernaryGoldbach GoldbachEnergy GoldbachRoute
namespace GoldbachFinite

theorem ternary_of_model_comparison (rh : RiemannHypothesis)
    (bg : BinaryGoldbachUpTo 1262000000002)
    (hmin : ∀ N : ℕ, Odd N → 10^20 ≤ N →
      ∀ u ∈ minorArcs N, ‖wave N u‖ ≤ 0.2675*N/Real.log N)
    (hmaj : ∀ N : ℕ, Odd N → 10^20 ≤ N →
      (restrictedModel N).re - 0.039*(N:ℝ)^2 ≤
        (∫ u in Set.Ioc (0:ℝ) 1 \ minorArcs N, integrand N u).re) : Statement := by
  apply statement_of_upTo_of_from (through_1e20_of_rh rh bg)
  intro N ho hn
  exact primes_of_model_comparison (c := 0.2675) (d := 0.039) ho hn (by norm_num)
    (by norm_num) (hmin N ho hn) (hmaj N ho hn)

#print axioms ternary_of_model_comparison
end GoldbachFinite
