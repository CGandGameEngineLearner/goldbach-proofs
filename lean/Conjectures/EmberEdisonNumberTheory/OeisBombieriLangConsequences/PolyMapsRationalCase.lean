import Conjectures.EmberEdisonNumberTheory.OeisBombieriLangConsequences.PolyMaps

/-! Polynomial maps over `ℚ` from the rational case of Alpöge's Fueter–Pólya statement. -/

namespace PolynomialMapsFromAlpoge

/-- The rational case suffices to refute the polynomial bijection statement. -/
theorem not_mathoverflow_21003_of_rationalCase (h : FueterPolyaConjecture.RationalCase) :
    ¬ Mathoverflow21003.Statement :=
  not_mathoverflow_21003_of_noRatPairing h.1

/-- The rational case supplies an injective polynomial of the form `x^n + 3 y^n`. -/
theorem friedman_of_rationalCase (h : FueterPolyaConjecture.RationalCase) :
    ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun x : Fin 2 → ℚ ↦ f.eval x := by
  let N : ℕ := 24 + 2 * FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst
  have hPower : FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective N := h.2 _ rfl
  let n := 2 * N + 1
  have hLarge : N < n := by omega
  have hInj := hPower n ⟨N, rfl⟩ hLarge
  refine ⟨MvPolynomial.X 0 ^ n + 3 * MvPolynomial.X 1 ^ n, ?_⟩
  intro x y hxy
  have hPair : (x 0, x 1) = (y 0, y 1) := by
    apply hInj
    simpa using hxy
  simp only [Prod.mk.injEq] at hPair
  funext i
  fin_cases i
  · exact hPair.1
  · exact hPair.2

end PolynomialMapsFromAlpoge

#print axioms PolynomialMapsFromAlpoge.not_mathoverflow_21003_of_rationalCase
#print axioms PolynomialMapsFromAlpoge.friedman_of_rationalCase
