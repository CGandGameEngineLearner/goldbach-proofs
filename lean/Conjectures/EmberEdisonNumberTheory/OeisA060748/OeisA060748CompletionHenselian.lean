import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.Henselian
import Conjectures.EmberEdisonNumberTheory.SawinTotallyRealTowers.Nyll.ValuedFieldTheory.Valuation.ValuedAdicComplete

/-! The valuation ring at a completed finite place satisfies Hensel's lemma. -/

namespace OEIS.A060748

open IsDedekindDomain IsLocalRing
open scoped WithZero

/-- The completed valuation ring of a finite place is Henselian. -/
theorem adicCompletionIntegers_henselianLocalRing {A K : Type*}
    [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    (v : HeightOneSpectrum A) : HenselianLocalRing (v.adicCompletionIntegers K) := by
  let R := v.adicCompletionIntegers K
  have hComplete : IsAdicComplete (maximalIdeal R) R :=
    ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdicComplete
      (K := v.adicCompletion K) (Gamma := ℤᵐ⁰)
  let _ : IsAdicComplete (maximalIdeal R) R := hComplete
  refine { is_henselian := ?_ }
  intro f hf a ha hder
  exact HenselianRing.is_henselian f hf a ha (hder.map (Ideal.Quotient.mk (maximalIdeal R)))

end OEIS.A060748

#print axioms OEIS.A060748.adicCompletionIntegers_henselianLocalRing
