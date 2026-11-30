import Lib.CM.Colmez.HodgeDualPeriods

/-!
# Diagonal maps with conjugate entries are adjoint for the Hodge pairing

If a homomorphism `f` of complex tori lifts to `diag φ` on the uniformising space (for a member
of CM type `Φ` and multiplication by `α`: `φ σ = σ α`), its dual lifts to `diag (conj φ)`. This is
the hypothesis `hadj` of `New.Arakelov.norm_mul_norm_mul_norm_eq_of_dual_homs`.
-/

noncomputable section

namespace New.Arakelov

open scoped ComplexConjugate

/-- **Diagonal maps with conjugate entries are adjoint for the Hodge pairing.** -/
lemma hodgePeriodPairing_diagonal_adjoint {ι : Type} [Fintype ι] (φ w z : ι → ℂ) :
    ERH.Colmez.hodgePeriodPairing ι (fun i ↦ conj (φ i) * w i) z =
      ERH.Colmez.hodgePeriodPairing ι w (fun i ↦ φ i * z i) := by
  change (∑ i, (conj (φ i) * w i * conj (z i)).im) / _ = (∑ i, (w i * conj (φ i * z i)).im) / _
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul]
  ring_nf

end New.Arakelov
