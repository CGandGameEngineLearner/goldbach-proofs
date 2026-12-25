module
public import Mathlib

@[expose] public section

namespace WittVectorDegrees
variable {σ R : Type*} [CommSemiring R]

theorem hahnSeriesEqPowerSeries (m : σ →₀ ℕ) : (0 : MvPolynomial σ R).coeff m = 0 := rfl

theorem coeffIdentity_35 (a : σ →₀ ℕ) {P Q : MvPolynomial σ R} (h : P = Q) : P.coeff a = Q.coeff a := by rw [h]

end WittVectorDegrees
