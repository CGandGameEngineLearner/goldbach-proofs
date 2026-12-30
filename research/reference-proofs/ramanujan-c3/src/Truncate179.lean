import Lift179
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology PowerSeries
noncomputable section

variable {k K : Type} [Field k] [NormedField K]

variable {g : LaurentSeries k →+* K}


def constants (G : LaurentSeries k →+* K) : k →+* K := (G.comp (inc k)).comp C

theorem mapped_polynomial (p : Polynomial k) :
    g (inc k (p : PowerSeries k)) = p.eval₂ (constants g) (g (coord k)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.coe_add,map_add,map_add,hp,hq,Polynomial.eval₂_add]
  | monomial i a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_pow,
      Polynomial.coe_X,Polynomial.coe_C,map_mul,map_pow,map_mul,map_pow,
      Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_X]
    rfl

theorem BoundedPoint.error (h : BoundedPoint g) (p : PowerSeries k) (n : ℕ) :
    ‖g (inc k p) - ∑ i ∈ Finset.range n, term (constants g) p (g (coord k)) i‖ ≤
      ‖g (coord k)‖^n := by
  have hd : X^n ∣ p - (p.trunc n : PowerSeries k) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    simp [coeff_trunc,hi]
  obtain ⟨q,hq⟩ := hd
  rw [show (∑ i ∈ Finset.range n, term (constants g) p (g (coord k)) i) =
        g (inc k (p.trunc n : PowerSeries k)) by rw [mapped_polynomial,eval₂_trunc_eq_sum_range]; rfl,
      ← map_sub,← map_sub,hq,map_mul,map_pow,map_mul,map_pow,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (h q)
#print axioms BoundedPoint.error
