import Mathlib
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Loc

/-! Rational constants in the image of B are integers. -/

open Polynomial

namespace CDB
noncomputable section

theorem const_int (m : ℕ) (z : BB m) (q : ℚ)
    (h : iota m z = algebraMap ℚ (RatFunc ℚ) q) : ∃ k : ℤ, q = k := by
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj (FF m) z
  have h1 := congrArg (iota m) e
  rw [map_mul, map_pow, h, iota_alg, iota_alg] at h1
  set P := FF m ^ n with hP
  have hq : algebraMap ℚ (RatFunc ℚ) q = algebraMap ℚ[X] (RatFunc ℚ) (C q) :=
    IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ) q
  have h2 : C q * P.map (Int.castRingHom ℚ) = a.map (Int.castRingHom ℚ) := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_mul, hP, Polynomial.map_pow, map_pow, ← hq]
    exact h1
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact q.reduced
  have hdiv : ∀ i, (q.den : ℤ) ∣ P.coeff i := by
    intro i
    have h3 := congrArg (fun p => p.coeff i) h2
    simp only [coeff_C_mul, coeff_map, eq_intCast] at h3
    have h4 : ((q.num * P.coeff i : ℤ) : ℚ) = ((q.den * a.coeff i : ℤ) : ℚ) := by
      push_cast
      rw [← h3, ← mul_assoc, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]
    have h5 : q.num * P.coeff i = q.den * a.coeff i := by exact_mod_cast h4
    exact hcop.dvd_of_dvd_mul_left ⟨a.coeff i, h5⟩
  have hu := prim_pow _ (FF_prim m) n (q.den : ℤ) ((C_dvd_iff_dvd_coeff _ _).mpr hdiv)
  have hd : q.den = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  exact ⟨q.num, ((Rat.den_eq_one_iff q).mp hd).symm⟩

end
end CDB
