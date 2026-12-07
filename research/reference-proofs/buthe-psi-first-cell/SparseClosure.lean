import SparseRows
import PrimePowerResidual
import NumericBridge

namespace ButheAnchor.Seven

theorem split_excludes_power {n : ℕ} (split : ButheNumeric.Split n) : ¬IsPrimePow n := by
  rintro hn
  obtain ⟨a,b,al,bl,prod,cp⟩ := split
  have cop : Nat.Coprime a b := cp
  have e := (cop.isPrimePow_dvd_mul hn).mp (show n∣a*b by rw [prod])
  rcases e with d|d
  · have p := Nat.le_of_dvd (by omega : 0<a) d
    have fewer := Nat.mul_lt_mul_of_pos_left bl (by omega : 0<a)
    rw [Nat.mul_one,prod] at fewer
    omega
  · have p := Nat.le_of_dvd (by omega : 0<b) d
    have fewer := Nat.mul_lt_mul_of_pos_right al (by omega : 0<b)
    rw [Nat.one_mul,prod] at fewer
    omega

theorem close_sparse {c : ℕ} (upper : ∀ q, c≤q → q≤R → TrueAt q)
    (rows : ButheNumeric.Sparse 2 c) : |Chebyshev.psi (A:ℝ)-(A:ℝ)| ≤ 500000 := by
  apply anchor_from_prime_powers upper
  intro i ip ic ir hp
  have p : 2 ≤ i := by
    by_contra! small
    obtain rfl : i=1 := by omega
    exact not_isPrimePow_one hp
  rcases rows i p ic with split|old|cert
  · exact (split_excludes_power split hp).elim
  · subst i; exact discrepancy_from_row ip ir DiagPilot16384.r16384
  · exact discrepancy_from_row ip ir (certified_row cert)

end ButheAnchor.Seven
