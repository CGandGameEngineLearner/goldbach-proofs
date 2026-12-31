import Mathlib

theorem Conjectures.Goldbach.BlueRoughFifthBalancedTripleCardfactors : (∀ N u v w : ℕ, Nat.Prime u → Nat.Prime v → Nat.Prime w →
  u < v → v < w → N < 3 * (u * v * w) → 3 * (u * v * w) < 2 * N →
  Nat.Coprime (u * v) N →
  ArithmeticFunction.cardFactors (u * v * w) = 3 ∧
  u ^ 2 < u * v ∧ u * v < w ^ 2 ∧
  Nat.Coprime u N ∧ Nat.Coprime v N ∧
  N < 3 * (N - u * v * w) ∧ 3 * (N - u * v * w) < 2 * N ∧
  (N - u * v * w) + u * v * w = N) := by
  intro N u v w hu hv hw huv hvw h1 h2 hcop
  have hcard : ArithmeticFunction.cardFactors (u * v * w) = 3 := by
    rw [ArithmeticFunction.cardFactors_mul (mul_ne_zero hu.ne_zero hv.ne_zero) hw.ne_zero,
      ArithmeticFunction.cardFactors_mul hu.ne_zero hv.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hu,
      ArithmeticFunction.cardFactors_apply_prime hv,
      ArithmeticFunction.cardFactors_apply_prime hw]
  have huw : u < w := lt_trans huv hvw
  have hbox1 : u ^ 2 < u * v := by
    have h := mul_lt_mul_of_pos_left huv hu.pos
    simpa [pow_two] using h
  have hbox2 : u * v < w ^ 2 := by
    have ha := mul_lt_mul_of_pos_right huw hv.pos
    have hb := mul_lt_mul_of_pos_left hvw hw.pos
    have h := lt_trans ha hb
    simpa [pow_two] using h
  exact ⟨hcard, hbox1, hbox2,
    hcop.coprime_dvd_left (dvd_mul_right u v),
    hcop.coprime_dvd_left (dvd_mul_left v u),
    by omega, by omega, by omega⟩
