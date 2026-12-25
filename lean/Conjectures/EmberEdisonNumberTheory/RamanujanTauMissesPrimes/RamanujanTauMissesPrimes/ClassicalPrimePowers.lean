import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.RamanujanTauMissesPrimes.ClassicalArithmetic

namespace RamanujanTauMissesPrimes

theorem tau_one : tau 1 = 1 := by
  simp [tau, MordellReduction.tau, Polynomial.coeff_zero_eq_eval_zero]

theorem tau_two : tau 2 = -24 := by
  have h₀ : PowerSeries.coeff 0 MetaMathlibExt.jacobiCubeSeries = 1 := by
    simpa using MetaMathlibExt.coeff_jacobiCubeSeries_triangle 0
  have h₁ : PowerSeries.coeff 1 MetaMathlibExt.jacobiCubeSeries = -3 := by
    have h := MetaMathlibExt.coeff_jacobiCubeSeries_triangle 1
    norm_num at h ⊢
    exact h
  rw [tau, MordellReduction.tau_eq_frozen 2 (by decide), GoldbachShortDisplacements.frozenPentagonal 1,
    show (24 : ℕ) = 3 * 8 from rfl, pow_mul, MetaMathlibExt.pentagonalSeries_pow_three,
    PowerSeries.coeff_one_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, h₀, h₁]
  norm_num

private theorem tau_two_pow_odd_quotient (m : ℕ) :
    ∃ q : ℤ, Odd q ∧ tau (2 ^ m) = 8 ^ m * q := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨1, ⟨0, by norm_num⟩, by simp [tau_one]⟩
  | one => exact ⟨-3, ⟨-2, by norm_num⟩, by norm_num [tau_two]⟩
  | more m ih₀ ih₁ =>
    obtain ⟨a, _, h₀⟩ := ih₀
    obtain ⟨b, hb, h₁⟩ := ih₁
    refine ⟨-3 * b - 32 * a, ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hb
      refine ⟨-3 * v - 16 * a - 2, ?_⟩
      rw [hv]
      ring
    · rw [tau_prime_pow (m := m + 2) Nat.prime_two (by omega),
        show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, tau_two, h₁, h₀]
      rw [pow_succ _ (m + 1), pow_succ _ m]
      norm_num <;> ring

theorem eight_pow_le_tau_two_pow_natAbs (m : ℕ) : 8 ^ m ≤ (tau (2 ^ m)).natAbs := by
  obtain ⟨q, ⟨u, hu⟩, hq⟩ := tau_two_pow_odd_quotient m
  have hpos : 0 < q.natAbs := Int.natAbs_pos.mpr (by omega)
  rw [hq, Int.natAbs_mul]
  have h := Nat.mul_le_mul_left ((8 ^ m : ℤ).natAbs) hpos
  simpa using h

theorem pow_le_tau_even_pow_natAbs_of_dvd {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hdvd : (p : ℤ) ∣ tau p) (k : ℕ) :
    p ^ (2 * k) ≤ (tau (p ^ (2 * k))).natAbs := by
  have hs : IsSquare (p ^ (2 * k)) := ⟨p ^ k, by rw [two_mul, pow_add]⟩
  have he := (tau_parity (pow_pos hp.pos _)).mpr ⟨ho.pow, hs⟩
  have hpos : 0 < (tau (p ^ (2 * k))).natAbs := by
    apply Int.natAbs_pos.mpr
    intro hzero
    exact he (by simp [hzero])
  apply Nat.le_of_dvd hpos
  apply Int.natCast_dvd_natCast.mp
  apply Int.dvd_natAbs.mpr
  push_cast
  exact pow_dvd_tau_pow hp hdvd _

/-- Reduce the exclusion of unit values to prime powers with p not dividing tau(p). -/
theorem tau_nonUnit_of_coprime_primePowers
    (h : ∀ p m : ℕ, p.Prime → 0 < m → ¬ ((p : ℤ) ∣ tau p) →
      ¬ IsUnit (tau (p ^ m))) :
    ∀ n : ℕ, 2 ≤ n → tau n ≠ 1 ∧ tau n ≠ -1 := by
  have all : ∀ n : ℕ, 2 ≤ n → ¬ IsUnit (tau n) := by
    refine Nat.recOnPosPrimePosCoprime (motive := fun n => 2 ≤ n → ¬ IsUnit (tau n))
      ?_ (by intro h; omega) (by intro h; omega) ?_
    · intro p m hp hm _ hu
      by_cases hd : (p : ℤ) ∣ tau p
      · have hpd := (dvd_pow_self (p : ℤ) hm.ne').trans (pow_dvd_tau_pow hp hd m)
        exact hp.ne_one (Int.isUnit_iff_natAbs_eq.mp (isUnit_of_dvd_unit hpd hu))
      · exact h p m hp hm hd hu
    · intro a b ha hb hab haUnit _ _ hu
      rw [tau_mul_of_coprime (by omega : 0 < a) (by omega : 0 < b) hab] at hu
      exact haUnit ha (isUnit_of_dvd_unit (dvd_mul_right _ _) hu)
  intro n hn
  constructor
  · intro ht
    apply all n hn
    rw [ht]
    exact isUnit_one
  · intro ht
    apply all n hn
    rw [ht]
    exact Int.isUnit_iff_natAbs_eq.mpr (by decide)

end RamanujanTauMissesPrimes
