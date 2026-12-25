import Mathlib
import Conjectures.Goldbach.Mordell1917RamanujanTauMultiplicativity
import Conjectures.Goldbach.Ramanujan1919PartitionCongruences5Part7Part11.FiveAndSeven

namespace RamanujanTauMissesPrimes

noncomputable section

/-- The coefficient of degree n - 1 in the truncated product for the discriminant. -/
abbrev tau (n : ℕ) : ℤ := MordellReduction.tau n

theorem tau_mul_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : Nat.Coprime m n) : tau (m * n) = tau m * tau n :=
  Conjectures.Goldbach.Mordell1917RamanujanTauMultiplicativity m n hm hn hmn

/-- The prime Hecke identity used in the proof of tau's coprime multiplicativity. -/
theorem tau_mul_prime {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    tau (p * k) = tau p * tau k - if p ∣ k then (p : ℤ) ^ 11 * tau (k / p) else 0 := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have eqc (n : ℕ) (hn : 0 < n) : (tau n : ℂ) = MordellHecke.a n := by
    rw [tau, MordellReduction.tau_eq_frozen n hn]
    exact GoldbachMomentShadow.frozenTauFourier n
  have h := MordellHecke.fourierRecurrence hp k
  rw [← eqc _ (Nat.mul_pos hp.pos hk), ← eqc _ hp.pos, ← eqc _ hk] at h
  by_cases hd : p ∣ k
  · rw [if_pos hd, ← eqc _ (Nat.div_pos (Nat.le_of_dvd hk hd) hp.pos)] at h
    rw [if_pos hd, eq_sub_iff_add_eq]
    exact_mod_cast h
  · rw [if_neg hd, add_zero] at h
    rw [if_neg hd, sub_zero]
    exact_mod_cast h

private theorem tau_prime_pow_add_two {p : ℕ} (hp : p.Prime) (m : ℕ) :
    tau (p ^ (m + 2)) = tau p * tau (p ^ (m + 1)) - (p : ℤ) ^ 11 * tau (p ^ m) := by
  have hdvd : p ∣ p ^ (m + 1) := by
    rw [pow_succ']
    exact dvd_mul_right _ _
  have hdiv : p ^ (m + 1) / p = p ^ m := by
    rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
  rw [pow_succ' p (m + 1), tau_mul_prime hp (pow_pos hp.pos _), if_pos hdvd, hdiv]

theorem tau_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) :
    tau (p ^ m) = tau p * tau (p ^ (m - 1)) - (p : ℤ) ^ 11 * tau (p ^ (m - 2)) := by
  have h := tau_prime_pow_add_two hp (m - 2)
  rwa [show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] at h

private theorem pow_eight_modTwo (f : PowerSeries (ZMod 2)) :
    f.expand 8 (by decide) = f ^ 8 := by
  have hfrob : iterateFrobenius (ZMod 2) 2 3 = RingHom.id _ := by
    apply RingHom.ext
    intro x
    fin_cases x <;> decide
  simpa only [hfrob, PowerSeries.map_id, id_eq, show (2 : ℕ) ^ 3 = 8 from rfl] using
    (PowerSeries.map_iterateFrobenius_expand 2 (by decide) f 3)

private theorem tau_modTwo (m : ℕ) :
    (tau (m + 1) : ZMod 2) ≠ 0 ↔ ∃ t : ℕ, m = 8 * (t + 1).choose 2 := by
  let cast : ℤ →+* ZMod 2 := Int.castRingHom _
  let f : PowerSeries (ZMod 2) := PowerSeries.map cast MetaMathlibExt.jacobiCubeSeries
  have hcast : (tau (m + 1) : ZMod 2) = (f.expand 8 (by decide)).coeff m := by
    rw [tau, MordellReduction.tau_eq_frozen (m + 1) (by omega), GoldbachShortDisplacements.frozenPentagonal,
      show (24 : ℕ) = 3 * 8 from rfl, pow_mul, MetaMathlibExt.pentagonalSeries_pow_three]
    change cast (PowerSeries.coeff m (MetaMathlibExt.jacobiCubeSeries ^ 8)) = _
    rw [← PowerSeries.coeff_map cast, map_pow, ← pow_eight_modTwo]
  rw [hcast]
  constructor
  · intro h
    have hd : 8 ∣ m := by
      by_contra hnd
      exact h (PowerSeries.coeff_expand_of_not_dvd 8 (by decide) f hnd)
    obtain ⟨q, rfl⟩ := hd
    rw [PowerSeries.coeff_expand_mul] at h
    by_cases ht : ∃ t : ℕ, (t + 1).choose 2 = q
    · obtain ⟨t, ht⟩ := ht
      exact ⟨t, by rw [ht]⟩
    · exfalso
      apply h
      dsimp only [f]
      rw [PowerSeries.coeff_map,
        MetaMathlibExt.coeff_jacobiCubeSeries_eq_zero (fun t he => ht ⟨t, he⟩), map_zero]
  · rintro ⟨t, rfl⟩
    rw [PowerSeries.coeff_expand_mul]
    dsimp only [f]
    rw [PowerSeries.coeff_map, MetaMathlibExt.coeff_jacobiCubeSeries_triangle]
    change (((-1 : ℤ) ^ t * (2 * (t : ℤ) + 1) : ℤ) : ZMod 2) ≠ 0
    push_cast
    have htwo : (2 : ZMod 2) = 0 := by decide
    have hneg : (-1 : ZMod 2) = 1 := by decide
    simp [htwo, hneg]

theorem tau_parity {n : ℕ} (hn : 0 < n) :
    ¬ ((2 : ℤ) ∣ tau n) ↔ Odd n ∧ IsSquare n := by
  have hcast : (tau n : ZMod 2) = 0 ↔ (2 : ℤ) ∣ tau n :=
    ZMod.intCast_zmod_eq_zero_iff_dvd _ 2
  rw [← hcast]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change (tau (m + 1) : ZMod 2) ≠ 0 ↔ Odd (m + 1) ∧ IsSquare (m + 1)
  rw [tau_modTwo]
  constructor
  · rintro ⟨t, ht⟩
    have hsq : m + 1 = (2 * t + 1) * (2 * t + 1) := by
      nlinarith only [ht, MetaMathlibExt.two_mul_choose_two_succ t]
    refine ⟨?_, ⟨2 * t + 1, hsq⟩⟩
    have ho : Odd (2 * t + 1) := ⟨t, rfl⟩
    rw [hsq]
    exact ho.mul ho
  · rintro ⟨ho, ⟨u, hu⟩⟩
    rw [hu] at ho
    obtain ⟨t, ht⟩ := (Nat.odd_mul.mp ho).1
    rw [ht] at hu
    exact ⟨t, by nlinarith only [hu, MetaMathlibExt.two_mul_choose_two_succ t]⟩

/-- At primes dividing their first coefficient, the n-th prime-power term
is divisible by p^n. -/
theorem pow_dvd_tau_pow {p : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ tau p) (m : ℕ) :
    (p : ℤ) ^ m ∣ tau (p ^ m) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hdvd
  | more m ih₀ ih₁ =>
    rw [tau_prime_pow_add_two hp]
    apply dvd_sub
    · rw [pow_succ' _ (m + 1)]
      exact mul_dvd_mul hdvd ih₁
    · rw [show m + 2 = 2 + m by omega, pow_add]
      exact mul_dvd_mul (pow_dvd_pow _ (by decide : (2 : ℕ) ≤ 11)) ih₀

end

end RamanujanTauMissesPrimes
