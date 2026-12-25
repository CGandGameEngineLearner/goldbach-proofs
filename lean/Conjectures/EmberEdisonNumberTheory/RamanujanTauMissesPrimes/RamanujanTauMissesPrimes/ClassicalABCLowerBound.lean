import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.RamanujanTauMissesPrimes.ClassicalQuadraticRecurrence
import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.RamanujanTauMissesPrimes.solution

/-! Apply ABC to the norm identity of the Hecke recurrence. -/

namespace RamanujanTauMissesPrimes

private theorem prime_pow_eleven_not_square {p : ℕ} (hp : p.Prime) :
    ¬ IsSquare ((p : ℤ) ^ 11) := by
  intro h
  have he := (Int.isSquare_iff_nonneg_even_factorization.mp h).2 p hp
  rw [Int.natAbs_pow, Int.natAbs_natCast, Nat.factorization_pow_self hp] at he
  exact (by decide : ¬ Even (11 : ℕ)) he

private theorem half_tau_discriminant_pos {p : ℕ} (hp : p.Prime) {b : ℤ}
    (hτ : tau p = 2 * b) (hD : (tau p) ^ 2 ≤ 4 * (p : ℤ) ^ 11) :
    0 < (p : ℤ) ^ 11 - b ^ 2 := by
  rw [hτ] at hD
  have hle : b ^ 2 ≤ (p : ℤ) ^ 11 := by nlinarith only [hD]
  have hne : b ^ 2 ≠ (p : ℤ) ^ 11 := by
    intro h
    exact prime_pow_eleven_not_square hp (h ▸ IsSquare.sq b)
  exact sub_pos.mpr (lt_of_le_of_ne hle hne)

private theorem coprime_norm_summands {p d T U M : ℕ} (hp : p.Prime) (hM : 0 < M)
    (hT : ¬ p ∣ T) (hNorm : T ^ 2 + d * U ^ 2 = p ^ M) :
    Nat.Coprime (T ^ 2) (d * U ^ 2) := by
  have h : Nat.Coprime (T ^ 2) (p ^ M) :=
    ((hp.coprime_iff_not_dvd.mpr hT).symm.pow_left 2).pow_right M
  exact Nat.coprime_self_add_right.mp (hNorm ▸ h)

private theorem norm_radical_le {p d T U M : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hT : 0 < T) (hU : 0 < U) (hM : 0 < M) :
    Nat.radical (T ^ 2 * (d * U ^ 2) * p ^ M) ≤ T * (d * U) * p := by
  calc
    _ ≤ Nat.radical (T ^ 2 * (d * U ^ 2)) * Nat.radical (p ^ M) :=
      _root_.radical_mul_le _ _
    _ ≤ (Nat.radical (T ^ 2) * (Nat.radical d * Nat.radical (U ^ 2))) *
        Nat.radical (p ^ M) := by
      gcongr
      exact (_root_.radical_mul_le _ _).trans (by gcongr; exact _root_.radical_mul_le _ _)
    _ = Nat.radical T * (Nat.radical d * Nat.radical U) * p := by
      rw [radical_pow _ _ hp.pos hM, radical_prime p hp, radical_pow _ _ hT (by decide),
        radical_pow _ _ hU (by decide)]
    _ ≤ _ := by
      gcongr <;> exact radical_le_self _ (by assumption)

private theorem norm_lower_bound {K P t d u : ℝ} {M : ℕ}
    (hK : 0 < K) (hP : 0 < P) (ht : 0 ≤ t) (hd : 0 ≤ d) (hu : 0 < u)
    (htsq : t ^ 2 ≤ P ^ M) (hdP : d ≤ P ^ (11 : ℕ))
    (habc : P ^ M ≤ K * (t * (d * u) * P) ^ ((1 : ℝ) + 1 / 3)) :
    K ^ (-(3 : ℝ) / 4) * P ^ ((M : ℝ) / 4 - 12) ≤ u := by
  have hT : t ≤ P ^ ((M : ℝ) / 2) := by
    have hs : (P ^ ((M : ℝ) / 2)) ^ (2 : ℕ) = P ^ M := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hP.le,
        show (M : ℝ) / 2 * ((2 : ℕ) : ℝ) = M by push_cast; ring,
        Real.rpow_natCast]
    have := abs_le_of_sq_le_sq (htsq.trans_eq hs.symm) (by positivity)
    simpa [abs_of_nonneg ht] using this
  have hRad : t * (d * u) * P ≤ P ^ ((M : ℝ) / 2 + 12) * u := by
    calc
      _ ≤ P ^ ((M : ℝ) / 2) * (P ^ (11 : ℕ) * u) * P := by gcongr
      _ = P ^ ((M : ℝ) / 2 + 12) * u := by
        rw [Real.rpow_add hP, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (12 : ℕ) = 11 + 1 by decide, pow_add, pow_one]
        ring
  have hBound : P ^ M ≤ K * (P ^ ((M : ℝ) / 2 + 12) * u) ^ ((1 : ℝ) + 1 / 3) :=
    habc.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hRad (by positivity)) hK.le)
  have hDiv := (div_le_iff₀ hK).mpr (by simpa only [mul_comm K] using hBound)
  have hPow := Real.rpow_le_rpow (by positivity) hDiv (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  rw [← Real.rpow_mul (by positivity : 0 ≤ P ^ ((M : ℝ) / 2 + 12) * u),
    show ((1 : ℝ) + 1 / 3) * (3 / 4) = 1 by norm_num, Real.rpow_one,
    div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_neg hK.le, ← Real.rpow_natCast P M, ← Real.rpow_mul hP.le] at hPow
  have hPowP : 0 < P ^ ((M : ℝ) / 2 + 12) := by positivity
  have hCancel := (div_le_iff₀ hPowP).mpr (by simpa only [mul_comm _ u] using hPow)
  rw [mul_comm, mul_div_assoc, ← Real.rpow_sub hP,
    show (M : ℝ) * (3 / 4) - ((M : ℝ) / 2 + 12) = (M : ℝ) / 4 - 12 by ring,
    show -((3 : ℝ) / 4) = -(3 : ℝ) / 4 by ring] at hCancel
  exact hCancel

/-- A lower bound uniform in both the prime and the exponent. -/
theorem tau_pow_abc_lower_bound (hABC : ABC)
    (hDeligne : ∀ p : ℕ, p.Prime → tau p ^ 2 ≤ 4 * (p : ℤ) ^ 11) :
    ∃ c : ℝ, 0 < c ∧ ∀ p m : ℕ, p.Prime → ¬ ((p : ℤ) ∣ tau p) →
      c * (p : ℝ) ^ (11 * ((m : ℝ) + 1) / 4 - 12) ≤ |(tau (p ^ m) : ℝ)| := by
  obtain ⟨K, hK, hABC⟩ := hABC (1 / 3) (by norm_num)
  refine ⟨K ^ (-(3 : ℝ) / 4), by positivity, ?_⟩
  intro p m hp hpτ
  have hτeven : (2 : ℤ) ∣ tau p := by
    by_contra h
    have he := (Nat.isSquare_iff_even_factorization.mp ((tau_parity hp.pos).mp h).2) p hp
    rw [hp.factorization_self] at he
    exact (by decide : ¬ Even (1 : ℕ)) he
  obtain ⟨b, hτ⟩ := hτeven
  let d : ℤ := (p : ℤ) ^ 11 - b ^ 2
  let t : ℤ := quadraticReal b d (m + 1)
  let u : ℤ := quadraticImag b d (m + 1)
  let D : ℕ := d.toNat
  let T : ℕ := t.natAbs
  let U : ℕ := u.natAbs
  let M : ℕ := 11 * (m + 1)
  have hd : 0 < d := half_tau_discriminant_pos hp hτ (hDeligne p hp)
  have hdCast : (D : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hD : 0 < D := by exact_mod_cast (show 0 < (D : ℤ) by rwa [hdCast])
  have huτ : tau (p ^ m) = u := tau_pow_eq_quadraticImag hp hτ m
  have hM : 0 < M := by dsimp [M]; omega
  letI : Fact p.Prime := ⟨hp⟩
  have hdMod : (d : ZMod p) = -(b : ZMod p) ^ 2 := by
    dsimp [d]
    push_cast
    simp
  have hτMod : (tau p : ZMod p) ≠ 0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hpτ
  have h2b : (2 * (b : ZMod p)) ≠ 0 := by
    rw [hτ] at hτMod
    push_cast at hτMod
    exact hτMod
  have hb : (b : ZMod p) ≠ 0 := by
    intro h
    exact h2b (by rw [h, mul_zero])
  obtain ⟨htMod, huMod⟩ := quadraticPower_mod hdMod m
  have htNZ : (t : ZMod p) ≠ 0 := by
    change ((quadraticReal b d (m + 1) : ℤ) : ZMod p) ≠ 0
    rw [htMod]
    exact mul_ne_zero hb (pow_ne_zero _ h2b)
  have huNZ : (u : ZMod p) ≠ 0 := by
    change ((quadraticImag b d (m + 1) : ℤ) : ZMod p) ≠ 0
    rw [huMod]
    exact pow_ne_zero _ h2b
  have hT : ¬ p ∣ T := by
    intro h
    exact htNZ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr h))
  have hTpos : 0 < T := Nat.pos_of_ne_zero (fun h => hT (by simp [h]))
  have hUpos : 0 < U := Int.natAbs_pos.mpr (fun h => huNZ (by simp [h]))
  have hNormInt : t ^ 2 + d * u ^ 2 = (p : ℤ) ^ M := by
    change quadraticReal b d (m + 1) ^ 2 + d * quadraticImag b d (m + 1) ^ 2 = _
    rw [quadraticNorm, show b ^ 2 + d = (p : ℤ) ^ 11 by dsimp [d]; ring, ← pow_mul]
    rfl
  have hNorm : T ^ 2 + D * U ^ 2 = p ^ M := by
    exact_mod_cast (show (T : ℤ) ^ 2 + (D : ℤ) * (U : ℤ) ^ 2 = (p : ℤ) ^ M by
      rw [hdCast]
      simpa only [T, U, Int.natAbs_pow_two] using hNormInt)
  have hABC' := hABC (T ^ 2) (D * U ^ 2) (p ^ M) (by positivity) (by positivity)
    (pow_pos hp.pos _) (coprime_norm_summands hp hM hT hNorm) hNorm
  push_cast at hABC'
  have hRad : (Nat.radical (T ^ 2 * (D * U ^ 2) * p ^ M) : ℝ) ≤
      (T : ℝ) * ((D : ℝ) * (U : ℝ)) * (p : ℝ) := by
    exact_mod_cast norm_radical_le hp hD hTpos hUpos hM
  have hBound := hABC'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hRad (by norm_num)) hK.le)
  have htSq : (T : ℝ) ^ (2 : ℕ) ≤ (p : ℝ) ^ M := by
    exact_mod_cast (show T ^ 2 ≤ p ^ M by rw [← hNorm]; exact Nat.le_add_right _ _)
  have hdP : (D : ℝ) ≤ (p : ℝ) ^ (11 : ℕ) := by
    exact_mod_cast (show (D : ℤ) ≤ (p : ℤ) ^ (11 : ℕ) by
      rw [hdCast]
      exact sub_le_self _ (sq_nonneg b))
  have hFinal := norm_lower_bound hK (by exact_mod_cast hp.pos)
    (Nat.cast_nonneg T) (Nat.cast_nonneg D) (by exact_mod_cast hUpos) htSq hdP hBound
  simpa only [M, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, U, ← huτ,
    natAbs_cast_eq_abs_cast] using hFinal

end RamanujanTauMissesPrimes
