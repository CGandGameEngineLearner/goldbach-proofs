import Mathlib

theorem Conjectures.Goldbach.PrimitiveNormAnnulusParityCoprime : (∀ m u v d : ℕ,
  8 ≤ m → 3 ∣ m → 1 ≤ u → u ≤ m → 1 ≤ v → v ≤ m →
  Nat.Coprime u v → d = u ^ 2 + v ^ 2 →
  m < 4 * d → 2 * d ≤ m →
  Nat.Prime (m - d) → Nat.Prime (m + d) →
  u ≠ v ∧ 5 ≤ m - d ∧ Odd (m - d) ∧ Odd (m + d) ∧
  ¬ 3 ∣ d ∧ (d % 3 = 1 ∨ d % 3 = 2) ∧
  ¬ 3 ∣ m - d ∧ ¬ 3 ∣ m + d ∧ d < m ∧
  (m - d) + (m + d) = 2 * m ∧ (m + d) - (m - d) = 2 * d ∧
  (m - d) * (m + d) + d ^ 2 = m ^ 2 ∧
  Nat.Coprime (m - d) (m + d) ∧ m - d < m ∧ m < m + d ∧
  u ^ 2 ≤ d ∧ v ^ 2 ≤ d ∧
  (Even m → Odd d) ∧ (Odd m → Even d) ∧
  (Odd d → (Odd u ∧ Even v) ∨ (Even u ∧ Odd v)) ∧
  (Even d → Odd u ∧ Odd v) ∧ ¬ (3 ∣ u ∧ 3 ∣ v)) := by
  intro m u v d hm h3m hu1 hum hv1 hvm hcop hd hm4d h2dm hp1 hp2
  have hm9 : 9 ≤ m := by omega
  have hdpos : 0 < d := by
    rw [hd]
    nlinarith
  have hdm : d < m := by omega
  have hmd5 : 5 ≤ m - d := by omega
  have hodd1 : Odd (m - d) := hp1.odd_of_ne_two (by omega)
  have hodd2 : Odd (m + d) := hp2.odd_of_ne_two (by omega)
  have h3md : ¬ 3 ∣ m - d := by
    intro h
    have h' := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp1).mp h
    omega
  have h3pd : ¬ 3 ∣ m + d := by
    intro h
    have h' := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp2).mp h
    omega
  have h3d : ¬ 3 ∣ d := by
    intro h
    obtain ⟨a, ha⟩ := h3m
    obtain ⟨b, hb⟩ := h
    apply h3md
    use a - b
    omega
  have hdmod : d % 3 = 1 ∨ d % 3 = 2 := by omega
  have huv : u ≠ v := by
    intro h
    subst h
    have hu1' : u = 1 := by
      have hg := Nat.coprime_iff_gcd_eq_one.mp hcop
      rwa [Nat.gcd_self] at hg
    rw [hu1'] at hd
    norm_num at hd
    omega
  have hprod : (m - d) * (m + d) + d ^ 2 = m ^ 2 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hdm.le
    simp only [Nat.add_sub_cancel_left]
    have h : (d + t) ^ 2 = t * (d + t + d) + d ^ 2 := by ring
    omega
  have hcop2 : Nat.Coprime (m - d) (m + d) :=
    (Nat.coprime_primes hp1 hp2).mpr (by omega)
  have hu2d : u ^ 2 ≤ d := by
    rw [hd]
    exact Nat.le_add_right _ _
  have hv2d : v ^ 2 ≤ d := by
    rw [hd]
    exact Nat.le_add_left _ _
  have hpar1 : Even m → Odd d := by
    intro hmE
    obtain ⟨a, ha⟩ := hmE
    obtain ⟨k, hk⟩ := hodd1
    exact ⟨a - k - 1, by omega⟩
  have hpar2 : Odd m → Even d := by
    intro hmO
    obtain ⟨a, ha⟩ := hmO
    obtain ⟨k, hk⟩ := hodd1
    exact ⟨a - k, by omega⟩
  have hdeven_of : (Even u ∧ Even v) ∨ (Odd u ∧ Odd v) → Even d := by
    intro h
    rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    · exact ⟨2 * a ^ 2 + 2 * b ^ 2, by rw [hd, ha, hb]; ring⟩
    · exact ⟨2 * a ^ 2 + 2 * a + 2 * b ^ 2 + 2 * b + 1, by rw [hd, ha, hb]; ring⟩
  have hdodd_of : (Odd u ∧ Even v) ∨ (Even u ∧ Odd v) → Odd d := by
    intro h
    rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    · exact ⟨2 * a ^ 2 + 2 * a + 2 * b ^ 2, by rw [hd, ha, hb]; ring⟩
    · exact ⟨2 * a ^ 2 + 2 * b ^ 2 + 2 * b, by rw [hd, ha, hb]; ring⟩
  have hnot_both_even : ¬ (Even u ∧ Even v) := by
    rintro ⟨huE, hvE⟩
    obtain ⟨a, ha⟩ := huE
    obtain ⟨b, hb⟩ := hvE
    have h2u : 2 ∣ u := ⟨a, by omega⟩
    have h2v : 2 ∣ v := ⟨b, by omega⟩
    have h2g : 2 ∣ Nat.gcd u v := Nat.dvd_gcd h2u h2v
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at h2g
    omega
  have hpar3 : Odd d → (Odd u ∧ Even v) ∨ (Even u ∧ Odd v) := by
    intro hdO
    rcases Nat.even_or_odd u with huE | huO <;> rcases Nat.even_or_odd v with hvE | hvO
    · exfalso
      obtain ⟨k, hk⟩ := hdO
      obtain ⟨r, hr⟩ := hdeven_of (Or.inl ⟨huE, hvE⟩)
      omega
    · exact Or.inr ⟨huE, hvO⟩
    · exact Or.inl ⟨huO, hvE⟩
    · exfalso
      obtain ⟨k, hk⟩ := hdO
      obtain ⟨r, hr⟩ := hdeven_of (Or.inr ⟨huO, hvO⟩)
      omega
  have hpar4 : Even d → Odd u ∧ Odd v := by
    intro hdE
    rcases Nat.even_or_odd u with huE | huO <;> rcases Nat.even_or_odd v with hvE | hvO
    · exfalso
      exact hnot_both_even ⟨huE, hvE⟩
    · exfalso
      obtain ⟨k, hk⟩ := hdodd_of (Or.inr ⟨huE, hvO⟩)
      obtain ⟨r, hr⟩ := hdE
      omega
    · exfalso
      obtain ⟨k, hk⟩ := hdodd_of (Or.inl ⟨huO, hvE⟩)
      obtain ⟨r, hr⟩ := hdE
      omega
    · exact ⟨huO, hvO⟩
  have hnot3 : ¬ (3 ∣ u ∧ 3 ∣ v) := by
    rintro ⟨h3u, h3v⟩
    have h3g : 3 ∣ Nat.gcd u v := Nat.dvd_gcd h3u h3v
    rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at h3g
    omega
  exact ⟨huv, hmd5, hodd1, hodd2, h3d, hdmod, h3md, h3pd, hdm,
    by omega, by omega, hprod, hcop2, by omega, by omega,
    hu2d, hv2d, hpar1, hpar2, hpar3, hpar4, hnot3⟩
