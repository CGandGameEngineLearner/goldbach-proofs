import Mathlib

theorem Conjectures.Goldbach.OneSidedThreeTargetWheelExclusion : (∀ x5 x8 t : ℕ,
  Even x5 → 6 ≤ x5 → 3 * x8 ≤ 2 * x5 → 2 * x5 ≤ 6 * x8 →
  t = x5 - 2 - x8 →
  t + 2 + x8 = x5 ∧ t + x8 + 2 = x5 ∧ (t + 4) + x8 = x5 + 2 ∧
  t % 2 = x8 % 2 ∧ (t + 2) % 2 = x8 % 2 ∧ (t + 4) % 2 = x8 % 2 ∧
  ((3 ∣ t ∧ ¬ 3 ∣ t + 2 ∧ ¬ 3 ∣ t + 4) ∨
    (¬ 3 ∣ t ∧ 3 ∣ t + 2 ∧ ¬ 3 ∣ t + 4) ∨
    (¬ 3 ∣ t ∧ ¬ 3 ∣ t + 2 ∧ 3 ∣ t + 4)) ∧
  ¬ (Nat.Coprime t 30 ∧ Nat.Coprime (t + 2) 30 ∧
    Nat.Coprime (t + 4) 30) ∧
  (Nat.Coprime t 30 → Odd t ∧ ¬ 3 ∣ t ∧ ¬ 5 ∣ t ∧ Odd x8) ∧
  (Nat.Coprime (t + 2) 30 → Odd (t + 2) ∧ ¬ 3 ∣ t + 2 ∧
    ¬ 5 ∣ t + 2 ∧ Odd x8) ∧
  (Nat.Coprime (t + 4) 30 → Odd (t + 4) ∧ ¬ 3 ∣ t + 4 ∧
    ¬ 5 ∣ t + 4 ∧ Odd x8) ∧
  (Even x8 → ¬ Nat.Coprime t 30 ∧ ¬ Nat.Coprime (t + 2) 30 ∧
    ¬ Nat.Coprime (t + 4) 30)) := by
  intro x5 x8 t hev h6 h1 h2 ht
  obtain ⟨r, hr⟩ := hev
  have hsum : t + 2 + x8 = x5 := by omega
  have hpar : t % 2 = x8 % 2 := by omega
  have hpar2 : (t + 2) % 2 = x8 % 2 := by omega
  have hpar4 : (t + 4) % 2 = x8 % 2 := by omega
  have htri : (3 ∣ t ∧ ¬ 3 ∣ t + 2 ∧ ¬ 3 ∣ t + 4) ∨
      (¬ 3 ∣ t ∧ 3 ∣ t + 2 ∧ ¬ 3 ∣ t + 4) ∨
      (¬ 3 ∣ t ∧ ¬ 3 ∣ t + 2 ∧ 3 ∣ t + 4) := by
    have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod with h | h | h
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
  have hcop : ∀ a : ℕ, Nat.Coprime a 30 → Odd a ∧ ¬ 3 ∣ a ∧ ¬ 5 ∣ a := by
    intro a ha
    have hg : Nat.gcd a 30 = 1 := ha
    have key : ∀ d : ℕ, d ∣ a → d ∣ 30 → d = 1 := by
      intro d hd1 hd2
      have hd : d ∣ Nat.gcd a 30 := Nat.dvd_gcd hd1 hd2
      rw [hg] at hd
      exact Nat.dvd_one.mp hd
    refine ⟨?_, ?_, ?_⟩
    · rcases Nat.even_or_odd a with he | ho
      · exfalso
        obtain ⟨k, hk⟩ := he
        have h2d : 2 ∣ a := ⟨k, by omega⟩
        have hbad := key 2 h2d (by decide)
        omega
      · exact ho
    · intro h3d
      have hbad := key 3 h3d (by decide)
      omega
    · intro h5d
      have hbad := key 5 h5d (by decide)
      omega
  have hodd : ∀ a : ℕ, Odd a → a % 2 = x8 % 2 → Odd x8 := by
    intro a ha hp
    rcases Nat.even_or_odd x8 with he | ho
    · obtain ⟨k, hk⟩ := ha
      obtain ⟨m, hm⟩ := he
      omega
    · exact ho
  have himp1 : Nat.Coprime t 30 → Odd t ∧ ¬ 3 ∣ t ∧ ¬ 5 ∣ t ∧ Odd x8 := by
    intro h
    obtain ⟨ho, h3d, h5d⟩ := hcop t h
    exact ⟨ho, h3d, h5d, hodd t ho hpar⟩
  have himp2 : Nat.Coprime (t + 2) 30 →
      Odd (t + 2) ∧ ¬ 3 ∣ t + 2 ∧ ¬ 5 ∣ t + 2 ∧ Odd x8 := by
    intro h
    obtain ⟨ho, h3d, h5d⟩ := hcop (t + 2) h
    exact ⟨ho, h3d, h5d, hodd (t + 2) ho hpar2⟩
  have himp4 : Nat.Coprime (t + 4) 30 →
      Odd (t + 4) ∧ ¬ 3 ∣ t + 4 ∧ ¬ 5 ∣ t + 4 ∧ Odd x8 := by
    intro h
    obtain ⟨ho, h3d, h5d⟩ := hcop (t + 4) h
    exact ⟨ho, h3d, h5d, hodd (t + 4) ho hpar4⟩
  have hnotall : ¬ (Nat.Coprime t 30 ∧ Nat.Coprime (t + 2) 30 ∧
      Nat.Coprime (t + 4) 30) := by
    rintro ⟨ha, hb, hc⟩
    have hna := (hcop t ha).2.1
    have hnb := (hcop (t + 2) hb).2.1
    have hnc := (hcop (t + 4) hc).2.1
    rcases htri with ⟨h, -, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩
    · exact hna h
    · exact hnb h
    · exact hnc h
  have hevenimp : Even x8 → ¬ Nat.Coprime t 30 ∧
      ¬ Nat.Coprime (t + 2) 30 ∧ ¬ Nat.Coprime (t + 4) 30 := by
    intro he
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have ho := (hcop t h).1
      obtain ⟨k, hk⟩ := ho
      obtain ⟨m, hm⟩ := he
      omega
    · intro h
      have ho := (hcop (t + 2) h).1
      obtain ⟨k, hk⟩ := ho
      obtain ⟨m, hm⟩ := he
      omega
    · intro h
      have ho := (hcop (t + 4) h).1
      obtain ⟨k, hk⟩ := ho
      obtain ⟨m, hm⟩ := he
      omega
  exact ⟨by omega, by omega, by omega, hpar, hpar2, hpar4, htri, hnotall,
    himp1, himp2, himp4, hevenimp⟩
