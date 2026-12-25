import Mathlib

theorem Conjectures.Goldbach.RoughKummerBernoulliAndExtensionDegree : (by
  classical
  exact
    (∀ q r N : ℕ, 1 ≤ q →
      1 + (q - 1) * r ≤ q ^ r ∧ (q ^ r ≤ N → 1 + (q - 1) * r ≤ N)) ∧
    (∀ q r N d : ℕ, 1 ≤ q → q ^ r ≤ N → d ≤ q - 1 → q ^ r * d ≤ N * (q - 1)) ∧
    (∀ (G : Type) [Group G] [Fintype G] (q sK r : ℕ) (ωK ω : G),
      Nat.Prime q → 1 ≤ sK → orderOf ωK = q ^ sK → ω ^ (q ^ r) = ωK →
      orderOf ω = q ^ (sK + r)) ∧
    (∀ q QK sK r b : ℕ,
      Nat.Prime q → 3 ≤ q → 2 ≤ QK → 1 ≤ sK → 1 ≤ b →
      padicValNat q (QK - 1) = sK → q ^ (sK + r) ∣ (QK ^ b - 1) →
      q ^ r ∣ b ∧ q ^ r ≤ b)) := by
  classical
  have kum1 : ∀ q r N : ℕ, 1 ≤ q → 1 + (q - 1) * r ≤ q ^ r ∧ (q ^ r ≤ N → 1 + (q - 1) * r ≤ N) := by
      intro q r N hq
      have h1 : 1 + (q - 1) * r ≤ q ^ r := by
        induction r with
        | zero => simp
        | succ r ih =>
          rw [pow_succ]
          have hpos : 0 < q ^ r := pow_pos (by omega) _
          have hle : q - 1 ≤ (q - 1) * q ^ r := Nat.le_mul_of_pos_right _ hpos
          have hqm : (q - 1) + 1 = q := by omega
          have hstep : q ^ r * q = q ^ r + (q - 1) * q ^ r := by
            calc q ^ r * q = q ^ r * ((q - 1) + 1) := by rw [hqm]
              _ = q ^ r + (q - 1) * q ^ r := by ring
          have hgoal_le : 1 + (q - 1) * (r + 1) ≤ q ^ r + (q - 1) * q ^ r := by
            have : (q - 1) * (r + 1) = (q - 1) * r + (q - 1) := by ring
            omega
          linarith
      exact ⟨h1, fun hN => le_trans h1 hN⟩
  have kum2 : ∀ q r N d : ℕ, 1 ≤ q → q ^ r ≤ N → d ≤ q - 1 → q ^ r * d ≤ N * (q - 1) := by
      intro q r N d hq hqr hd
      exact Nat.mul_le_mul hqr hd
  have kum3 : ∀ (G : Type) [Group G] [Fintype G] (q sK r : ℕ) (ωK ω : G), Nat.Prime q → 1 ≤ sK → orderOf ωK = q ^ sK → ω ^ (q ^ r) = ωK → orderOf ω = q ^ (sK + r) := by
      intro G _ _ q sK r ωK ω hq _ hord hpow
      have hdvd : orderOf ω ∣ q ^ (sK + r) := by
        apply orderOf_dvd_of_pow_eq_one
        have hwK : ωK ^ (q ^ sK) = 1 := by rw [← hord]; exact pow_orderOf_eq_one ωK
        calc ω ^ (q ^ (sK + r)) = (ω ^ (q ^ r)) ^ (q ^ sK) := by rw [← pow_mul]; congr 1; ring
          _ = (ωK) ^ (q ^ sK) := by rw [hpow]
          _ = 1 := hwK
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hq).mp hdvd
      have hpow_ord := orderOf_pow ω (n := q ^ r)
      rw [hpow, hord, hk_eq] at hpow_ord
      have hq0 : 0 < q := hq.pos
      by_cases hkr : k ≤ r
      · have hgcd : Nat.gcd (q ^ k) (q ^ r) = q ^ k := Nat.gcd_eq_left (pow_dvd_pow q hkr)
        rw [hgcd, Nat.div_self (pow_pos hq0 k)] at hpow_ord
        have hs0 : sK = 0 := by
          have : q ^ sK = q ^ 0 := by rw [hpow_ord]; simp
          exact Nat.pow_right_injective hq.one_lt this
        omega
      · have hrk : r ≤ k := by omega
        have hgcd : Nat.gcd (q ^ k) (q ^ r) = q ^ r := Nat.gcd_eq_right (pow_dvd_pow q hrk)
        rw [hgcd] at hpow_ord
        have hdiv_eq : q ^ k / q ^ r = q ^ (k - r) := by
          rw [Nat.div_eq_iff_eq_mul_right (pow_pos hq0 r) (pow_dvd_pow q hrk)]
          rw [← pow_add]
          congr 1
          omega
        rw [hdiv_eq] at hpow_ord
        have hkr_eq : sK = k - r := Nat.pow_right_injective hq.one_lt hpow_ord
        rw [hk_eq]
        congr 1
        omega
  have kum4 : ∀ q QK sK r b : ℕ, Nat.Prime q → 3 ≤ q → 2 ≤ QK → 1 ≤ sK → 1 ≤ b → padicValNat q (QK - 1) = sK → q ^ (sK + r) ∣ (QK ^ b - 1) → q ^ r ∣ b ∧ q ^ r ≤ b := by
      intro q QK sK r b hq hq3 hQ2 hs1 hb1 hval hdiv
      have hodd : Odd q := by
        rcases hq.eq_two_or_odd with h2 | ho
        · omega
        · rw [Nat.odd_iff]
          exact ho
      have hQKm1_ne : QK - 1 ≠ 0 := by omega
      have hpow_dvd_base : q ^ sK ∣ (QK - 1) := by
        rw [Nat.pow_dvd_iff_le_multiplicity hq.ne_one hQKm1_ne, ← Nat.padicValNat_def, hval]
      have hq_dvd_QKm1 : q ∣ (QK - 1) := dvd_trans (dvd_pow_self q (by omega : sK ≠ 0)) hpow_dvd_base
      have hq_not_QK : ¬ q ∣ QK := by
        intro hdq
        have h2 : q ∣ 1 := by
          have hsub : QK - (QK - 1) = 1 := by omega
          rw [← hsub]
          exact Nat.dvd_sub hdq hq_dvd_QKm1
        have h1 : q = 1 := Nat.eq_one_of_dvd_one h2
        omega
      have hlte := Nat.emultiplicity_pow_sub_pow hq hodd hq_dvd_QKm1 hq_not_QK b
      simp only [one_pow] at hlte
      have hn1 : QK ^ b - 1 ≠ 0 := by
        have h1 : 1 < QK ^ b := one_lt_pow₀ (by omega : 1 < QK) (by omega : b ≠ 0)
        omega
      have hmn := congrArg ENat.toNat hlte
      rw [← multiplicity_eq_emultiplicity_of_ne_one hq.ne_one hn1,
          ← multiplicity_eq_emultiplicity_of_ne_one hq.ne_one hQKm1_ne,
          ← multiplicity_eq_emultiplicity_of_ne_one hq.ne_one (by omega : b ≠ 0)] at hmn
      have hne_top1 : ((multiplicity q (QK - 1) : ENat)) ≠ ⊤ := ENat.coe_ne_top _
      have hne_top2 : ((multiplicity q b : ENat)) ≠ ⊤ := ENat.coe_ne_top _
      rw [ENat.toNat_add hne_top1 hne_top2] at hmn
      simp only [ENat.toNat_natCast] at hmn
      have hvA : multiplicity q (QK - 1) = sK := by
        rw [← Nat.padicValNat_def, hval]
      have hpow_dvd_mult : sK + r ≤ multiplicity q (QK ^ b - 1) := by
        rw [Nat.pow_dvd_iff_le_multiplicity hq.ne_one hn1] at hdiv
        exact hdiv
      rw [hvA] at hmn
      have hb_mult : r ≤ multiplicity q b := by omega
      have hdvd_b : q ^ r ∣ b := by
        rw [Nat.pow_dvd_iff_le_multiplicity hq.ne_one (by omega : b ≠ 0)]
        exact hb_mult
      refine ⟨hdvd_b, Nat.le_of_dvd (by omega) hdvd_b⟩
  exact ⟨kum1, kum2, kum3, kum4⟩
