import Mathlib

-- Mathematical route: verified EvenBandQuadrupleDvdChoose, with both exceptional indices excluded.

theorem Conjectures.ArxivProblems.EvenBandNonsharpSixteenDvd : (∀ r k : ℕ, 4 ≤ r → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → k ≠ 2 ^ (r - 2) + 1 → k ≠ 3 * 2 ^ (r - 2) + 1 → 16 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 hklt hcop hk₁ hk₂
  have h2r : 2^r = 2*2^(r-1) := by
    conv_lhs => rw [show r = 1+(r-1) by omega]
    rw [pow_add]
    norm_num
  have h4r : 2^r = 4*2^(r-2) := by
    conv_lhs => rw [show r = 2+(r-2) by omega]
    rw [pow_add]
    norm_num
  have hdivpow (a b : ℕ) (h : a ≤ b) : 2^a ∣ 2^b := by
    refine ⟨2^(b-a), ?_⟩
    rw [← pow_add, Nat.add_sub_of_le h]
  have hcop16 (t : ℕ) (ht : Odd t) : Nat.Coprime 16 t := by
    obtain ⟨u, hu⟩ := ht
    have hm : t % 16 = 1 ∨ t % 16 = 3 ∨ t % 16 = 5 ∨ t % 16 = 7 ∨
        t % 16 = 9 ∨ t % 16 = 11 ∨ t % 16 = 13 ∨ t % 16 = 15 := by omega
    unfold Nat.Coprime
    rw [Nat.gcd_rec]
    rcases hm with h|h|h|h|h|h|h|h <;> rw [h] <;> decide
  have hkodd : Odd k := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨t, ht⟩
    have hd := Nat.dvd_gcd (show 2 ∣ k from ⟨t, by omega⟩)
      (show 2 ∣ 2^r+2 from ⟨2^(r-1)+1, by omega⟩)
    rw [hcop] at hd
    norm_num at hd
  obtain ⟨j, hj⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
  subst k
  have hjodd : Odd j := by
    obtain ⟨t, ht⟩ := hkodd
    exact ⟨t-1, by omega⟩
  have hchoose (t : ℕ) (hp : 0 < t) :
      t * Nat.choose (2^r) t = 2^r * Nat.choose (2^r-1) (t-1) := by
    simpa [Nat.choose_one_right, mul_comm] using (Nat.choose_mul (n := 2^r) (k := t) (s := 1) hp)
  have hend (t : ℕ) (ht : Odd t) (hp : 0 < t) : 16 ∣ Nat.choose (2^r) t := by
    apply (hcop16 t ht).dvd_of_dvd_mul_left
    rw [hchoose t hp]
    exact dvd_mul_of_dvd_left (hdivpow 4 r hr) _
  obtain ⟨s, u, huodd, hu⟩ := Nat.exists_eq_two_pow_mul_odd (show j+1 ≠ 0 by omega)
  obtain ⟨v, hv⟩ := huodd
  have hult : 1 ≤ u := by omega
  have hpowle : 2^s ≤ j+1 := by
    rw [hu]
    simpa using Nat.mul_le_mul_left (2^s) hult
  have hslt : s < r := by
    by_contra! hs
    have h := Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) hs
    omega
  have hs : s ≤ r-3 := by
    by_contra! hs'
    have cases : s = r-1 ∨ s = r-2 := by omega
    rcases cases with e | e
    · rw [e] at hu
      have hu1 : u = 1 := by
        by_contra h
        have hm := Nat.mul_le_mul_left (2^(r-1)) (show 3 ≤ u by omega)
        omega
      rw [hu1, mul_one] at hu
      have hdiv : (j+2) ∣ 2^r+2 := ⟨2, by omega⟩
      have hh := Nat.dvd_gcd (dvd_refl (j+2)) hdiv
      rw [hcop] at hh
      have hle := Nat.le_of_dvd (by decide : 0 < 1) hh
      omega
    · rw [e] at hu
      have hu4 : u < 4 := by
        by_contra! h4
        have hm := Nat.mul_le_mul_left (2^(r-2)) h4
        omega
      have hcases : u = 1 ∨ u = 3 := by omega
      rcases hcases with h1 | h3
      · rw [h1, mul_one] at hu
        exact hk₁ (by omega)
      · rw [h3] at hu
        exact hk₂ (by omega)
  have hpow : 2^r = 2^s * 2^(r-s) := by
    rw [← pow_add, Nat.add_sub_of_le hslt.le]
  have hmidEq : u * Nat.choose (2^r) (j+1) = 2^(r-s) * Nat.choose (2^r-1) j := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : (0 : ℕ) < 2^s)
    calc
      2^s * (u * Nat.choose (2^r) (j+1)) = (j+1) * Nat.choose (2^r) (j+1) := by rw [hu]; ring
      _ = 2^r * Nat.choose (2^r-1) j := by simpa using hchoose (j+1) (by omega)
      _ = 2^s * (2^(r-s) * Nat.choose (2^r-1) j) := by rw [hpow]; ring
  have hmid : 8 ∣ Nat.choose (2^r) (j+1) := by
    have hcop8 : Nat.Coprime 8 u := Nat.Coprime.coprime_dvd_left (by norm_num) (hcop16 u ⟨v,hv⟩)
    apply hcop8.dvd_of_dvd_mul_left
    rw [hmidEq]
    exact dvd_mul_of_dvd_left (hdivpow 3 (r-s) (by omega)) _
  have hpas : Nat.choose (2^r+2) (j+2) =
      Nat.choose (2^r) j + 2*Nat.choose (2^r) (j+1) + Nat.choose (2^r) (j+2) := by
    have e1 := Nat.choose_succ_succ (2^r+1) (j+1)
    have e2 := Nat.choose_succ_succ (2^r) j
    have e3 := Nat.choose_succ_succ (2^r) (j+1)
    linear_combination e1 + e2 + e3
  rw [hpas]
  apply dvd_add _ (hend (j+2) hkodd (by omega))
  apply dvd_add (hend j hjodd (by obtain ⟨a,ha⟩ := hjodd; omega))
  obtain ⟨w, hw⟩ := hmid
  exact ⟨w, by omega⟩
