import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

private theorem pow_dvd_choose_of_unit_coprime {p e n k : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    (hpe : p ^ e ∣ n) (hpk : ¬ p ∣ k) (hk : 0 < k) (hkN : k ≤ n) : p ^ e ∣ n.choose k := by
  have hn0 : n ≠ 0 := by omega
  have hc : n.choose k ≠ 0 := (Nat.choose_pos hkN).ne'
  rw [hp.pow_dvd_iff_le_factorization hc]
  have hnb : Nat.log p n < n + e + 1 := by
    have h1 : Nat.log p n < n := Nat.log_lt_self p hn0
    omega
  have hfac := Nat.factorization_choose hp hkN hnb
  rw [hfac]
  have hsub : (Finset.Ico 1 (e + 1) : Finset ℕ) ⊆ Finset.filter (fun i => p ^ i ≤ k % p ^ i + (n - k) % p ^ i) (Finset.Ico 1 (n + e + 1)) := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    have hi1 : 1 ≤ i := hi.1
    have hie_lt : i < e + 1 := hi.2
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hie : p ^ i ∣ n := dvd_trans (pow_dvd_pow p (by omega)) hpe
    have hmod0 : n % p ^ i = 0 := Nat.mod_eq_zero_of_dvd hie
    have hmodk : k % p ^ i ≠ 0 := by
      intro hzero
      have hpi : p ∣ p ^ i := dvd_pow_self p (by omega)
      exact hpk (dvd_trans hpi (Nat.dvd_of_mod_eq_zero hzero))
    have hpos : 0 < k % p ^ i := Nat.pos_of_ne_zero hmodk
    have hlt1 : k % p ^ i < p ^ i := Nat.mod_lt _ (pow_pos hp.pos i)
    have hlt2 : (n - k) % p ^ i < p ^ i := Nat.mod_lt _ (pow_pos hp.pos i)
    set u := k % p ^ i with hu
    set v := (n - k) % p ^ i with hv
    have hsum_mod : (u + v) % (p ^ i) = (k + (n - k)) % (p ^ i) := by
      exact Nat.ModEq.add (Nat.mod_modEq k _) (Nat.mod_modEq (n - k) _)
    rw [add_tsub_cancel_of_le hkN, hmod0] at hsum_mod
    have hd : p ^ i ∣ (u + v) := Nat.dvd_of_mod_eq_zero hsum_mod
    have huvpos : 0 < u + v := Nat.lt_of_lt_of_le hpos (Nat.le_add_right u v)
    exact Nat.le_of_dvd huvpos hd
  have hle := Finset.card_le_card hsub
  have hc1 : (Finset.Ico 1 (e + 1)).card = e := by simp
  rw [hc1] at hle
  exact hle

theorem Conjectures.ArxivProblems.EvenBand1305751357DvdChoose : (∀ r k : ℕ, r % 397852 = 198927 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 1305751357 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk2 hkN hcop
  have hpe : 1305751357 ∣ 2 ^ r + 2 := by
    have h2pow : (2:ℕ) ^ 397852 ≡ 1 [MOD 1305751357] := by decide +kernel
    have hr_eq : r = 397852 * (r / 397852) + 198927 := by omega
    have heq : (2:ℕ) ^ r ≡ 2 ^ 198927 [MOD 1305751357] := by
      rw [hr_eq, pow_add, pow_mul]
      have hm := Nat.ModEq.mul_right (2 ^ 198927) (Nat.ModEq.pow (r / 397852) h2pow)
      rw [one_pow, one_mul] at hm
      exact hm
    have hfin : (2:ℕ) ^ r + 2 ≡ 0 [MOD 1305751357] := by
      calc (2:ℕ) ^ r + 2 ≡ 2 ^ 198927 + 2 [MOD 1305751357] := heq.add_right 2
        _ ≡ 0 [MOD 1305751357] := by decide +kernel
    exact Nat.modEq_zero_iff_dvd.mp hfin
  have hpN : (1093 : ℕ) ∣ 2 ^ r + 2 := by
    have h1 : (1093 : ℕ) ∣ 1305751357 := dvd_pow_self _ (by norm_num : (3:ℕ) ≠ 0)
    exact dvd_trans h1 hpe
  have hpk : ¬ 1093 ∣ k := by
    intro hkdiv
    have hd : 1093 ∣ Nat.gcd k (2 ^ r + 2) := Nat.dvd_gcd hkdiv hpN
    rw [hcop.gcd_eq_one] at hd
    norm_num at hd
  exact pow_dvd_choose_of_unit_coprime (by norm_num : Nat.Prime 1093) (by norm_num : (1:ℕ) ≤ 3) hpe hpk (by omega) (by omega)
