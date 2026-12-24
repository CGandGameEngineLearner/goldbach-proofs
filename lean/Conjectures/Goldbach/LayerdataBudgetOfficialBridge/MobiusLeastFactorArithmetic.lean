import Mathlib

/-!
Arithmetic interface for the least-prime-factor decomposition.
No prime-distribution estimate or frozen main theorem is claimed.
-/
namespace MobiusLeastFactorArithmetic20261215

theorem quotient_gt_one_of_factor_lt
    (n s b : ℕ) (hn : n = s * b) (hns : s < n) :
    1 < b := by
  by_contra hnot
  have hb : b ≤ 1 := by omega
  have hle : s * b ≤ s := by simpa using Nat.mul_le_mul_left s hb
  omega

theorem layer_empty_if_factor_divides_N
    (N p s b : ℕ) (hN : N = p + s * b)
    (hp : p.Prime) (hs : s.Prime) (hsp : s < p) (hsN : s ∣ N) :
    False := by
  have hsmul : s ∣ s * b := dvd_mul_right s b
  have hsadd : s ∣ p + s * b := by rw [← hN]; exact hsN
  have hsdivp : s ∣ p := (Nat.dvd_add_iff_left hsmul).mpr hsadd
  have heq : s = p := (Nat.prime_dvd_prime_iff_eq hs hp).mp hsdivp
  omega

theorem least_factor_quotient_data
    (n s b : ℕ) (hn : n = s * b)
    (hmin : n.minFac = s) (hsf : Squarefree n) (hb : 1 < b) :
    s.Prime ∧ Squarefree b ∧ s.Coprime b ∧ s < b.minFac := by
  have hprod : Squarefree (s * b) := hn ▸ hsf
  have hcop : s.Coprime b := Nat.coprime_of_squarefree_mul hprod
  have hnp : n ≠ 1 := by
    intro h
    have hbdiv : b ∣ n := by rw [hn]; exact dvd_mul_left b s
    have : b ≤ 1 := Nat.le_of_dvd (by omega) (h ▸ hbdiv)
    omega
  have hsp : s.Prime := hmin ▸ Nat.minFac_prime hnp
  have hbp : b.minFac.Prime := Nat.minFac_prime (by omega)
  have hbdvd : b.minFac ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_right (Nat.minFac_dvd b) s
  have hle : s ≤ b.minFac := by
    rw [← hmin]
    exact Nat.minFac_le_of_dvd hbp.two_le hbdvd
  have hne : s ≠ b.minFac := by
    intro heq
    have hsbdvd : s ∣ b := heq ▸ Nat.minFac_dvd b
    have hsone : s = 1 := Nat.eq_one_of_dvd_coprimes hcop (dvd_refl s) hsbdvd
    exact hsp.ne_one hsone
  exact ⟨hsp, hprod.of_mul_right, hcop, lt_of_le_of_ne hle hne⟩

theorem negative_moebius_eq_quotient
    (n s b : ℕ) (hn : n = s * b) (hs : s.Prime) (hcop : s.Coprime b) :
    -(ArithmeticFunction.moebius n) = ArithmeticFunction.moebius b := by
  rw [hn, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.moebius_apply_prime hs]
  ring

theorem factor_count_le_four
    (s b : ℕ) (hs : 0 < s) (hb : b ≠ 0)
    (hrough : ∀ r, r.Prime → r ∣ b → s ≤ r)
    (hsmall : s * b < s ^ 6) :
    ArithmeticFunction.cardFactors b ≤ 4 := by
  have hprod : s ^ b.primeFactorsList.length ≤ b := by
    calc
      s ^ b.primeFactorsList.length ≤ b.primeFactorsList.prod :=
        List.pow_length_le_prod _ _ (fun r hr =>
          hrough r (Nat.prime_of_mem_primeFactorsList hr)
            (Nat.dvd_of_mem_primeFactorsList hr))
      _ = b := Nat.prod_primeFactorsList hb
  by_contra hnot
  have hlen : 5 ≤ b.primeFactorsList.length := by
    simpa only [ArithmeticFunction.cardFactors_apply] using Nat.succ_le_iff.mpr (lt_of_not_ge hnot)
  have hpow : s ^ 5 ≤ s ^ b.primeFactorsList.length := Nat.pow_le_pow_right hs hlen
  have hmul : s * s ^ 5 ≤ s * b := Nat.mul_le_mul_left s (hpow.trans hprod)
  have heq : s * s ^ 5 = s ^ 6 := by ring
  rw [heq] at hmul
  omega

theorem squarefree_layer_arithmetic
    (N n s b : ℕ) (hn : n = s * b)
    (hmin : n.minFac = s) (hsf : Squarefree n) (hb : 1 < b)
    (hnN : n < N) (hN : N < s ^ 6) :
    s.Prime ∧ Squarefree b ∧ s < b.minFac ∧
      1 ≤ ArithmeticFunction.cardFactors b ∧
      ArithmeticFunction.cardFactors b ≤ 4 ∧
      -(ArithmeticFunction.moebius n) = ArithmeticFunction.moebius b := by
  obtain ⟨hsp, hbSq, hcop, hminb⟩ := least_factor_quotient_data n s b hn hmin hsf hb
  have hcountpos : 0 < ArithmeticFunction.cardFactors b :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hb
  have hsmall : s * b < s ^ 6 := by rw [← hn]; exact hnN.trans hN
  have hrough : ∀ r, r.Prime → r ∣ b → s ≤ r := by
    intro r hr hrdvd
    exact hminb.le.trans (Nat.minFac_le_of_dvd hr.two_le hrdvd)
  exact ⟨hsp, hbSq, hminb, hcountpos,
    factor_count_le_four s b hsp.pos (by omega) hrough hsmall,
    negative_moebius_eq_quotient n s b hn hsp hcop⟩


end MobiusLeastFactorArithmetic20261215
