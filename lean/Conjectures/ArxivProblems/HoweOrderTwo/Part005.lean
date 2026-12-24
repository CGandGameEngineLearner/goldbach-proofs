import Conjectures.ArxivProblems.HoweOrderTwo.Part004
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.GroupTheory.Exponent
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Group.Pi.Units

/-
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- Adapted from BPSW.LucasTerminalCharacter in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

open QuadraticAlgebra

set_option maxHeartbeats 3000000 in
theorem dvd_half_iff_twoPart_lt {z L : ℕ} (hz : 0 < z) (hL : 0 < L)
    (h2L : 2 ∣ L) (hzL : z ∣ L) :
    z ∣ L / 2 ↔ z.factorization 2 < L.factorization 2 := by
  obtain ⟨c, hc⟩ := hzL
  have hcn : c ≠ 0 := by intro hh; rw [hc, hh, mul_zero] at hL; omega
  rw [Nat.dvd_div_iff_mul_dvd h2L, hc, Nat.mul_comm 2 z, Nat.mul_dvd_mul_iff_left hz]
  rw [Nat.factorization_mul hz.ne' hcn, Finsupp.add_apply]
  rw [Nat.prime_two.dvd_iff_one_le_factorization hcn]
  omega

set_option maxHeartbeats 3000000 in
theorem prime_Q_character_one_iff_rank_twoPart_lt {p : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hD : (1 - 4 * Q).natAbs.Coprime p) :
    jacobiSym Q p = 1 ↔
      (lucasRankMod 1 Q p hQ).factorization 2 < (lucasPrimeIndex Q p).factorization 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  let A := QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1
  let g : Aˣ := lucasRatio (1 : ZMod p) (Q : ZMod p) (intCast_isUnit_of_coprime Q p hQ)
  have hrank : lucasRankMod 1 Q p hQ = orderOf g := by
    unfold lucasRankMod
    rw [Int.cast_one]
    rfl
  have hDgcd : (1 - 4 * Q).gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hD
  have hindex : ((p : ℤ) - jacobiSym (1 - 4 * Q) p).toNat = lucasPrimeIndex Q p := by
    rcases jacobiSym.eq_one_or_neg_one hDgcd with hplus | hminus
    · simp only [hplus, lucasPrimeIndex, if_pos]
      omega
    · simp only [hminus, lucasPrimeIndex, show (-1 : ℤ) ≠ 1 by decide, if_false]
      omega
  have hLp : 0 < lucasPrimeIndex Q p := by
    unfold lucasPrimeIndex
    split <;> have := hp.two_le <;> omega
  have h2L : 2 ∣ lucasPrimeIndex Q p := by
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    unfold lucasPrimeIndex
    split <;> omega
  have hhalf := prime_lucasRatio_half_period hp hp2 Q hQ hD
  rw [hindex] at hhalf
  have hzL := prime_lucasRank_dvd_primeIndex hp hp2 Q hQ hD
  rw [← dvd_half_iff_twoPart_lt (lucasRankMod_pos 1 Q p hp.ne_zero hQ) hLp h2L hzL]
  rw [hrank]
  constructor
  · intro hchi
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    simpa only [g, hchi, Int.cast_one, map_one, Units.val_one,
      Units.val_pow_eq_pow_val] using hhalf
  · intro hd
    have hpow : g ^ (lucasPrimeIndex Q p / 2) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have hscalar : (jacobiSym Q p : ZMod p) = 1 := by
      apply QuadraticAlgebra.algebraMap_injective (a := -(Q : ZMod p)) (b := (1 : ZMod p))
      rw [map_one]
      change algebraMap (ZMod p) A (jacobiSym Q p : ZMod p) = 1
      rw [← hhalf]
      change (g ^ (lucasPrimeIndex Q p / 2) : A) = 1
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun u : Aˣ => (u : A)) hpow
    have hQgcd : Q.gcd p = 1 := by
      simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hQ
    rcases jacobiSym.eq_one_or_neg_one hQgcd with hplus | hminus
    · exact hplus
    · rw [hminus] at hscalar
      have htwo : (2 : ZMod p) = 0 := by
        norm_num only [Int.cast_neg, Int.cast_one] at hscalar
        linear_combination -hscalar
      have hu : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr
        (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2))
      exact False.elim (hu.ne_zero htwo)

set_option maxHeartbeats 3000000 in
theorem prime_Q_character_neg_one_iff_rank_twoPart_eq {p : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hD : (1 - 4 * Q).natAbs.Coprime p) :
    jacobiSym Q p = -1 ↔
      (lucasRankMod 1 Q p hQ).factorization 2 = (lucasPrimeIndex Q p).factorization 2 := by
  have hLp : lucasPrimeIndex Q p ≠ 0 := by
    unfold lucasPrimeIndex
    split <;> have := hp.two_le <;> omega
  have hrank := (lucasRankMod_pos 1 Q p hp.ne_zero hQ).ne'
  have hle := ((Nat.factorization_le_iff_dvd hrank hLp).mpr
    (prime_lucasRank_dvd_primeIndex hp hp2 Q hQ hD)) 2
  have hiff := prime_Q_character_one_iff_rank_twoPart_lt hp hp2 Q hQ hD
  have hQgcd : Q.gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hQ
  rcases jacobiSym.eq_one_or_neg_one hQgcd with hplus | hminus
  · have hlt := hiff.mp hplus
    simp only [hplus, show (1 : ℤ) ≠ -1 by decide, false_iff]
    omega
  · have hnlt : ¬ (lucasRankMod 1 Q p hQ).factorization 2 <
        (lucasPrimeIndex Q p).factorization 2 := by
      intro hh
      have hh' := hiff.mpr hh
      rw [hminus] at hh'
      norm_num at hh'
    simp only [hminus, true_iff]
    omega

set_option maxHeartbeats 3000000 in
private theorem twoPow_cast_next_zero (v : ℕ) :
    (2 : ZMod (2 ^ (v + 1))) ^ v * 2 = 0 := by
  rw [← pow_succ]
  have hh := (ZMod.natCast_eq_zero_iff (2 ^ (v + 1)) (2 ^ (v + 1))).mpr dvd_rfl
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh

set_option maxHeartbeats 3000000 in
private theorem twoPart_cast_eq_power {a v : ℕ} (ha : a ≠ 0)
    (hval : a.factorization 2 = v) :
    (a : ZMod (2 ^ (v + 1))) = (2 : ZMod (2 ^ (v + 1))) ^ v := by
  obtain ⟨t, d, hd, hshape⟩ := Nat.exists_eq_two_pow_mul_odd ha
  have hdn : d ≠ 0 := by intro hz; simp [hz] at hd
  have hd2 : ¬ 2 ∣ d := by
    intro hh
    exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr hh)
  have ht : t = v := by
    rw [hshape, Nat.factorization_mul (by positivity) hdn, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hd2, add_zero] at hval
    exact hval
  subst t
  obtain ⟨b, hb⟩ := hd
  have hdb : d = 2 * b + 1 := by omega
  rw [hshape, hdb]
  push_cast
  linear_combination (b : ZMod (2 ^ (v + 1))) * twoPow_cast_next_zero v

set_option maxHeartbeats 3000000 in
private theorem twoPart_cast_zero_of_lt {a v : ℕ} (ha : a ≠ 0)
    (hval : v < a.factorization 2) : (a : ZMod (2 ^ (v + 1))) = 0 := by
  exact (ZMod.natCast_eq_zero_iff a _).mpr
    ((Nat.prime_two.pow_dvd_iff_le_factorization ha).mpr (by omega))

set_option maxHeartbeats 3000000 in
private def terminalSign (v : ℕ) (χ : ℤ) : ZMod (2 ^ (v + 1)) :=
  if χ = -1 then 1 + (2 : ZMod (2 ^ (v + 1))) ^ v else 1

set_option maxHeartbeats 3000000 in
private theorem terminalSign_mul {v : ℕ} (hv : 0 < v) (χ ψ : ℤ)
    (hχ : χ = 1 ∨ χ = -1) (hψ : ψ = 1 ∨ ψ = -1) :
    terminalSign v (χ * ψ) = terminalSign v χ * terminalSign v ψ := by
  have hs : ((2 : ZMod (2 ^ (v + 1))) ^ v) ^ 2 = 0 := by
    rw [← pow_mul]
    have hh := (ZMod.natCast_eq_zero_iff (2 ^ (v * 2)) (2 ^ (v + 1))).mpr
      (pow_dvd_pow 2 (by omega : v + 1 ≤ v * 2))
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
  have hu : (1 + (2 : ZMod (2 ^ (v + 1))) ^ v) ^ 2 = 1 := by
    linear_combination hs + twoPow_cast_next_zero v
  rcases hχ with rfl | rfl <;> rcases hψ with rfl | rfl <;> norm_num [terminalSign]
  linear_combination -hu

set_option maxHeartbeats 3000000 in
theorem prime_lucas_character_congruence {p v : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hD : (1 - 4 * Q).natAbs.Coprime p)
    (hval : (lucasRankMod 1 Q p hQ).factorization 2 = v) :
    (p : ZMod (2 ^ (v + 1))) = (jacobiSym (1 - 4 * Q) p : ZMod (2 ^ (v + 1))) *
      terminalSign v (jacobiSym Q p) := by
  have hQgcd : Q.gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hQ
  have hDgcd : (1 - 4 * Q).gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hD
  have hLne : lucasPrimeIndex Q p ≠ 0 := by
    unfold lucasPrimeIndex
    split <;> have := hp.two_le <;> omega
  have hL : (lucasPrimeIndex Q p : ZMod (2 ^ (v + 1))) =
      if jacobiSym Q p = -1 then (2 : ZMod (2 ^ (v + 1))) ^ v else 0 := by
    rcases jacobiSym.eq_one_or_neg_one hQgcd with hplus | hminus
    · rw [hplus, if_neg (by decide : (1 : ℤ) ≠ -1)]
      apply twoPart_cast_zero_of_lt hLne
      rw [← hval]
      exact (prime_Q_character_one_iff_rank_twoPart_lt hp hp2 Q hQ hD).mp hplus
    · rw [hminus, if_pos rfl]
      apply twoPart_cast_eq_power hLne
      exact ((prime_Q_character_neg_one_iff_rank_twoPart_eq hp hp2 Q hQ hD).mp hminus).symm.trans hval
  rcases jacobiSym.eq_one_or_neg_one hDgcd with hDplus | hDminus
  · rcases jacobiSym.eq_one_or_neg_one hQgcd with hQplus | hQminus
    · simp [terminalSign, lucasPrimeIndex, hDplus, hQplus, Nat.cast_sub hp.one_le] at hL ⊢
      linear_combination hL
    · simp [terminalSign, lucasPrimeIndex, hDplus, hQminus, Nat.cast_sub hp.one_le] at hL ⊢
      linear_combination hL
  · rcases jacobiSym.eq_one_or_neg_one hQgcd with hQplus | hQminus
    · simp [terminalSign, lucasPrimeIndex, hDminus, hQplus] at hL ⊢
      linear_combination hL
    · simp [terminalSign, lucasPrimeIndex, hDminus, hQminus] at hL ⊢
      linear_combination hL + twoPow_cast_next_zero v

set_option maxHeartbeats 3000000 in
private theorem twoPart_eq_of_cast_eq_power {a v : ℕ} (ha : a ≠ 0)
    (heq : (a : ZMod (2 ^ (v + 1))) = (2 : ZMod (2 ^ (v + 1))) ^ v) :
    a.factorization 2 = v := by
  have hmdiv : 2 ^ v ∣ a := by
    have hh := congrArg
      (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ v)) (ZMod (2 ^ v))) heq
    simp only [map_natCast, map_pow, map_ofNat] at hh
    have hz : (2 : ZMod (2 ^ v)) ^ v = 0 := by
      have hh' := (ZMod.natCast_eq_zero_iff (2 ^ v) (2 ^ v)).mpr dvd_rfl
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh'
    rw [hz] at hh
    exact (ZMod.natCast_eq_zero_iff a _).mp hh
  have hnext : ¬ 2 ^ (v + 1) ∣ a := by
    intro hh
    have ha0 := (ZMod.natCast_eq_zero_iff a (2 ^ (v + 1))).mpr hh
    have hz : (2 : ZMod (2 ^ (v + 1))) ^ v = 0 := heq.symm.trans ha0
    have hdiv : 2 ^ (v + 1) ∣ 2 ^ v := (ZMod.natCast_eq_zero_iff _ _).mp
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hz)
    have hle := Nat.le_of_dvd (pow_pos (by decide : 0 < 2) v) hdiv
    have hlt : 2 ^ v < 2 ^ (v + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self v)
    omega
  have hlow := (Nat.prime_two.pow_dvd_iff_le_factorization ha).mp hmdiv
  have hnle : ¬ v + 1 ≤ a.factorization 2 := by
    intro hh
    exact hnext ((Nat.prime_two.pow_dvd_iff_le_factorization ha).mpr hh)
  omega

set_option maxHeartbeats 3000000 in
private theorem character_congruence_of_prime_congruences {n v : ℕ}
    (hv : 0 < v) (Q D : ℤ) (hn : n ≠ 0)
    (hQ : Q.natAbs.Coprime n) (hD : D.natAbs.Coprime n)
    (hlocal : ∀ p : ℕ, Nat.Prime p → p ∣ n →
      (p : ZMod (2 ^ (v + 1))) = (jacobiSym D p : ZMod (2 ^ (v + 1))) *
        terminalSign v (jacobiSym Q p)) :
    (n : ZMod (2 ^ (v + 1))) = (jacobiSym D n : ZMod (2 ^ (v + 1))) *
      terminalSign v (jacobiSym Q n) := by
  revert hn hQ hD hlocal
  induction n using Nat.recOnMul with
  | zero => intro hn; exact False.elim (hn rfl)
  | one => intros; simp [terminalSign]
  | prime p hp =>
      intro _ _ _ hl
      exact hl p hp dvd_rfl
  | mul a b iha ihb =>
      intro hn hQ hD hl
      have ha : a ≠ 0 := left_ne_zero_of_mul hn
      have hb : b ≠ 0 := right_ne_zero_of_mul hn
      have had : a ∣ a * b := dvd_mul_right _ _
      have hbd : b ∣ a * b := dvd_mul_left _ _
      have hQa := hQ.of_dvd_right had
      have hQb := hQ.of_dvd_right hbd
      have hA := iha ha hQa (hD.of_dvd_right had)
        (fun p hp hd => hl p hp (hd.trans had))
      have hB := ihb hb hQb (hD.of_dvd_right hbd)
        (fun p hp hd => hl p hp (hd.trans hbd))
      have hJA : jacobiSym Q a = 1 ∨ jacobiSym Q a = -1 := by
        apply jacobiSym.eq_one_or_neg_one
        simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hQa
      have hJB : jacobiSym Q b = 1 ∨ jacobiSym Q b = -1 := by
        apply jacobiSym.eq_one_or_neg_one
        simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hQb
      rw [Nat.cast_mul, hA, hB, jacobiSym.mul_right' D ha hb,
        jacobiSym.mul_right' Q ha hb, Int.cast_mul,
        terminalSign_mul hv _ _ hJA hJB]
      ring

set_option maxHeartbeats 3000000 in
private theorem prime_Q_character_one_of_rank_twoPart_zero {p : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hD : (1 - 4 * Q).natAbs.Coprime p)
    (hval : (lucasRankMod 1 Q p hQ).factorization 2 = 0) : jacobiSym Q p = 1 := by
  apply (prime_Q_character_one_iff_rank_twoPart_lt hp hp2 Q hQ hD).mpr
  rw [hval]
  have hLne : lucasPrimeIndex Q p ≠ 0 := by
    unfold lucasPrimeIndex
    split <;> have := hp.two_le <;> omega
  have h2L : 2 ∣ lucasPrimeIndex Q p := by
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    unfold lucasPrimeIndex
    split <;> omega
  exact Nat.prime_two.factorization_pos_of_dvd hLne h2L

set_option maxHeartbeats 3000000 in
theorem lucas_terminal_character_of_common_rank {n v : ℕ}
    (hn : 1 < n) (ho : Odd n) (Q : ℤ)
    (hQ : Q.natAbs.Coprime n) (hD : (1 - 4 * Q).natAbs.Coprime n)
    (hJ : jacobiSym (1 - 4 * Q) n = -1)
    (hval : ∀ (p : ℕ) (_hp : Nat.Prime p) (hdiv : p ∣ n),
      (lucasRankMod 1 Q p (hQ.of_dvd_right hdiv)).factorization 2 = v) :
    v ≤ (n + 1).factorization 2 ∧
      jacobiSym Q n = if v = (n + 1).factorization 2 then -1 else 1 := by
  have hNne : n + 1 ≠ 0 := by omega
  have hQgcd : Q.gcd n = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hQ
  have hpodd (p : ℕ) (hdiv : p ∣ n) : p ≠ 2 := ho.ne_two_of_dvd_nat hdiv
  by_cases hv0 : v = 0
  · subst v
    have hchi : jacobiSym Q n = 1 := by
      rcases jacobiSym.eq_one_or_neg_one hQgcd with hplus | hminus
      · exact hplus
      · obtain ⟨p, hp, hpn, hpJ⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hminus
        have hh := prime_Q_character_one_of_rank_twoPart_zero hp (hpodd p hpn) Q
          (hQ.of_dvd_right hpn) (hD.of_dvd_right hpn) (hval p hp hpn)
        rw [hpJ] at hh
        norm_num at hh
    have hNtwo : 2 ∣ n + 1 := by
      have hh := Nat.odd_iff.mp ho
      omega
    have hNpos := Nat.prime_two.factorization_pos_of_dvd hNne hNtwo
    refine ⟨Nat.zero_le _, ?_⟩
    rw [if_neg (by omega), hchi]
  · have hv : 0 < v := Nat.pos_of_ne_zero hv0
    have hcongr := character_congruence_of_prime_congruences hv Q (1 - 4 * Q)
      (by omega) hQ hD (fun p hp hd => prime_lucas_character_congruence hp (hpodd p hd) Q
        (hQ.of_dvd_right hd) (hD.of_dvd_right hd) (hval p hp hd))
    rw [hJ] at hcongr
    rcases jacobiSym.eq_one_or_neg_one hQgcd with hplus | hminus
    · have hNzero : (n + 1 : ZMod (2 ^ (v + 1))) = 0 := by
        simp [terminalSign, hplus] at hcongr
        linear_combination hcongr
      have hd : 2 ^ (v + 1) ∣ n + 1 := (ZMod.natCast_eq_zero_iff _ _).mp
        (by simpa only [Nat.cast_add, Nat.cast_one] using hNzero)
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hNne).mp hd
      refine ⟨by omega, ?_⟩
      rw [if_neg (by omega), hplus]
    · have hNpow : (n + 1 : ZMod (2 ^ (v + 1))) = (2 : ZMod (2 ^ (v + 1))) ^ v := by
        simp [terminalSign, hminus] at hcongr
        linear_combination hcongr - twoPow_cast_next_zero v
      have heq : (n + 1).factorization 2 = v := twoPart_eq_of_cast_eq_power hNne
        (by simpa only [Nat.cast_add, Nat.cast_one] using hNpow)
      refine ⟨by omega, ?_⟩
      rw [if_pos heq.symm, hminus]

set_option maxHeartbeats 3000000 in
theorem lucas_terminal_character_neg_one_iff {n v : ℕ}
    (hn : 1 < n) (ho : Odd n) (Q : ℤ)
    (hQ : Q.natAbs.Coprime n) (hD : (1 - 4 * Q).natAbs.Coprime n)
    (hJ : jacobiSym (1 - 4 * Q) n = -1)
    (hval : ∀ (p : ℕ) (_hp : Nat.Prime p) (hdiv : p ∣ n),
      (lucasRankMod 1 Q p (hQ.of_dvd_right hdiv)).factorization 2 = v) :
    jacobiSym Q n = -1 ↔ v = (n + 1).factorization 2 := by
  rw [(lucas_terminal_character_of_common_rank hn ho Q hQ hD hJ hval).2]
  split_ifs <;> simp_all

set_option maxHeartbeats 3000000 in
theorem strongLucas_terminal_character {n : ℕ}
    (hn : 1 < n) (ho : Odd n) (Q : ℤ)
    (hQ : Q.natAbs.Coprime n) (hD : (1 - 4 * Q).natAbs.Coprime n)
    (hJ : jacobiSym (1 - 4 * Q) n = -1)
    (hS : StrongLucas n 1 (Q : ZMod n)) :
    ∃ v : ℕ, (∀ (p : ℕ) (_hp : Nat.Prime p) (hdiv : p ∣ n),
      (lucasRankMod 1 Q p (hQ.of_dvd_right hdiv)).factorization 2 = v) ∧
      v ≤ (n + 1).factorization 2 ∧
      jacobiSym Q n = if v = (n + 1).factorization 2 then -1 else 1 := by
  obtain ⟨v, hv⟩ := ((strongLucas_iff_ordinary_and_prime_twoAdic hn ho 1 Q hQ).mp
    (by simpa only [Int.cast_one] using hS)).2
  exact ⟨v, hv, lucas_terminal_character_of_common_rank hn ho Q hQ hD hJ hv⟩

set_option maxHeartbeats 3000000 in
theorem ordinaryLucas_ratio_half_character {n v : ℕ}
    (hn : 1 < n) (ho : Odd n) (Q : ℤ)
    (hQ : Q.natAbs.Coprime n) (hD : (1 - 4 * Q).natAbs.Coprime n)
    (hJ : jacobiSym (1 - 4 * Q) n = -1)
    (hval : ∀ (p : ℕ) (_hp : Nat.Prime p) (hdiv : p ∣ n),
      (lucasRankMod 1 Q p (hQ.of_dvd_right hdiv)).factorization 2 = v)
    (hL : OrdinaryLucas n 1 (Q : ZMod n)) :
    (lucasRatio (1 : ZMod n) (Q : ZMod n) (intCast_isUnit_of_coprime Q n hQ) ^
        ((n + 1) / 2) : QuadraticAlgebra (ZMod n) (-(Q : ZMod n)) 1) =
      algebraMap (ZMod n) _ (jacobiSym Q n : ZMod n) := by
  have htwo : Nat.Coprime 2 n := Nat.coprime_two_left.mpr ho
  have h2unit : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr htwo
  have hNtwo : 2 ∣ n + 1 := by have hh := Nat.odd_iff.mp ho; omega
  have htwice : 2 * ((n + 1) / 2) = n + 1 := Nat.mul_div_cancel' hNtwo
  have hNpos : 0 < n + 1 := by omega
  have hdata (p E : ℕ) (hp : Nat.Prime p) (hE : 0 < E) (hdiv : p ^ E ∣ n) :
      0 < lucasRankMod 1 Q (p ^ E) (hQ.of_dvd_right hdiv) ∧
      lucasRankMod 1 Q (p ^ E) (hQ.of_dvd_right hdiv) ∣ n + 1 ∧
      (lucasRankMod 1 Q (p ^ E) (hQ.of_dvd_right hdiv)).factorization 2 = v := by
    have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
    have hp2 : p ≠ 2 := ho.ne_two_of_dvd_nat hpn
    refine ⟨lucasRankMod_pos 1 Q _ (pow_ne_zero _ hp.ne_zero) _, ?_, ?_⟩
    · apply (lucasU_mod_eq_zero_iff_rank_dvd 1 Q (p ^ E)
        (htwo.of_dvd_right hdiv) (hQ.of_dvd_right hdiv) _).mp
      have hh := congrArg (ZMod.castHom hdiv (ZMod (p ^ E))) hL
      simpa only [OrdinaryLucas, map_lucasU, map_one, map_intCast, map_zero,
        Int.cast_one] using hh
    · have hh := ordinaryLucas_rank_primePower_eq hp hp2 hE hdiv 1 Q
        (hQ.of_dvd_right hpn) (by simpa only [OrdinaryLucas, Int.cast_one] using hL)
      rw [show lucasRankMod 1 Q (p ^ E) (hQ.of_dvd_right hdiv) =
        lucasRankMod 1 Q p (hQ.of_dvd_right hpn) from hh]
      exact hval p hp hpn
  have hchar := lucas_terminal_character_of_common_rank hn ho Q hQ hD hJ hval
  by_cases hterminal : v = (n + 1).factorization 2
  · have hchi : jacobiSym Q n = -1 := by simpa only [hterminal, if_pos] using hchar.2
    have hV : lucasV (1 : ZMod n) (Q : ZMod n) ((n + 1) / 2) = 0 := by
      have hiff := lucasV_mod_zero_iff_local_ratio 1 Q n hQ ((n + 1) / 2)
      simp only [Int.cast_one] at hiff
      apply hiff.mpr
      intro p E hp hE hdiv
      let A := QuadraticAlgebra (ZMod (p ^ E)) (-(Q : ZMod (p ^ E))) ((1 : ℤ) : ZMod (p ^ E))
      let g : Aˣ := lucasRatioMod 1 Q (p ^ E) (hQ.of_dvd_right hdiv)
      have hrank : orderOf g = lucasRankMod 1 Q (p ^ E) (hQ.of_dvd_right hdiv) := rfl
      have hd := hdata p E hp hE hdiv
      have hgN : g ^ (n + 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hrank]; exact hd.2.1)
      have hgnone : g ^ ((n + 1) / 2) ≠ 1 := by
        intro hh
        have hhdiv := orderOf_dvd_of_pow_eq_one hh
        rw [hrank] at hhdiv
        have hlt := (dvd_half_iff_twoPart_lt hd.1 hNpos hNtwo hd.2.1).mp hhdiv
        rw [hd.2.2, hterminal] at hlt
        omega
      have hsq : ((g ^ ((n + 1) / 2) : A)) ^ 2 = 1 := by
        rw [← pow_mul, Nat.mul_comm _ 2, htwice]
        simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
          congrArg (fun u : Aˣ => (u : A)) hgN
      have hnorm : QuadraticAlgebra.norm (g ^ ((n + 1) / 2) : A) = 1 := by
        rw [map_pow]
        have hh := lucasRatio_norm ((1 : ℤ) : ZMod (p ^ E)) (Q : ZMod (p ^ E))
          (intCast_isUnit_of_coprime Q (p ^ E) (hQ.of_dvd_right hdiv))
        change QuadraticAlgebra.norm (g : A) = 1 at hh
        rw [hh, one_pow]
      have hp2 := ho.ne_two_of_dvd_nat ((dvd_pow_self p hE.ne').trans hdiv)
      rcases primePower_norm_one_sq_eq_one hp hp2 hE _ hnorm hsq with hplus | hminus
      · exact False.elim (hgnone (Units.ext hplus))
      · exact Units.ext hminus
    have hh := (lucasV_eq_zero_iff_ratio_pow_eq_neg_one (1 : ZMod n) (Q : ZMod n)
      (intCast_isUnit_of_coprime Q n hQ) _).mp hV
    have hh' := congrArg (fun u : (QuadraticAlgebra (ZMod n) (-(Q : ZMod n)) 1)ˣ =>
      (u : QuadraticAlgebra (ZMod n) (-(Q : ZMod n)) 1)) hh
    simpa only [hchi, Int.cast_neg, Int.cast_one, map_neg, map_one,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using hh'
  · have hchi : jacobiSym Q n = 1 := by simpa only [hterminal, if_false] using hchar.2
    have hU : lucasU (1 : ZMod n) (Q : ZMod n) ((n + 1) / 2) = 0 := by
      have hiff := lucasU_mod_zero_iff_local_ratio 1 Q n ho hQ ((n + 1) / 2)
      simp only [Int.cast_one] at hiff
      apply hiff.mpr
      intro p E hp hE hdiv
      have hd := hdata p E hp hE hdiv
      apply orderOf_dvd_iff_pow_eq_one.mp
      change lucasRankMod 1 Q (p ^ E) (hQ.of_dvd_right hdiv) ∣ (n + 1) / 2
      apply (dvd_half_iff_twoPart_lt hd.1 hNpos hNtwo hd.2.1).mpr
      rw [hd.2.2]
      omega
    have hh := (lucasU_eq_zero_iff_ratio_pow_eq_one (1 : ZMod n) (Q : ZMod n)
      h2unit (intCast_isUnit_of_coprime Q n hQ) _).mp hU
    have hh' := congrArg (fun u : (QuadraticAlgebra (ZMod n) (-(Q : ZMod n)) 1)ˣ =>
      (u : QuadraticAlgebra (ZMod n) (-(Q : ZMod n)) 1)) hh
    simpa only [hchi, Int.cast_one, map_one, Units.val_pow_eq_pow_val,
      Units.val_one] using hh'

set_option maxHeartbeats 3000000 in
theorem strongLucas_ratio_half_character {n : ℕ}
    (hn : 1 < n) (ho : Odd n) (Q : ℤ)
    (hQ : Q.natAbs.Coprime n) (hD : (1 - 4 * Q).natAbs.Coprime n)
    (hJ : jacobiSym (1 - 4 * Q) n = -1)
    (hS : StrongLucas n 1 (Q : ZMod n)) :
    (lucasRatio (1 : ZMod n) (Q : ZMod n) (intCast_isUnit_of_coprime Q n hQ) ^
        ((n + 1) / 2) : QuadraticAlgebra (ZMod n) (-(Q : ZMod n)) 1) =
      algebraMap (ZMod n) _ (jacobiSym Q n : ZMod n) := by
  obtain ⟨hL, v, hv⟩ := (strongLucas_iff_ordinary_and_prime_twoAdic hn ho 1 Q hQ).mp
    (by simpa only [Int.cast_one] using hS)
  exact ordinaryLucas_ratio_half_character hn ho Q hQ hD hJ hv
    (by simpa only [Int.cast_one] using hL)

set_option maxHeartbeats 3000000 in
theorem strongLucas_omega_euler_scalar {n : ℕ}
    (hn : 1 < n) (ho : Odd n) (Q : ℤ)
    (hQ : Q.natAbs.Coprime n) (hD : (1 - 4 * Q).natAbs.Coprime n)
    (hJ : jacobiSym (1 - 4 * Q) n = -1)
    (hS : StrongLucas n 1 (Q : ZMod n)) :
    (omega : QuadraticAlgebra (ZMod n) (-(Q : ZMod n)) 1) ^ (n + 1) =
      algebraMap (ZMod n) _ ((jacobiSym Q n : ZMod n) * (Q : ZMod n) ^ ((n + 1) / 2)) := by
  have hNtwo : 2 ∣ n + 1 := by have hh := Nat.odd_iff.mp ho; omega
  have hh := lucasRatio_pow_mul_scalar (1 : ZMod n) (Q : ZMod n)
    (intCast_isUnit_of_coprime Q n hQ) ((n + 1) / 2)
  rw [Nat.mul_div_cancel' hNtwo, strongLucas_ratio_half_character hn ho Q hQ hD hJ hS,
    ← map_mul] at hh
  exact hh.symm

set_option maxHeartbeats 3000000 in
theorem strongLucas_lucasV_euler_scalar {n : ℕ}
    (hn : 1 < n) (ho : Odd n) (Q : ℤ)
    (hQ : Q.natAbs.Coprime n) (hD : (1 - 4 * Q).natAbs.Coprime n)
    (hJ : jacobiSym (1 - 4 * Q) n = -1)
    (hS : StrongLucas n 1 (Q : ZMod n)) :
    lucasV (1 : ZMod n) (Q : ZMod n) (n + 1) =
      2 * (jacobiSym Q n : ZMod n) * (Q : ZMod n) ^ ((n + 1) / 2) := by
  rw [lucasV_eq_trace_omega_pow, strongLucas_omega_euler_scalar hn ho Q hQ hD hJ hS]
  simp only [algebraMap_eq, re_C, im_C, add_zero]
  ring

end BPSW
end

/- Adapted from BPSW.SparseRowCompositeMarks in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.SparseRowCompositeMarks

set_option maxHeartbeats 1500000 in
theorem selector_neg_fifteen_and_neg_seven :
    selfridgeD 5 = -15 ∧ selfridgeQ 5 = 4 ∧ selfridgeD 1 = -7 ∧ selfridgeQ 1 = 2 := by
  decide

set_option maxHeartbeats 1500000 in
theorem period_dvd_iff_gcd_mark_dvd {m R H T : ℕ}
    (hPeriod : H ∣ m) (hR : R ∣ m) (hCoprime : R.Coprime (m / R)) (hPaid : m / R ∣ T) :
    H ∣ T ↔ Nat.gcd R H ∣ T := by
  refine ⟨fun h => (Nat.gcd_dvd_right R H).trans h, fun h => ?_⟩
  have hh : H ∣ R * (m / R) := by rwa [Nat.mul_div_cancel' hR]
  have hSplit := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (x := H) hCoprime).mpr hh
  have hCo : (Nat.gcd H R).Coprime (Nat.gcd H (m / R)) := hCoprime.gcd_both H H
  rw [← hSplit]
  exact hCo.mul_dvd_of_dvd_of_dvd (by rwa [Nat.gcd_comm H R])
    ((Nat.gcd_dvd_right H (m / R)).trans hPaid)

set_option maxHeartbeats 1500000 in
private theorem binary_depth_of_negative_character {p s d : ℕ}
    (hp : p.Prime) (hpOdd : Odd p) (hpChar : jacobiSym 2 p = -1)
    (hShape : p - 1 = 2 ^ (s + 1) * d) (hd : Odd d) :
    (orderOf (2 : ZMod p)).factorization 2 = s + 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp2 := hpOdd.ne_two_of_dvd_nat (dvd_refl p)
  letI : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le hp2.symm⟩
  have hEuler := legendreSym.eq_pow p 2
  rw [jacobiSym.legendreSym.to_jacobiSym, hpChar] at hEuler
  have hSplit : p - 1 = (2 ^ s * d) * 2 := by rw [hShape, pow_succ]; ring
  have hIndex : p / 2 = 2 ^ s * d := by have := Nat.odd_iff.mp hpOdd; omega
  have hNeg : ((2 : ZMod p) ^ d) ^ (2 ^ s) = -1 := by
    rw [← pow_mul, Nat.mul_comm d, ← hIndex]
    simpa only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] using hEuler.symm
  have hOrder : orderOf ((2 : ZMod p) ^ d) = 2 ^ (s + 1) := by
    apply orderOf_eq_prime_pow (p := 2)
    · rw [hNeg]
      exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, hNeg]
      ring
  have hF : (2 : ZMod p) ^ (2 ^ (s + 1) * d) = 1 := by
    rw [← hShape]
    exact prime_implies_fermat2 hp hp2
  have hDepth := orderOf_odd_power_twoPart (2 : ZMod p) hd hF
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) (hDepth.symm.trans hOrder)

set_option maxHeartbeats 1500000 in
private theorem two_depth_of_dvd_not_next {n l : ℕ} (hn : n ≠ 0)
    (hDvd : 2 ^ l ∣ n) (hNot : ¬ 2 ^ (l + 1) ∣ n) : n.factorization 2 = l := by
  have hLo := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hDvd
  have hHi := mt (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr hNot
  omega

set_option maxHeartbeats 1500000 in
private theorem discriminant_coprime {p : ℕ} (hp : p.Prime) (Q : ℤ)
    (hInert : jacobiSym (1 - 4 * Q) p = -1) : (1 - 4 * Q).natAbs.Coprime p := by
  change (1 - 4 * Q).natAbs.gcd p = 1
  by_contra hb
  have hb' : (1 - 4 * Q).gcd p ≠ 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hb
  have hh := jacobiSym.eq_zero_iff.mpr ⟨hp.ne_zero, hb'⟩
  rw [hInert] at hh
  norm_num at hh

set_option maxHeartbeats 1500000 in
theorem neg_fifteen_prime_period_depths {p : ℕ}
    (hp : Nat.Prime p) (hp8 : p % 8 = 5) (hpChar : jacobiSym (-15) p = -1)
    (hQ : (4 : ℤ).natAbs.Coprime p) :
    (orderOf (2 : ZMod p)).factorization 2 = 2 ∧
      (lucasRankMod 1 4 p hQ).factorization 2 = 0 := by
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  have hp2 : p ≠ 2 := by omega
  have hTwo : jacobiSym 2 p = -1 := by
    rw [jacobiSym.at_two hpOdd, ZMod.χ₈_nat_eq_if_mod_eight, hp8, Nat.odd_iff.mp hpOdd]
    norm_num
  have hFull : p - 1 = 2 ^ (1 + 1) * ((p - 1) / 4) := by norm_num; omega
  have hd : Odd ((p - 1) / 4) := Nat.odd_iff.mpr (by omega)
  refine ⟨binary_depth_of_negative_character hp hpOdd hTwo hFull hd, ?_⟩
  have hInert : jacobiSym (1 - 4 * (4 : ℤ)) p = -1 := by simpa using hpChar
  have hD := discriminant_coprime hp 4 hInert
  have hLt := (prime_Q_character_one_iff_rank_twoPart_lt hp hp2 4 hQ hD).mp
    (jacobiSym.at_four hpOdd)
  have hIndex : lucasPrimeIndex 4 p = p + 1 := by norm_num [lucasPrimeIndex, hpChar]
  have hOne : (p + 1).factorization 2 = 1 := by
    apply two_depth_of_dvd_not_next (by omega)
    · norm_num
      omega
    · norm_num
      omega
  rw [hIndex, hOne] at hLt
  omega

set_option maxHeartbeats 1500000 in
theorem neg_seven_prime_period_depths {p : ℕ}
    (hp : Nat.Prime p) (hp8 : p % 8 = 3) (hpChar : jacobiSym (-7) p = -1)
    (hQ : (2 : ℤ).natAbs.Coprime p) :
    (orderOf (2 : ZMod p)).factorization 2 = 1 ∧
      (lucasRankMod 1 2 p hQ).factorization 2 = 2 := by
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  have hp2 : p ≠ 2 := by omega
  have hTwo : jacobiSym 2 p = -1 := by
    rw [jacobiSym.at_two hpOdd, ZMod.χ₈_nat_eq_if_mod_eight, hp8, Nat.odd_iff.mp hpOdd]
    norm_num
  have hFull : p - 1 = 2 ^ (0 + 1) * ((p - 1) / 2) := by norm_num; omega
  have hd : Odd ((p - 1) / 2) := Nat.odd_iff.mpr (by omega)
  refine ⟨binary_depth_of_negative_character hp hpOdd hTwo hFull hd, ?_⟩
  have hInert : jacobiSym (1 - 4 * (2 : ℤ)) p = -1 := by simpa using hpChar
  have hD := discriminant_coprime hp 2 hInert
  have hEq := (prime_Q_character_neg_one_iff_rank_twoPart_eq hp hp2 2 hQ hD).mp hTwo
  have hIndex : lucasPrimeIndex 2 p = p + 1 := by norm_num [lucasPrimeIndex, hpChar]
  have hTwoDepth : (p + 1).factorization 2 = 2 := by
    apply two_depth_of_dvd_not_next (by omega)
    · norm_num
      omega
    · norm_num
      omega
  rwa [hIndex, hTwoDepth] at hEq

set_option maxHeartbeats 1500000 in
private theorem lucas_period_dvd_successor {p : ℕ} (Q : ℤ) (hp : Nat.Prime p) (hpOdd : Odd p)
    (hQ : Q.natAbs.Coprime p) (hInert : jacobiSym (1 - 4 * Q) p = -1) :
    lucasRankMod 1 Q p hQ ∣ p + 1 := by
  have hp2 := hpOdd.ne_two_of_dvd_nat (dvd_refl p)
  apply (lucasU_mod_eq_zero_iff_rank_dvd 1 Q p (Nat.coprime_two_left.mpr hpOdd) hQ _).mp
  simpa only [OrdinaryLucas, Int.cast_one] using prime_ordinaryLucas_of_jacobi hp hp2 Q hInert

set_option maxHeartbeats 1500000 in
private theorem squarefree_ordinary_iff_periods {N : ℕ} (Q : ℤ)
    (hSq : Squarefree N) (hOdd : Odd N) (hQ : Q.natAbs.Coprime N) :
    OrdinaryLucas N 1 (Q : ZMod N) ↔ ∀ (p : ℕ) (_hp : p.Prime) (hpN : p ∣ N),
      lucasRankMod 1 Q p (hQ.of_dvd_right hpN) ∣ N + 1 := by
  have hRank (p : ℕ) (hpN : p ∣ N) : lucasU (1 : ZMod p) (Q : ZMod p) (N + 1) = 0 ↔
      lucasRankMod 1 Q p (hQ.of_dvd_right hpN) ∣ N + 1 := by
    simpa only [Int.cast_one] using lucasU_mod_eq_zero_iff_rank_dvd 1 Q p
      (Nat.coprime_two_left.mpr (hOdd.of_dvd_nat hpN)) (hQ.of_dvd_right hpN) (N + 1)
  constructor
  · intro h p _ hpN
    change lucasU (1 : ZMod N) (Q : ZMod N) (N + 1) = 0 at h
    have hh := congrArg (ZMod.castHom hpN (ZMod p)) h
    exact (hRank p hpN).mp (by simpa only [map_lucasU, map_one, map_intCast, map_zero] using hh)
  · intro h
    have hFac := (Nat.prod_primeFactors_of_squarefree hSq).symm
    have hLocal (p : ℕ) (hp : p ∈ N.primeFactors) :
        ((lucasU (1 : ℤ) Q (N + 1) : ℤ) : ZMod p) = 0 := by
      obtain ⟨hpPrime, hpN, _⟩ := Nat.mem_primeFactors.mp hp
      simpa only [intCast_lucasU, Int.cast_one] using
        (hRank p hpN).mpr (h p hpPrime hpN)
    have hCast (w : ℤ) (hw : ∀ p ∈ N.primeFactors, (w : ZMod p) = 0) : (w : ZMod N) = 0 :=
      hFac.symm ▸ intCast_zero_of_distinct_primes _ w (fun p hp => (Nat.mem_primeFactors.mp hp).1) hw
    have hZero := hCast (lucasU (1 : ℤ) Q (N + 1)) hLocal
    simpa only [intCast_lucasU, Int.cast_one, OrdinaryLucas] using hZero

set_option maxHeartbeats 1500000 in
private theorem original_bools_of_common_period_depths {N k : ℕ} {Q : ℤ}
    (hg : InputGuards N k) (hParam : selfridgeQ k = Q) (hQ : Q.natAbs.Coprime N)
    (hBase : BasePrimeTwoAdicConditions N) (hLucas : LucasPrimeTwoAdicConditions N 1 Q hQ) :
    (bpswWW N = true ↔ Fermat2 N ∧ OrdinaryLucas N 1 (Q : ZMod N)) ∧
      (bpswSS N = true ↔ Fermat2 N ∧ OrdinaryLucas N 1 (Q : ZMod N)) := by
  have hN3 := hg.1
  have hWW : bpswWW N = true ↔ Fermat2 N ∧ OrdinaryLucas N 1 (Q : ZMod N) := by
    constructor
    · intro h
      rcases (bpswWW_spec N).mp h with hTwo | ⟨l, hg', hF, hL⟩
      · omega
      · have hSel := selected_unique hg'.2.2.2.1 hg.2.2.2.1
        subst l
        exact ⟨hF, hParam ▸ hL⟩
    · rintro ⟨hF, hL⟩
      exact (bpswWW_spec N).mpr (Or.inr ⟨k, hg, hF, hParam.symm ▸ hL⟩)
  refine ⟨hWW, ?_⟩
  constructor
  · exact fun h => hWW.mp ((bpswWW_spec N).mpr (acceptsSS_implies_WW ((bpswSS_spec N).mp h)))
  · rintro ⟨hF, hL⟩
    have hParamDepth : LucasPrimeTwoAdicConditions N 1 (selfridgeQ k) hg.2.2.2.2 :=
      hParam.symm ▸ hLucas
    exact (bpswSS_iff_ordinary_and_prime_twoAdic N).mpr
      (Or.inr ⟨k, hg, hF, hParam.symm ▸ hL, hBase, hParamDepth⟩)

set_option maxHeartbeats 1500000 in
theorem neg_fifteen_sparse_successor_iff {N : ℕ} (R : ℕ → ℕ)
    (hg : InputGuards N 5) (hSq : Squarefree N) (hN8 : N % 8 = 5)
    (hPrime : ∀ p : ℕ, p.Prime → p ∣ N → p % 8 = 5 ∧ jacobiSym (-15) p = -1)
    (hPred : ∀ p : ℕ, p.Prime → p ∣ N → p - 1 ∣ N - 1)
    (hPaid : ∀ p : ℕ, p.Prime → p ∣ N → (p + 1) / R p ∣ N + 1)
    (hMark : ∀ p : ℕ, p.Prime → p ∣ N → R p ∣ p + 1 ∧ (R p).Coprime ((p + 1) / R p)) :
    let hQ : (4 : ℤ).natAbs.Coprime N := by
      simpa only [selector_neg_fifteen_and_neg_seven.2.1] using hg.2.2.2.2
    let Paid := ∀ (p : ℕ) (_hp : p.Prime) (hpN : p ∣ N),
      Nat.gcd (R p) (lucasRankMod 1 4 p (hQ.of_dvd_right hpN)) ∣ N + 1
    StrongMR2 N ∧ (bpswWW N = true ↔ Paid) ∧ (bpswSS N = true ↔ Paid) := by
  have hParam := selector_neg_fifteen_and_neg_seven.2.1
  have hQ : (4 : ℤ).natAbs.Coprime N := by simpa only [hParam] using hg.2.2.2.2
  let Paid := ∀ (p : ℕ) (_hp : p.Prime) (hpN : p ∣ N),
    Nat.gcd (R p) (lucasRankMod 1 4 p (hQ.of_dvd_right hpN)) ∣ N + 1
  change StrongMR2 N ∧ (bpswWW N = true ↔ Paid) ∧ (bpswSS N = true ↔ Paid)
  have hN1 : 1 < N := by omega
  have hNOdd : Odd N := Nat.odd_iff.mpr (by omega)
  have hBase : BasePrimeTwoAdicConditions N :=
    ⟨2, fun p hp hpN => (neg_fifteen_prime_period_depths hp (hPrime p hp hpN).1
      (hPrime p hp hpN).2 (hQ.of_dvd_right hpN)).1⟩
  have hLucas : LucasPrimeTwoAdicConditions N 1 4 hQ :=
    ⟨0, fun p hp hpN => (neg_fifteen_prime_period_depths hp (hPrime p hp hpN).1
      (hPrime p hp hpN).2 (hQ.of_dvd_right hpN)).2⟩
  have hF : Fermat2 N := (SparseRow.squarefree_weak_rows_iff_periods hSq hNOdd).1.mpr
    (fun p hp hpN => (orderOf_dvd_of_pow_eq_one
      (prime_implies_fermat2 hp ((hNOdd.of_dvd_nat hpN).ne_two_of_dvd_nat (dvd_refl _)))).trans
        (hPred p hp hpN))
  have hMarks : OrdinaryLucas N 1 ((4 : ℤ) : ZMod N) ↔ Paid := by
    rw [squarefree_ordinary_iff_periods 4 hSq hNOdd hQ]
    unfold Paid
    apply forall_congr'
    intro p
    apply imp_congr_right
    intro hp
    apply forall_congr'
    intro hpN
    have hInert : jacobiSym (1 - 4 * (4 : ℤ)) p = -1 := by simpa using (hPrime p hp hpN).2
    obtain ⟨hDiv, hCop⟩ := hMark p hp hpN
    exact period_dvd_iff_gcd_mark_dvd (lucas_period_dvd_successor 4 hp (hNOdd.of_dvd_nat hpN)
      (hQ.of_dvd_right hpN) hInert) hDiv hCop (hPaid p hp hpN)
  obtain ⟨hWW, hSS⟩ := original_bools_of_common_period_depths hg hParam hQ hBase hLucas
  have hStrong := (strongMR2_iff_fermat2_and_prime_twoAdic hN1 hNOdd).mpr ⟨hF, hBase⟩
  have hCombined := (and_iff_right hF).trans hMarks
  exact ⟨hStrong, hWW.trans hCombined, hSS.trans hCombined⟩

set_option maxHeartbeats 1500000 in
theorem neg_seven_sparse_predecessor_iff {N : ℕ} (R : ℕ → ℕ)
    (hg : InputGuards N 1) (hSq : Squarefree N) (hN8 : N % 8 = 3)
    (hPrime : ∀ p : ℕ, p.Prime → p ∣ N → p % 8 = 3 ∧ jacobiSym (-7) p = -1)
    (hSucc : ∀ p : ℕ, p.Prime → p ∣ N → p + 1 ∣ N + 1)
    (hPaid : ∀ p : ℕ, p.Prime → p ∣ N → (p - 1) / R p ∣ N - 1)
    (hMark : ∀ p : ℕ, p.Prime → p ∣ N → R p ∣ p - 1 ∧ (R p).Coprime ((p - 1) / R p)) :
    let Paid := ∀ p : ℕ, p.Prime → p ∣ N → Nat.gcd (R p) (orderOf (2 : ZMod p)) ∣ N - 1
    StrongLucas N 1 (2 : ZMod N) ∧ (bpswWW N = true ↔ Paid) ∧ (bpswSS N = true ↔ Paid) := by
  have hParam := selector_neg_fifteen_and_neg_seven.2.2.2
  have hQ : (2 : ℤ).natAbs.Coprime N := by simpa only [hParam] using hg.2.2.2.2
  let Paid := ∀ p : ℕ, p.Prime → p ∣ N → Nat.gcd (R p) (orderOf (2 : ZMod p)) ∣ N - 1
  change StrongLucas N 1 (2 : ZMod N) ∧ (bpswWW N = true ↔ Paid) ∧ (bpswSS N = true ↔ Paid)
  have hN1 : 1 < N := by omega
  have hNOdd : Odd N := Nat.odd_iff.mpr (by omega)
  have hBase : BasePrimeTwoAdicConditions N :=
    ⟨1, fun p hp hpN => (neg_seven_prime_period_depths hp (hPrime p hp hpN).1
      (hPrime p hp hpN).2 (hQ.of_dvd_right hpN)).1⟩
  have hLucas : LucasPrimeTwoAdicConditions N 1 2 hQ :=
    ⟨2, fun p hp hpN => (neg_seven_prime_period_depths hp (hPrime p hp hpN).1
      (hPrime p hp hpN).2 (hQ.of_dvd_right hpN)).2⟩
  have hL : OrdinaryLucas N 1 ((2 : ℤ) : ZMod N) :=
    (squarefree_ordinary_iff_periods 2 hSq hNOdd hQ).mpr (fun p hp hpN => by
      have hInert : jacobiSym (1 - 4 * (2 : ℤ)) p = -1 := by simpa using (hPrime p hp hpN).2
      exact (lucas_period_dvd_successor 2 hp (hNOdd.of_dvd_nat hpN)
        (hQ.of_dvd_right hpN) hInert).trans (hSucc p hp hpN))
  have hMarks : Fermat2 N ↔ Paid := by
    rw [(SparseRow.squarefree_weak_rows_iff_periods hSq hNOdd).1]
    unfold Paid
    apply forall_congr'
    intro p
    apply imp_congr_right
    intro hp
    apply imp_congr_right
    intro hpN
    have hp2 := (hNOdd.of_dvd_nat hpN).ne_two_of_dvd_nat (dvd_refl p)
    obtain ⟨hDiv, hCop⟩ := hMark p hp hpN
    exact period_dvd_iff_gcd_mark_dvd
      (orderOf_dvd_of_pow_eq_one (prime_implies_fermat2 hp hp2)) hDiv hCop (hPaid p hp hpN)
  obtain ⟨hWW, hSS⟩ := original_bools_of_common_period_depths hg hParam hQ hBase hLucas
  have hStrong : StrongLucas N 1 (2 : ZMod N) := by
    simpa only [Int.cast_one, Int.cast_ofNat] using
      (strongLucas_iff_ordinary_and_prime_twoAdic hN1 hNOdd 1 2 hQ).mpr
        ⟨by simpa only [Int.cast_one] using hL, hLucas⟩
  have hCombined := (and_iff_left hL).trans hMarks
  exact ⟨hStrong, hWW.trans hCombined, hSS.trans hCombined⟩

end BPSW.SparseRowCompositeMarks
end

/- Adapted from BPSW.SelectorClassification in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

theorem selfridge_jacobi_reciprocity {n : ℕ} (ho : Odd n) (k : ℕ) :
    jacobiSym (selfridgeD k) n = jacobiSym (n : ℤ) (2 * k + 5) := by
  rcases Nat.even_or_odd k with ⟨a, ha⟩ | ⟨a, ha⟩
  · have hk : k = 2 * a := by omega
    rw [hk, selfridgeD_even]
    have hcast : (4 * (a : ℤ) + 5) = ((4 * a + 5 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast]
    have heq : 2 * (2 * a) + 5 = 4 * a + 5 := by omega
    rw [heq]
    exact jacobiSym.quadratic_reciprocity_one_mod_four (by omega) ho
  · have hk : k = 2 * a + 1 := by omega
    rw [hk, selfridgeD_odd]
    have hcast : (4 * (a : ℤ) + 7) = ((4 * a + 7 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, jacobiSym.neg _ ho]
    have heq : 2 * (2 * a + 1) + 5 = 4 * a + 7 := by omega
    rw [heq]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with h1 | h3
    · rw [ZMod.χ₄_nat_one_mod_four h1, one_mul]
      exact jacobiSym.quadratic_reciprocity_one_mod_four' ⟨2 * a + 3, by omega⟩ h1
    · rw [ZMod.χ₄_nat_three_mod_four h3,
        jacobiSym.quadratic_reciprocity_three_mod_four (by omega) h3]
      ring

theorem selectedCore_earlier_prime_character_ne_neg_one {n k p : ℕ}
    (ho : Odd n) (hsel : SelectedCore n k) (hp : Nat.Prime p)
    (hp5 : 5 ≤ p) (hpk : p < 2 * k + 5) : jacobiSym (n : ℤ) p ≠ -1 := by
  have hodd := hp.odd_of_ne_two (by omega)
  have hmod := Nat.odd_iff.mp hodd
  have hmag : 2 * ((p - 5) / 2) + 5 = p := by omega
  have hindex : (p - 5) / 2 < k := by omega
  have hh := hsel.2 _ hindex
  rwa [selfridge_jacobi_reciprocity ho, hmag] at hh

theorem selectedCore_prime_magnitude_or_minus15 {n k : ℕ}
    (ho : Odd n) (h5 : Nat.Coprime 5 n) (hsel : SelectedCore n k) :
    Nat.Prime (2 * k + 5) ∨ k = 5 := by
  have hJ : jacobiSym (n : ℤ) (2 * k + 5) = -1 := by
    rw [← selfridge_jacobi_reciprocity ho]
    exact hsel.1
  obtain ⟨p, hp, hpd, hpJ⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
  have hpbound : p ≤ 2 * k + 5 := Nat.le_of_dvd (by omega) hpd
  by_cases heq : p = 2 * k + 5
  · exact Or.inl (heq ▸ hp)
  have hplt : p < 2 * k + 5 := by omega
  have hpodd : Odd p := (show Odd (2 * k + 5) from ⟨k + 2, by omega⟩).of_dvd_nat hpd
  have hp3 : p = 3 := by
    have hppos := hp.two_le
    have hrem := Nat.odd_iff.mp hpodd
    by_contra hh
    have hp5 : 5 ≤ p := by omega
    exact selectedCore_earlier_prime_character_ne_neg_one ho hsel hp hp5 hplt hpJ
  subst p
  by_cases hk : k ≤ 5
  · have hk2 : k ≠ 2 := fun hh => selectedCore_not_nine n (hh ▸ hsel)
    have hdiv : 3 ∣ 2 * k + 5 := hpd
    right
    omega
  have hkpos : 0 < k := by omega
  have hfive_not := hsel.2 0 hkpos
  rw [selfridge_jacobi_reciprocity ho] at hfive_not
  norm_num only [mul_zero, zero_add] at hfive_not
  have hfive : jacobiSym (n : ℤ) 5 = 1 := by
    have hg : (n : ℤ).gcd 5 = 1 := by
      exact h5.symm
    exact (jacobiSym.eq_one_or_neg_one hg).resolve_right hfive_not
  have h15 : jacobiSym (n : ℤ) 15 = -1 := by
    rw [show 15 = 3 * 5 by decide, jacobiSym.mul_right, hpJ, hfive]
    norm_num
  have hnot := hsel.2 5 (by omega)
  rw [selfridge_jacobi_reciprocity ho] at hnot
  norm_num only [mul_add, Nat.reduceMul, Nat.reduceAdd] at hnot
  exact False.elim (hnot h15)

theorem selected_prime_magnitude_or_minus15 {n k : ℕ}
    (hn : 3 ≤ n) (ho : Odd n) (hsel : Selected n k) :
    Nat.Prime (2 * k + 5) ∨ k = 5 := by
  by_cases h5 : 5 ∣ n
  · have hn5 : n ≤ 5 := by
      by_contra hh
      exact no_selected_of_five_dvd h5 (by omega) k hsel
    have h5n : 5 ≤ n := Nat.le_of_dvd (by omega) h5
    have hneq : n = 5 := by omega
    subst n
    have hfirst : SelectedCore 5 1 := by
      constructor
      · norm_num [selfridgeD]
      · intro j hj
        have heq : j = 0 := by omega
        subst j
        norm_num [selfridgeD]
    have hk : k = 1 := selectedCore_unique hsel.1 hfirst
    left
    rw [hk]
    decide
  · exact selectedCore_prime_magnitude_or_minus15 ho
      (Nat.prime_five.coprime_iff_not_dvd.mpr h5) hsel.1

theorem guarded_discriminant_prime_or_minus15 {n k : ℕ} (hg : InputGuards n k) :
    Nat.Prime (selfridgeD k).natAbs ∨ selfridgeD k = -15 := by
  rcases selected_prime_magnitude_or_minus15 hg.1 hg.2.1 hg.2.2.2.1 with hp | hk
  · exact Or.inl (by rwa [selfridgeD_natAbs])
  · right
    rw [hk]
    norm_num [selfridgeD]

theorem selected_prefix_coprime_of_abs_lt {n k : ℕ}
    (hsel : Selected n k) (hbound : (selfridgeD k).natAbs < n) :
    ∀ j ≤ k, (selfridgeD j).natAbs.Coprime n := by
  intro j hj
  have hjbound : (selfridgeD j).natAbs < n := by
    rw [selfridgeD_natAbs] at hbound ⊢
    omega
  have hpos : 0 < (selfridgeD j).natAbs := by rw [selfridgeD_natAbs]; omega
  have hgpos : 0 < (selfridgeD j).natAbs.gcd n := Nat.gcd_pos_of_pos_left n hpos
  have hglt : (selfridgeD j).natAbs.gcd n < n :=
    (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)).trans_lt hjbound
  have hsafe := hsel.2 j hj
  change (selfridgeD j).natAbs.gcd n = 1
  by_contra hh
  exact hsafe ⟨by omega, hglt⟩

theorem guarded_composite_discriminant_abs_lt {n k : ℕ}
    (hg : InputGuards n k) (hcomp : ¬ Nat.Prime n) : (selfridgeD k).natAbs < n := by
  have hn9 : n ≠ 9 := by simpa using hg.2.2.1 3
  obtain ⟨m, hm5, hmOdd, hmd, hmn⟩ :=
    composite_has_odd_proper_divisor_ge_five hg.1 hg.2.1 hn9 hcomp
  have hmod := Nat.odd_iff.mp hmOdd
  have hmag : 2 * ((m - 5) / 2) + 5 = m := by omega
  have hh := selected_abs_lt_of_proper_divisor hg.2.2.2.1
    (j := (m - 5) / 2) (by simpa only [hmag] using hmd) (by simpa only [hmag] using hmn)
  rw [hmag] at hh
  exact hh.trans hmn

theorem guarded_composite_prefix_coprime {n k : ℕ}
    (hg : InputGuards n k) (hcomp : ¬ Nat.Prime n) :
    ∀ j ≤ k, (selfridgeD j).natAbs.Coprime n :=
  selected_prefix_coprime_of_abs_lt hg.2.2.2.1
    (guarded_composite_discriminant_abs_lt hg hcomp)

theorem guarded_composite_earlier_prime_character_one {n k p : ℕ}
    (hg : InputGuards n k) (hcomp : ¬ Nat.Prime n)
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hplt : p < 2 * k + 5) :
    jacobiSym (n : ℤ) p = 1 := by
  have hpo := hp.odd_of_ne_two (by omega)
  have hmod := Nat.odd_iff.mp hpo
  have hmag : 2 * ((p - 5) / 2) + 5 = p := by omega
  have hjlt : (p - 5) / 2 < k := by omega
  have hc := guarded_composite_prefix_coprime hg hcomp ((p - 5) / 2) hjlt.le
  have hcInt : (selfridgeD ((p - 5) / 2)).gcd n = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hc
  have hJ := (jacobiSym.eq_one_or_neg_one hcInt).resolve_right
    (hg.2.2.2.1.1.2 _ hjlt)
  rwa [selfridge_jacobi_reciprocity hg.2.1, hmag] at hJ

theorem guarded_composite_character_three_of_large_index {n k : ℕ}
    (hg : InputGuards n k) (hcomp : ¬ Nat.Prime n) (hk : 5 < k) :
    jacobiSym (n : ℤ) 3 = 1 := by
  have hc := guarded_composite_prefix_coprime hg hcomp 5 hk.le
  have hcInt : (selfridgeD 5).gcd n = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hc
  have h15 := (jacobiSym.eq_one_or_neg_one hcInt).resolve_right
    (hg.2.2.2.1.1.2 5 hk)
  rw [selfridge_jacobi_reciprocity hg.2.1] at h15
  norm_num only [Nat.reduceMul, Nat.reduceAdd] at h15
  have h5 := guarded_composite_earlier_prime_character_one hg hcomp Nat.prime_five
    (by omega) (by omega)
  rw [show 15 = 3 * 5 by decide, jacobiSym.mul_right, h5, mul_one] at h15
  exact h15

end BPSW
end

/- Adapted from BPSW.NegFifteenFullNeighbours in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.NegFifteenFullNeighbours

set_option maxHeartbeats 1500000 in
def Residues (n : ℕ) : Prop :=
  n % 8 = 5 ∧ n % 3 = 2 ∧ n % 5 = 1 ∧ n % 7 = 1 ∧ n % 11 = 1 ∧ n % 13 = 1

set_option maxHeartbeats 1500000 in
private theorem jacobi_of_nat_mod {n d r : ℕ} (h : n % d = r) :
    jacobiSym (n : ℤ) d = jacobiSym (r : ℤ) d := by
  calc
    _ = jacobiSym ((n : ℤ) % (d : ℤ)) d := jacobiSym.mod_left _ _
    _ = _ := by rw [← Int.natCast_mod, h]

set_option maxHeartbeats 1500000 in
private theorem odd_of_five_mod_eight {n : ℕ} (h8 : n % 8 = 5) : Odd n :=
  Nat.odd_iff.mpr (by omega)

set_option maxHeartbeats 1500000 in
private theorem small_selector_cases {j : ℕ} (hj : j < 5) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega

set_option maxHeartbeats 1500000 in
theorem selector_characters_of_residues {n : ℕ} (h : Residues n) :
    (∀ j < 5, jacobiSym (selfridgeD j) n = 1) ∧ jacobiSym (selfridgeD 5) n = -1 := by
  obtain ⟨h8, h3, h5, h7, h11, h13⟩ := h
  have hOdd := odd_of_five_mod_eight h8
  have hAt3 : jacobiSym (n : ℤ) 3 = -1 := (jacobi_of_nat_mod h3).trans (by norm_num)
  have hAt5 : jacobiSym (n : ℤ) 5 = 1 := (jacobi_of_nat_mod h5).trans (jacobiSym.one_left _)
  have hAt7 : jacobiSym (n : ℤ) 7 = 1 := (jacobi_of_nat_mod h7).trans (jacobiSym.one_left _)
  have hAt9 : jacobiSym (n : ℤ) 9 = 1 := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide, jacobiSym.pow_right, hAt3]
    norm_num
  have hAt11 : jacobiSym (n : ℤ) 11 = 1 := (jacobi_of_nat_mod h11).trans (jacobiSym.one_left _)
  have hAt13 : jacobiSym (n : ℤ) 13 = 1 := (jacobi_of_nat_mod h13).trans (jacobiSym.one_left _)
  have hAt15 : jacobiSym (n : ℤ) 15 = -1 := by
    rw [show (15 : ℕ) = 3 * 5 by decide, jacobiSym.mul_right, hAt3, hAt5, mul_one]
  constructor
  · intro j hj
    rw [selfridge_jacobi_reciprocity hOdd]
    rcases small_selector_cases hj with rfl | rfl | rfl | rfl | rfl
    · exact hAt5
    · exact hAt7
    · exact hAt9
    · exact hAt11
    · exact hAt13
  · rw [selfridge_jacobi_reciprocity hOdd]
    exact hAt15

set_option maxHeartbeats 1500000 in
private theorem not_square_of_five_mod_eight {n : ℕ} (h8 : n % 8 = 5) (a : ℕ) :
    n ≠ a ^ 2 := by
  intro hn
  have hCheck : ∀ i : Fin 8, i.val ^ 2 % 8 ≠ 5 := by decide
  apply hCheck ⟨a % 8, Nat.mod_lt _ (by decide)⟩
  change (a % 8) ^ 2 % 8 = 5
  rw [← Nat.pow_mod, ← hn]
  exact h8

set_option maxHeartbeats 1500000 in
theorem inputGuards_of_residues {n : ℕ} (h : Residues n) : InputGuards n 5 := by
  have hn : 3 ≤ n := by have := h.1; omega
  have hOdd := odd_of_five_mod_eight h.1
  obtain ⟨hEarlier, hSelected⟩ := selector_characters_of_residues h
  have hGcd (j : ℕ) (hj : j ≤ 5) : (selfridgeD j).natAbs.gcd n = 1 := by
    by_contra hb
    have hb' : (selfridgeD j).gcd n ≠ 1 := by
      simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hb
    have hZero := jacobiSym.eq_zero_iff.mpr ⟨by omega, hb'⟩
    rcases Nat.lt_or_eq_of_le hj with hj' | rfl
    · rw [hEarlier j hj'] at hZero
      norm_num at hZero
    · rw [hSelected] at hZero
      norm_num at hZero
  have hSelector : Selected n 5 := by
    refine ⟨⟨hSelected, fun j hj => ?_⟩, fun j hj => ?_⟩
    · rw [hEarlier j hj]
      norm_num
    · unfold NoProperFactorAt
      rw [hGcd j hj]
      omega
  refine ⟨hn, hOdd, not_square_of_five_mod_eight h.1, hSelector, ?_⟩
  have hQ : Nat.Coprime 4 n := by
    simpa only [Nat.reducePow] using (Nat.coprime_two_left.mpr hOdd).pow_left 2
  rw [show (selfridgeQ 5).natAbs = 4 by decide]
  exact hQ.gcd_eq_one

set_option maxHeartbeats 1500000 in
theorem original_ss_ww_of_full_neighbours {N : ℕ}
    (hSq : Squarefree N) (hN : Residues N)
    (hPrime : ∀ p : ℕ, p.Prime → p ∣ N → Residues p)
    (hPred : ∀ p : ℕ, p.Prime → p ∣ N → p - 1 ∣ N - 1)
    (hSucc : ∀ p : ℕ, p.Prime → p ∣ N → p + 1 ∣ N + 1) :
    bpswSS N = true ∧ bpswWW N = true := by
  have hInert (p : ℕ) (hp : p.Prime) (hpN : p ∣ N) : p % 8 = 5 ∧ jacobiSym (-15) p = -1 := by
    have hpRes := hPrime p hp hpN
    exact ⟨hpRes.1, by
      simpa only [SparseRowCompositeMarks.selector_neg_fifteen_and_neg_seven.1] using
        (selector_characters_of_residues hpRes).2⟩
  have hCrit := SparseRowCompositeMarks.neg_fifteen_sparse_successor_iff (fun _ => 1)
    (inputGuards_of_residues hN) hSq hN.1 hInert hPred
    (fun p hp hpN => by simpa only [Nat.div_one] using hSucc p hp hpN)
    (fun _ _ _ => ⟨one_dvd _, Nat.coprime_one_left _⟩)
  dsimp only at hCrit
  refine ⟨hCrit.2.2.mpr ?_, hCrit.2.1.mpr ?_⟩
  all_goals
    intro p hp hpN
    rw [Nat.gcd_one_left]
    exact one_dvd _

set_option maxHeartbeats 1500000 in
structure FullNeighbourWitness (N : ℕ) : Prop where
  not_prime : ¬ N.Prime
  squarefree : Squarefree N
  residues : Residues N
  prime_residues : ∀ p : ℕ, p.Prime → p ∣ N → Residues p
  predecessors : ∀ p : ℕ, p.Prime → p ∣ N → p - 1 ∣ N - 1
  successors : ∀ p : ℕ, p.Prime → p ∣ N → p + 1 ∣ N + 1

set_option maxHeartbeats 1500000 in
theorem not_correct_ss_ww_of_exists_full_neighbours (hExists : ∃ N, FullNeighbourWitness N) :
    (¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n) ∧
      (¬ ∀ n : ℕ, bpswWW n = true ↔ Nat.Prime n) := by
  obtain ⟨N, hN⟩ := hExists
  obtain ⟨hSS, hWW⟩ := original_ss_ww_of_full_neighbours hN.squarefree hN.residues hN.prime_residues
    hN.predecessors hN.successors
  exact ⟨fun h => hN.not_prime ((h N).mp hSS), fun h => hN.not_prime ((h N).mp hWW)⟩

end BPSW.NegFifteenFullNeighbours
end

/- Adapted from BPSW.NegFifteenProduct in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.NegFifteenProduct

open scoped BigOperators
open BPSW.NegFifteenFullNeighbours

def candidate (A B : Finset ℕ) : ℕ := ∏ p ∈ A ∪ B, p

structure OldConditions (p t d Q : ℕ) : Prop where
  pred_dvd : p - 1 ∣ d
  pred_mod : t ≡ 1 [MOD p - 1]
  succ_split : ∃ M R : ℕ, p + 1 = M * R ∧ M ∣ d ∧ R ∣ Q ∧
    M.Coprime R ∧ M ∣ t + 1

def AuxiliaryConditions (S : Finset ℕ) (p t d : ℕ) : Prop :=
  ∃ M R : ℕ, p ^ 2 - 1 = M * R ∧ M.Coprime R ∧ M ∣ d ∧
    t ≡ p [MOD M] ∧ (∏ r ∈ S.erase p, r) ≡ 1 [MOD R]

structure ProductWitness (A B : Finset ℕ) (t d Q : ℕ) : Prop where
  disjoint : Disjoint A B
  two_le_card : 2 ≤ (A ∪ B).card
  primes : ∀ p ∈ A ∪ B, p.Prime ∧ 13 < p ∧ Residues p
  modulus_dvd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d
  target_residues : Residues t
  target_mod : candidate A B ≡ t [MOD d]
  residual_dvd : Q ∣ candidate A B + 1
  old : ∀ p ∈ A, OldConditions p t d Q
  auxiliary : ∀ p ∈ B, AuxiliaryConditions (A ∪ B) p t d

private theorem residues_of_target {N t d : ℕ}
    (hMod : N ≡ t [MOD d]) (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d)
    (ht : Residues t) : Residues N := by
  have hResidue (r : ℕ) (hr : r ∣ 8 * 3 * 5 * 7 * 11 * 13) :
      N % r = t % r := hMod.of_dvd (hr.trans hd)
  exact ⟨(hResidue 8 (by decide)).trans ht.1,
    (hResidue 3 (by decide)).trans ht.2.1,
    (hResidue 5 (by decide)).trans ht.2.2.1,
    (hResidue 7 (by decide)).trans ht.2.2.2.1,
    (hResidue 11 (by decide)).trans ht.2.2.2.2.1,
    (hResidue 13 (by decide)).trans ht.2.2.2.2.2⟩

theorem old_neighbours {N p t d Q : ℕ}
    (hN : 1 ≤ N) (hMod : N ≡ t [MOD d]) (hQ : Q ∣ N + 1)
    (hOld : OldConditions p t d Q) : p - 1 ∣ N - 1 ∧ p + 1 ∣ N + 1 := by
  have hPred := (hMod.of_dvd hOld.pred_dvd).trans hOld.pred_mod
  obtain ⟨M, R, hSplit, hMd, hRQ, hCop, hMt⟩ := hOld.succ_split
  have hAdd := (hMod.of_dvd hMd).add_right 1
  have hMN : M ∣ N + 1 :=
    Nat.modEq_zero_iff_dvd.mp (hAdd.trans (Nat.modEq_zero_iff_dvd.mpr hMt))
  refine ⟨(Nat.modEq_iff_dvd' hN).mp hPred.symm, ?_⟩
  rw [hSplit]
  exact hCop.mul_dvd_of_dvd_of_dvd hMN (hRQ.trans hQ)

theorem auxiliary_product_modEq_square_sub_one {S : Finset ℕ} {p t d : ℕ}
    (hp : p ∈ S) (hMod : (∏ r ∈ S, r) ≡ t [MOD d])
    (hAux : AuxiliaryConditions S p t d) :
    (∏ r ∈ S, r) ≡ p [MOD p ^ 2 - 1] := by
  obtain ⟨M, R, hSplit, hCop, hMd, ht, hRest⟩ := hAux
  have hModM := (hMod.of_dvd hMd).trans ht
  have hProduct : (∏ r ∈ S.erase p, r) * p = ∏ r ∈ S, r :=
    Finset.prod_erase_mul S (fun r => r) hp
  have hModR : (∏ r ∈ S, r) ≡ p [MOD R] := by
    simpa only [hProduct, one_mul] using hRest.mul_right p
  simpa only [hCop.lcm_eq_mul, ← hSplit] using Nat.mod_lcm hModM hModR

private theorem neighbours_of_square_modEq {N p : ℕ}
    (hN : 1 ≤ N) (hp : 1 ≤ p) (hMod : N ≡ p [MOD p ^ 2 - 1]) :
    p - 1 ∣ N - 1 ∧ p + 1 ∣ N + 1 := by
  have hFactor : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    apply Nat.sub_eq_of_eq_add
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.add_sub_cancel_left]
    ring
  have hPred : p - 1 ∣ p ^ 2 - 1 := hFactor ▸ dvd_mul_right (p - 1) (p + 1)
  have hSucc : p + 1 ∣ p ^ 2 - 1 := hFactor ▸ dvd_mul_left (p + 1) (p - 1)
  have hpPred : 1 ≡ p [MOD p - 1] := (Nat.modEq_iff_dvd' hp).mpr dvd_rfl
  have hpSucc : p + 1 ≡ 0 [MOD p + 1] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  exact ⟨(Nat.modEq_iff_dvd' hN).mp (hpPred.trans (hMod.of_dvd hPred).symm),
    Nat.modEq_zero_iff_dvd.mp (((hMod.of_dvd hSucc).add_right 1).trans hpSucc)⟩

private theorem prime_dvd_product_iff {S : Finset ℕ}
    (hPrime : ∀ r ∈ S, Nat.Prime r) {p : ℕ} (hp : p.Prime) :
    p ∣ (∏ r ∈ S, r) ↔ p ∈ S := by
  constructor
  · intro hd
    obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp hd
    exact (Nat.prime_dvd_prime_iff_eq hp (hPrime r hr)).mp hpr ▸ hr
  · exact fun h => Finset.dvd_prod_of_mem (fun r : ℕ => r) h

private theorem squarefree_product {S : Finset ℕ} (hPrime : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hpPrime := hPrime p (Finset.mem_insert_self p S)
    have hSPrime (q : ℕ) (hq : q ∈ S) := hPrime q (Finset.mem_insert_of_mem hq)
    have hCoprime : p.Coprime (∏ q ∈ S, q) :=
      hpPrime.coprime_iff_not_dvd.mpr (fun hd =>
        hp ((prime_dvd_product_iff hSPrime hpPrime).mp hd))
    rw [Finset.prod_insert hp]
    exact (Nat.squarefree_mul hCoprime).mpr ⟨hpPrime.squarefree, ih hSPrime⟩

theorem fullNeighbourWitness_of_product {A B : Finset ℕ} {t d Q : ℕ}
    (h : ProductWitness A B t d Q) : FullNeighbourWitness (candidate A B) := by
  have hPrime (p : ℕ) (hp : p ∈ A ∪ B) := (h.primes p hp).1
  have hPrimeDvd {p : ℕ} (hp : p.Prime) :
      p ∣ candidate A B ↔ p ∈ A ∪ B := prime_dvd_product_iff hPrime hp
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp
    (lt_of_lt_of_le (by decide : 1 < 2) h.two_le_card)
  have hNpos : 1 ≤ candidate A B := Nat.one_le_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr (fun r hr => (hPrime r hr).ne_zero))
  have hNeighbours (r : ℕ) (hr : r ∈ A ∪ B) :
      r - 1 ∣ candidate A B - 1 ∧ r + 1 ∣ candidate A B + 1 := by
    rcases Finset.mem_union.mp hr with hrA | hrB
    · exact old_neighbours hNpos h.target_mod h.residual_dvd (h.old r hrA)
    · exact neighbours_of_square_modEq hNpos (hPrime r hr).one_le
        (auxiliary_product_modEq_square_sub_one hr h.target_mod (h.auxiliary r hrB))
  refine ⟨?_, squarefree_product hPrime,
    residues_of_target h.target_mod h.modulus_dvd h.target_residues,
    fun r hr hd => (h.primes r ((hPrimeDvd hr).mp hd)).2.2,
    fun r hr hd => (hNeighbours r ((hPrimeDvd hr).mp hd)).1,
    fun r hr hd => (hNeighbours r ((hPrimeDvd hr).mp hd)).2⟩
  intro hNPrime
  have hEqp := (Nat.prime_dvd_prime_iff_eq (hPrime p hp) hNPrime).mp
    ((hPrimeDvd (hPrime p hp)).mpr hp)
  have hEqq := (Nat.prime_dvd_prime_iff_eq (hPrime q hq) hNPrime).mp
    ((hPrimeDvd (hPrime q hq)).mpr hq)
  exact hpq (hEqp.trans hEqq.symm)

theorem not_correct_ss_of_exists_product
    (hExists : ∃ A B : Finset ℕ, ∃ t d Q : ℕ, ProductWitness A B t d Q) :
    ¬ ∀ n : ℕ, bpswSS n = true ↔ Nat.Prime n := by
  obtain ⟨A, B, t, d, Q, h⟩ := hExists
  exact (not_correct_ss_ww_of_exists_full_neighbours
    ⟨candidate A B, fullNeighbourWitness_of_product h⟩).1

end BPSW.NegFifteenProduct
end

/- Adapted from BPSW.NegFifteenSingle in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.NegFifteenSingle

open NegFifteenProduct NegFifteenFullNeighbours

theorem paid_one {a P t d M e : ℕ} (ht : a * P ≡ t [MOD d])
    (ht2 : t ^ 2 ≡ 1 [MOD d]) (he : Odd e) (hP : P ^ e ≡ 1 [MOD d])
    (hM : M ∣ d) (ha : a ^ 2 ≡ 1 [MOD M]) : P ≡ 1 [MOD M] := by
  have hh : (a * P) ^ 2 ≡ 1 [MOD M] := ((ht.pow 2).trans ht2).of_dvd hM
  rw [mul_pow] at hh
  have h2 : P ^ 2 ≡ 1 [MOD M] := by
    simpa only [one_mul] using (ha.mul_right (P ^ 2)).symm.trans hh
  obtain ⟨i, rfl⟩ := he
  rw [pow_succ, pow_mul] at hP
  simpa only [one_pow, one_mul] using
    ((h2.pow i).mul_right P).symm.trans (hP.of_dvd hM)

theorem shared_one {a P J Q : ℕ} (hQ : Q ∣ a * P + 1)
    (hJ : J ∣ Q) (ha : J ∣ a + 1) : P ≡ 1 [MOD J] := by
  have h₁ : a * P + P ≡ 0 [MOD J] := by
    simpa only [add_mul, one_mul, zero_mul] using
      (Nat.modEq_zero_iff_dvd.mpr ha).mul_right P
  have h₂ : a * P + 1 ≡ 0 [MOD J] := Nat.modEq_zero_iff_dvd.mpr (hJ.trans hQ)
  exact Nat.ModEq.add_left_cancel' _ (h₁.trans h₂.symm)

theorem rest_one {a P t d Q M J R e : ℕ} (ha : 1 ≤ a)
    (ht : a * P ≡ t [MOD d]) (ht2 : t ^ 2 ≡ 1 [MOD d])
    (he : Odd e) (hP : P ^ e ≡ 1 [MOD d]) (hQ : Q ∣ a * P + 1)
    (hs : a ^ 2 - 1 = M * J * R) (hc : M.Coprime J) (hc' : (M * J).Coprime R)
    (hM : M ∣ d) (hJ : J ∣ Q) (hj : J ∣ a + 1) (hr : P ≡ 1 [MOD R]) :
    P ≡ 1 [MOD a ^ 2 - 1] := by
  have ha2 : a ^ 2 ≡ 1 [MOD M] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow 2 a ha)).mpr
    rw [hs]
    exact (dvd_mul_right M J).trans (dvd_mul_right _ _)
  have hpaid := paid_one ht ht2 he hP hM ha2
  have hshared := shared_one hQ hJ hj
  have hb := Nat.mod_lcm hpaid hshared
  rw [hc.lcm_eq_mul] at hb
  simpa only [hc'.lcm_eq_mul, ← hs] using Nat.mod_lcm hb hr

theorem witness {A : Finset ℕ} {a t d Q M J R e : ℕ} (hA : A.Nonempty)
    (hout : a ∉ A) (ha : a.Prime ∧ 13 < a ∧ Residues a)
    (hp : ∀ p ∈ A, p.Prime ∧ 13 < p ∧ Residues p)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (htarget : Residues t)
    (ht : a * (∏ p ∈ A, p) ≡ t [MOD d]) (ht2 : t ^ 2 ≡ 1 [MOD d])
    (he : Odd e) (hP : (∏ p ∈ A, p) ^ e ≡ 1 [MOD d])
    (hQ : Q ∣ a * (∏ p ∈ A, p) + 1)
    (hOld : ∀ p ∈ A, OldConditions p t d Q)
    (hs : a ^ 2 - 1 = M * J * R) (hc : M.Coprime J) (hc' : (M * J).Coprime R)
    (hM : M ∣ d) (hJ : J ∣ Q) (hj : J ∣ a + 1) (hr : (∏ p ∈ A, p) ≡ 1 [MOD R]) :
    ProductWitness A {a} t d Q := by
  have hset : A ∪ {a} = insert a A := by ext; simp
  have hprod : candidate A {a} = a * (∏ p ∈ A, p) := by
    rw [candidate, hset, Finset.prod_insert hout]
  refine ⟨by simpa using hout, ?_, ?_, hd, htarget, hprod.symm ▸ ht, ?_, hOld, ?_⟩
  · rw [hset, Finset.card_insert_of_notMem hout]
    exact Nat.succ_le_succ (Finset.card_pos.mpr hA)
  · intro p h
    rcases Finset.mem_union.mp h with h | h
    · exact hp p h
    · exact (Finset.mem_singleton.mp h).symm ▸ ha
  · rwa [hprod]
  · intro p h
    obtain rfl := Finset.mem_singleton.mp h
    refine ⟨1, p ^ 2 - 1, (one_mul _).symm, Nat.coprime_one_left _, one_dvd _,
      by rw [Nat.ModEq, Nat.mod_one, Nat.mod_one], ?_⟩
    rw [hset, Finset.erase_insert hout]
    exact rest_one ha.1.one_le ht ht2 he hP hQ hs hc hc' hM hJ hj hr

end BPSW.NegFifteenSingle
end

/- Adapted from BPSW.NegFifteenPhysical in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.NegFifteenPhysical

open NegFifteenProduct NegFifteenFullNeighbours

abbrev V (d Q R : ℕ) := (ZMod d)ˣ × (ZMod Q)ˣ × (ZMod R)ˣ

private theorem projected_product {K : Type*} [CommMonoid K] {m : ℕ}
    (A : Finset ℕ) (u : ℕ → K) (y : K) (f : K →* ZMod m)
    (hu : ∀ p ∈ A, f (u p) = (p : ZMod m))
    (hHit : ∏ p ∈ A, u p = y) :
    f y = (((∏ p ∈ A, p) : ℕ) : ZMod m) := by
  rw [← hHit, map_prod, Nat.cast_prod]
  exact Finset.prod_congr rfl hu

theorem projections_of_hit {A : Finset ℕ} {d Q R : ℕ}
    (u : ℕ → V d Q R) (y : V d Q R)
    (hu : ∀ p ∈ A, (↑((u p).1) : ZMod d) = (p : ZMod d) ∧
      (↑((u p).2.1) : ZMod Q) = (p : ZMod Q) ∧
      (↑((u p).2.2) : ZMod R) = (p : ZMod R))
    (hHit : ∏ p ∈ A, u p = y) :
    (↑y.1 : ZMod d) = (((∏ p ∈ A, p) : ℕ) : ZMod d) ∧
    (↑y.2.1 : ZMod Q) = (((∏ p ∈ A, p) : ℕ) : ZMod Q) ∧
    (↑y.2.2 : ZMod R) = (((∏ p ∈ A, p) : ℕ) : ZMod R) := by
  let fd : V d Q R →* ZMod d :=
    (Units.coeHom (ZMod d)).comp (MonoidHom.fst _ _)
  let fQ : V d Q R →* ZMod Q :=
    ((Units.coeHom (ZMod Q)).comp (MonoidHom.fst _ _)).comp (MonoidHom.snd _ _)
  let fR : V d Q R →* ZMod R :=
    ((Units.coeHom (ZMod R)).comp (MonoidHom.snd _ _)).comp (MonoidHom.snd _ _)
  exact ⟨projected_product A u y fd (fun p hp => (hu p hp).1) hHit,
    projected_product A u y fQ (fun p hp => (hu p hp).2.1) hHit,
    projected_product A u y fR (fun p hp => (hu p hp).2.2) hHit⟩

theorem integer_conditions_of_hit {A : Finset ℕ} {a t d Q R e : ℕ}
    (u : ℕ → V d Q R) (y : V d Q R)
    (hu : ∀ p ∈ A, (↑((u p).1) : ZMod d) = (p : ZMod d) ∧
      (↑((u p).2.1) : ZMod Q) = (p : ZMod Q) ∧
      (↑((u p).2.2) : ZMod R) = (p : ZMod R))
    (hHit : ∏ p ∈ A, u p = y)
    (hOrder : (↑y.1 : ZMod d) ^ e = 1)
    (hPaid : (a : ZMod d) * (↑y.1 : ZMod d) = (t : ZMod d))
    (hSuccessor : (a : ZMod Q) * (↑y.2.1 : ZMod Q) + 1 = 0)
    (hRough : y.2.2 = 1) :
    (a * (∏ p ∈ A, p) ≡ t [MOD d]) ∧
    ((∏ p ∈ A, p) ^ e ≡ 1 [MOD d]) ∧
    Q ∣ a * (∏ p ∈ A, p) + 1 ∧
    ((∏ p ∈ A, p) ≡ 1 [MOD R]) := by
  obtain ⟨hd, hQ, hR⟩ := projections_of_hit u y hu hHit
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_mul, ← hd] using hPaid
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_pow, Nat.cast_one, ← hd] using hOrder
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ← hQ] using hSuccessor
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [Nat.cast_one, ← hR, hRough, Units.val_one]

theorem witness_of_hit {A : Finset ℕ} {a t d Q M J R e : ℕ}
    (u : ℕ → V d Q R) (y : V d Q R)
    (hu : ∀ p ∈ A, (↑((u p).1) : ZMod d) = (p : ZMod d) ∧
      (↑((u p).2.1) : ZMod Q) = (p : ZMod Q) ∧
      (↑((u p).2.2) : ZMod R) = (p : ZMod R))
    (hHit : ∏ p ∈ A, u p = y)
    (hOrder : (↑y.1 : ZMod d) ^ e = 1)
    (hPaid : (a : ZMod d) * (↑y.1 : ZMod d) = (t : ZMod d))
    (hSuccessor : (a : ZMod Q) * (↑y.2.1 : ZMod Q) + 1 = 0)
    (hRough : y.2.2 = 1)
    (hA : A.Nonempty) (hout : a ∉ A) (ha : a.Prime ∧ 13 < a ∧ Residues a)
    (hp : ∀ p ∈ A, p.Prime ∧ 13 < p ∧ Residues p)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (htarget : Residues t)
    (ht2 : t ^ 2 ≡ 1 [MOD d]) (he : Odd e)
    (hOld : ∀ p ∈ A, OldConditions p t d Q)
    (hs : a ^ 2 - 1 = M * J * R) (hc : M.Coprime J) (hc' : (M * J).Coprime R)
    (hM : M ∣ d) (hJ : J ∣ Q) (hj : J ∣ a + 1) :
    ProductWitness A {a} t d Q := by
  obtain ⟨ht, hP, hQ, hr⟩ :=
    integer_conditions_of_hit u y hu hHit hOrder hPaid hSuccessor hRough
  exact NegFifteenSingle.witness hA hout ha hp hd htarget ht ht2 he hP hQ hOld
    hs hc hc' hM hJ hj hr

end BPSW.NegFifteenPhysical
end

/- Adapted from BPSW.NegFifteenTrial in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.NegFifteenTrial

open NegFifteenPhysical NegFifteenProduct NegFifteenFullNeighbours OldHit OldPower OldQuotient

def rough (d Q R : ℕ) : (ZMod R)ˣ →* V d Q R where
  toFun x := (1, 1, x)
  map_one' := rfl
  map_mul' x y := by simp

def paidIn (d Q R : ℕ) : (ZMod d)ˣ →* V d Q R where
  toFun x := (x, 1, 1)
  map_one' := rfl
  map_mul' x y := by simp

def labelIn (d Q R : ℕ) : (ZMod Q)ˣ →* V d Q R where
  toFun x := (1, x, 1)
  map_one' := rfl
  map_mul' x y := by simp

theorem decompose {d Q R : ℕ} (χ : AddChar (Additive (V d Q R)) ℂ) (x : V d Q R) :
    χ (Additive.ofMul x) =
      pull (paidIn d Q R) χ (Additive.ofMul x.1) *
      pull (labelIn d Q R) χ (Additive.ofMul x.2.1) *
      pull (rough d Q R) χ (Additive.ofMul x.2.2) := by
  have he : x = paidIn d Q R x.1 * labelIn d Q R x.2.1 * rough d Q R x.2.2 := by
    ext <;> simp [paidIn, labelIn, rough]
  calc
    _ = χ (Additive.ofMul (paidIn d Q R x.1) + Additive.ofMul (labelIn d Q R x.2.1) +
        Additive.ofMul (rough d Q R x.2.2)) :=
      congrArg (fun z => χ (Additive.ofMul z)) he
    _ = _ := by rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]; rfl

variable {G : Type} [CommGroup G] [Fintype G]

structure Trial (B : Finset ℕ) (b : ℕ → G) (C : G)
    (t d Q a R : ℕ) (H : Type) [CommGroup H] where
  π : V d Q R →* G × H
  onto : Function.Surjective π
  u : ℕ → V d Q R
  y : V d Q R
  agree : ∀ i ∈ B, (π (u i)).1 = b i
  target : π y = (C, 1)
  lift : ∀ i ∈ B, ((u i).1 : ZMod d) = i ∧
    ((u i).2.1 : ZMod Q) = i ∧ ((u i).2.2 : ZMod R) = i
  order : ∃ e : ℕ, Odd e ∧ (y.1 : ZMod d) ^ e = 1
  paid : (a : ZMod d) * (y.1 : ZMod d) = t
  successor : (a : ZMod Q) * (y.2.1 : ZMod Q) + 1 = 0
  last : y.2.2 = 1
  outside : a ∉ B
  prime : a.Prime ∧ 13 < a ∧ Residues a
  split : ∃ M J : ℕ, a ^ 2 - 1 = M * J * R ∧ M.Coprime J ∧ (M * J).Coprime R ∧
    M ∣ d ∧ J ∣ Q ∧ J ∣ a + 1

theorem witness_or_rough (B : Finset ℕ) (b : ℕ → G) (t d Q : ℕ)
    [NeZero d] [NeZero Q]
    (hB : ∀ i ∈ B, i.Prime ∧ 13 < i ∧ Residues i)
    (hOld : ∀ i ∈ B, OldConditions i t d Q)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (ht : Residues t) (ht2 : t ^ 2 ≡ 1 [MOD d])
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ)
    {q : ℝ} (heq : q = 1 - (1-p)^L) (hq : 0 < q) (hq1 : q < 1) :
    ∃ (g : G) (t₀ : ℕ), (∃ J ⊆ B, (∏ i ∈ J, b i) = g) ∧ 2 ^ t₀ ≤ Fintype.card G ∧
      ∀ (a R : ℕ) [NeZero R] (H : Type) [CommGroup H] [Fintype H]
        (w : Trial B b (g^L) t d Q a R H) (D e : ℝ) (E M : ℕ) (K : Set (V d Q R)),
        0 < D → (B.card : ℝ) * (2*p*Fintype.card H) ≤ D / 4 →
        (L : ℝ) * D * (2*p*Fintype.card H) ≤ 1 / 4 → (∀ h : H, h ^ L = 1) →
        (Fintype.card (V d Q R) : ℝ) *
          ((1-q)^B.card + Real.exp (-(q*(1-q)*e)/2)) <
        (Fintype.card (G × H) : ℝ) * ((1-q)^t₀ *
          (1 / (Fintype.card G : ℝ) / (Fintype.card H : ℝ) / 2) ^ L) →
        (∀ j : ℕ, 0 < j → j ≤ M → j ∣ E) →
        (∀ x : V d Q R, w.π x = 1 → ∃ z ∈ K, z ^ E = x) →
        (∀ ψ : AddChar (Additive (V d Q R)) ℂ, pull (rough d Q R) ψ = 1 →
          (∑ i ∈ B, ‖1 - ψ (Additive.ofMul (w.u i))‖ ^ 2) ≤ (E : ℝ)^2 * e →
          ∀ z ∈ K, ψ (Additive.ofMul z) = 1) →
        (∃ A ⊆ B, ProductWitness A {a} t d Q) ∨
          ∃ χ : AddChar (Additive (V d Q R)) ℂ,
            (∑ i ∈ B, ‖1 - χ (Additive.ofMul (w.u i))‖ ^ 2) < e ∧
            M < orderOf (pull (rough d Q R) χ) := by
  obtain ⟨g, t₀, hg, ht₀, h⟩ := hit_or_near B p b hp hp1 L heq hq hq1
  refine ⟨g, t₀, hg, ht₀, ?_⟩
  intro a R _ H _ _ w D e E M K hD hs hx he hgap hm hpre hpure
  rcases h H D hD hs hx he (V d Q R) w.π w.onto w.u w.y e w.agree w.target hgap with
    ⟨A, hA, hne, hprod⟩ | ⟨χ, hχ, hker⟩
  · obtain ⟨n, hn, ho⟩ := w.order
    obtain ⟨m, j, hsplit, hc, hc', hmd, hjQ, hja⟩ := w.split
    exact Or.inl ⟨A, hA, witness_of_hit w.u w.y (fun i hi => w.lift i (hA hi))
      hprod ho w.paid w.successor w.last hne (fun ha => w.outside (hA ha)) w.prime
      (fun i hi => hB i (hA hi)) hd ht ht2 hn (fun i hi => hOld i (hA hi))
      hsplit hc hc' hmd hjQ hja⟩
  · exact Or.inr ⟨χ, hχ, rough_order B w.u w.π (rough d Q R) K E M e hm hpre hpure χ hχ hker⟩

end BPSW.NegFifteenTrial
end

/- Adapted from BPSW.NegFifteenClass in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.NegFifteenClass

open NegFifteenPhysical NegFifteenProduct NegFifteenFullNeighbours NegFifteenTrial
open OldPowerImage OldProjection OldQuotient

abbrev Char (n : ℕ) := AddChar (Additive (ZMod n)ˣ) ℂ

variable {d Q R : ℕ}

def labels (K : Subgroup (ZMod Q)ˣ) (E : ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (i : ℕ) : oldGroup (ZMod d)ˣ K E :=
  (u i, QuotientGroup.mk' (powerImage K E) (v i))

def pure (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (K : Subgroup (ZMod Q)ˣ) (e : ℝ) : Prop :=
  ∀ (ψ : Char d) (ν : Char Q),
    (∑ i ∈ B, ‖1 - ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (v i))‖ ^ 2) ≤ e →
    ∀ z ∈ K, ν (Additive.ofMul z) = 1

def mixed (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (r : ℕ → (ZMod R)ˣ) (e : ℝ) (M : ℕ) : Prop :=
  ∃ (ψ : Char d) (ν : Char Q) (χ : Char R),
    (∑ i ∈ B, ‖1 - ψ (Additive.ofMul (u i)) * ν (Additive.ofMul (v i)) *
      χ (Additive.ofMul (r i))‖ ^ 2) < e ∧ M < orderOf χ

theorem pure_lift (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (r : ℕ → (ZMod R)ˣ) (K : Subgroup (ZMod Q)ˣ) (e : ℝ) (hp : pure B u v K e)
    (χ : AddChar (Additive (V d Q R)) ℂ) (hχ : pull (rough d Q R) χ = 1)
    (he : (∑ i ∈ B, ‖1 - χ (Additive.ofMul (u i, v i, r i))‖ ^ 2) ≤ e) :
    ∀ z ∈ {y : V d Q R | y.1 = 1 ∧ y.2.1 ∈ K}, χ (Additive.ofMul z) = 1 := by
  have hn := hp (pull (paidIn d Q R) χ) (pull (labelIn d Q R) χ) (by
    simp only [decompose χ, hχ, AddChar.one_apply, mul_one] at he
    exact he)
  intro z hz
  rw [decompose χ z, hχ, hn _ hz.2, hz.1]
  simp

structure Eligible (B : Finset ℕ) (t a R : ℕ) (K : Subgroup (ZMod Q)ˣ) (E : ℕ)
    (C : oldGroup (ZMod d)ˣ K E) : Prop where
  outside : a ∉ B
  prime : a.Prime ∧ 13 < a ∧ Residues a
  paid : (a : ZMod d) * (C.1 : ZMod d) = t
  lift : ∃ z : (ZMod Q)ˣ, (a : ZMod Q) * (z : ZMod Q) + 1 = 0 ∧
    QuotientGroup.mk' (powerImage K E) z = C.2
  split : ∃ m j : ℕ, a ^ 2 - 1 = m * j * R ∧ m.Coprime j ∧ (m * j).Coprime R ∧
    m ∣ d ∧ j ∣ Q ∧ j ∣ a + 1

variable [NeZero d] [NeZero Q]

def Gap (B : Finset ℕ) (p q e : ℝ) (L t₀ E R : ℕ) [NeZero R]
    (K : Subgroup (ZMod Q)ˣ) (d : ℕ) [NeZero d] : Prop :=
  let G := oldGroup (ZMod d)ˣ K E
  let H := lateGroup (ZMod R)ˣ E
  (∃ D : ℝ, 0 < D ∧ (B.card : ℝ) * (2*p*Fintype.card H) ≤ D / 4 ∧
    (L : ℝ) * D * (2*p*Fintype.card H) ≤ 1 / 4) ∧
  (Fintype.card (V d Q R) : ℝ) *
    ((1-q)^B.card + Real.exp (-(q*(1-q)*e)/2)) <
  (Fintype.card (G × H) : ℝ) * ((1-q)^t₀ *
    (1 / (Fintype.card G : ℝ) / (Fintype.card H : ℝ) / 2) ^ L)

theorem class_or_mixed (B : Finset ℕ) (t : ℕ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ) (K : Subgroup (ZMod Q)ˣ)
    (hu : ∀ i ∈ B, (u i : ZMod d) = i) (hv : ∀ i ∈ B, (v i : ZMod Q) = i)
    (hB : ∀ i ∈ B, i.Prime ∧ 13 < i ∧ Residues i)
    (hOld : ∀ i ∈ B, OldConditions i t d Q)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (ht : Residues t) (ht2 : t ^ 2 ≡ 1 [MOD d])
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ)
    {q : ℝ} (heq : q = 1 - (1-p)^L) (hq : 0 < q) (hq1 : q < 1)
    (E M : ℕ) (hm : ∀ j : ℕ, 0 < j → j ≤ M → j ∣ E) (hL : E ∣ L)
    (ho : ∀ x : (ZMod d)ˣ, ∃ n : ℕ, Odd n ∧ (x ^ L) ^ n = 1)
    (e : ℝ) (hpure : pure B u v K ((E : ℝ)^2 * e)) :
    ∃ (g : oldGroup (ZMod d)ˣ K E) (t₀ : ℕ),
      (∃ J ⊆ B, (∏ i ∈ J, labels K E u v i) = g) ∧
      2 ^ t₀ ≤ Fintype.card (oldGroup (ZMod d)ˣ K E) ∧
      ∀ (a R : ℕ) [NeZero R] (r : ℕ → (ZMod R)ˣ),
        (∀ i ∈ B, (r i : ZMod R) = i) → Eligible B t a R K E (g^L) →
        Gap B p q e L t₀ E R K d →
        (∃ A ⊆ B, ProductWitness A {a} t d Q) ∨ mixed B u v r e M := by
  obtain ⟨g, t₀, hg, ht₀, h⟩ :=
    witness_or_rough B (labels K E u v) t d Q hB hOld hd ht ht2 p hp hp1 L heq hq hq1
  refine ⟨g, t₀, hg, ht₀, ?_⟩
  intro a R _ r hr ha hgap
  obtain ⟨z, hz, hclass⟩ := ha.lift
  obtain ⟨n, hn, hpow⟩ := ho g.1
  let H := lateGroup (ZMod R)ˣ E
  let w : Trial B (labels K E u v) (g^L) t d Q a R H := {
    π := project K E
    onto := project_onto K E
    u := fun i => (u i, v i, r i)
    y := ((g^L).1, z, 1)
    agree := fun _ _ => rfl
    target := by
      change (((g^L).1, QuotientGroup.mk' (powerImage K E) z),
        QuotientGroup.mk' (powerImage (⊤ : Subgroup (ZMod R)ˣ) E) 1) = _
      rw [hclass, map_one]
    lift := fun i hi => ⟨hu i hi, hv i hi, hr i hi⟩
    order := ⟨n, hn, by
      change (↑(g.1 ^ L) : ZMod d) ^ n = 1
      rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]⟩
    paid := ha.paid
    successor := hz
    last := rfl
    outside := ha.outside
    prime := ha.prime
    split := ha.split }
  obtain ⟨⟨D, hD, hs, hx⟩, hgap'⟩ := hgap
  have he (x : H) : x ^ L = 1 := by
    obtain ⟨j, hj⟩ := hL
    rw [hj, pow_mul, late_pow, one_pow]
  rcases h a R H w D e E M _ hD hs hx he hgap' hm (project_root K E)
      (pure_lift B u v r K _ hpure) with hhit | ⟨χ, hχ, hlarge⟩
  · exact Or.inl hhit
  · refine Or.inr ⟨pull (paidIn d Q R) χ, pull (labelIn d Q R) χ,
      pull (rough d Q R) χ, ?_, hlarge⟩
    simp only [decompose χ] at hχ
    exact hχ

end BPSW.NegFifteenClass
end

/- Adapted from BPSW.LocalPrescription in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.LocalPrescription

open NegFifteenClass LocalImage LocalPure OldQuotient LocalJoin OldPowerImage

variable {ι : Type} {G : ι → Type} [∀ i, CommGroup (G i)] {d Q : ℕ}

set_option maxHeartbeats 260000 in
noncomputable def axis (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (i : ι) : G i →* (ZMod Q)ˣ :=
  ρ.toMonoidHom.comp (MonoidHom.mulSingle G i)

set_option maxHeartbeats 260000 in
noncomputable def localChar (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (i : ι) :
    NegFifteenClass.Char Q →* AddChar (Additive (G i)) ℂ where
  toFun ν := pull (axis ρ i) ν
  map_one' := by apply DFunLike.ext; intro z; rfl
  map_mul' _ _ := by apply DFunLike.ext; intro z; rfl

set_option maxHeartbeats 260000 in
noncomputable def readPair (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (j : ℕ) : NegFifteenClass.Char d × NegFifteenClass.Char Q →* ℂ where
  toFun z := z.1 (Additive.ofMul (u j)) * z.2 (Additive.ofMul (v j))
  map_one' := by change (1 : ℂ) * 1 = 1; simp
  map_mul' x y := by
    exact mul_mul_mul_comm _ _ _ _

variable [Fintype ι]

set_option maxHeartbeats 260000 in
theorem trivial_on_powers (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (m : ι → ℕ)
    (ν : NegFifteenClass.Char Q) (hν : ∀ i, orderOf (localChar ρ i ν) ∣ m i)
    (x : ∀ i, G i) : ν (Additive.ofMul (ρ (fun i => (x i)^m i))) = 1 := by
  let g : (ZMod Q)ˣ →* ℂ := ν.toMonoidHom
  change g (ρ (fun i => (x i)^m i)) = 1
  rw [← Finset.univ_prod_mulSingle (fun i => (x i)^m i), map_prod, map_prod]
  apply Finset.prod_eq_one
  intro i _
  change g (axis ρ i ((x i)^m i)) = 1
  rw [map_pow, map_pow]
  have hh := DFunLike.congr_fun (orderOf_dvd_iff_pow_eq_one.mp (hν i)) (Additive.ofMul (x i))
  rw [AddChar.pow_apply, AddChar.one_apply] at hh
  exact hh

set_option maxHeartbeats 260000 in
private theorem find_orders {P : Type} [CommGroup P] [Fintype P]
    {C : ι → Type} [∀ i, CommGroup (C i)] [∀ i, Finite (C i)]
    (π : ∀ i, P →* C i) (B : Finset ℕ) (f : ℕ → P →* ℂ)
    (hf : ∀ i ∈ B, ∀ z, ‖f i z‖ = 1) (e : ℝ) (he : 0 ≤ e)
    (N W : ℕ) (hN : (∏ i, Nat.card (C i)) ≤ 2 ^ N)
    (hW : ∀ z, err B f z ≤ (N : ℝ)^2 * e → (∏ i, orderOf (π i z)) ≤ W) :
    ∃ m : ι → ℕ, (∀ i, 0 < m i) ∧ (∏ i, m i) ≤ W^2 ∧
      ∀ z, err B f z ≤ e → ∀ i, orderOf (π i z) ∣ m i := by
  let S := Finset.univ.filter fun z => err B f z ≤ e
  let m := fun i => S.lcm fun z => orderOf (π i z)
  have hm (i : ι) : 0 < m i :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ _ => (orderOf_pos _).ne')
  have hbound : (∏ i, m i) ≤ W^2 :=
    capacity_le Finset.univ π B f hf S he (fun _ hz => (Finset.mem_filter.mp hz).2)
      N W hN hW
  refine ⟨m, hm, hbound, ?_⟩
  intro z hz i
  exact Finset.dvd_lcm (f := fun z => orderOf (π i z)) (show z ∈ S from
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)

variable [∀ i, Fintype (G i)] [∀ i, IsCyclic (G i)]

set_option maxHeartbeats 260000 in
theorem prescribe (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (e : ℝ) (he : 0 ≤ e) (N W E : ℕ)
    (hN : (∏ i, Nat.card (AddChar (Additive (G i)) ℂ)) ≤ 2 ^ N)
    (hsmall : ∀ (ψ : NegFifteenClass.Char d) (ν : NegFifteenClass.Char Q),
      (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j))‖ ^ 2)
        ≤ (N : ℝ)^2 * e → (∏ i, orderOf (localChar ρ i ν)) ≤ W) :
    ∃ m : ι → ℕ, (∀ i, 0 < m i) ∧ (∏ i, m i) ≤ W^2 ∧
      NegFifteenClass.pure B u v (localImage ρ m) e ∧
      (powerImage (localImage ρ m) E).index ≤ W^2 * Nat.card {z : (ZMod Q)ˣ // z ^ E = 1} := by
  let f := readPair u v
  let π := fun i => (localChar ρ i).comp (MonoidHom.snd (NegFifteenClass.Char d) (NegFifteenClass.Char Q))
  have hf : ∀ j ∈ B, ∀ z, ‖f j z‖ = 1 := by
    intro j _ z
    change ‖z.1 (Additive.ofMul (u j)) * z.2 (Additive.ofMul (v j))‖ = 1
    rw [norm_mul, z.1.norm_apply, z.2.norm_apply, one_mul]
  obtain ⟨m, hm, hbound, hdiv⟩ :=
    find_orders (C := fun i => AddChar (Additive (G i)) ℂ)
      (P := NegFifteenClass.Char d × NegFifteenClass.Char Q) π B f hf e he N W hN
        (by
          intro z hz
          simp only [π, MonoidHom.comp_apply]
          exact hsmall z.1 z.2 hz)
  refine ⟨m, hm, hbound, ?_, ?_⟩
  · intro ψ ν hψ z hz
    obtain ⟨x, rfl⟩ := (mem_localImage_iff ρ m z).mp hz
    have hh := hdiv (ψ, ν) hψ
    simp only [π, MonoidHom.comp_apply] at hh
    exact trivial_on_powers ρ m ν hh x
  · exact (index_powerImage_le (localImage ρ m) E).trans (Nat.mul_le_mul_right _
      ((index_le ρ m hm).trans hbound))

end BPSW.LocalPrescription
end

/- Adapted from BPSW.MasterRestriction in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.MasterRestriction

open NegFifteenClass OldQuotient LocalPrescription

noncomputable def restrictChar {W p : ℕ} (a : (ZMod p)ˣ →* (ZMod W)ˣ) :
    Char W →* Char p where
  toFun ν := pull a ν
  map_one' := by
    apply DFunLike.ext
    intro z
    rfl
  map_mul' _ _ := by
    apply DFunLike.ext
    intro z
    rfl

theorem restrict_eq {ι : Type} {W Q : ℕ} (j : ι → ℕ)
    (ρ : (∀ i, (ZMod (j i))ˣ) ≃* (ZMod Q)ˣ)
    (left : (ZMod W)ˣ →* (ZMod Q)ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ) (ν : Char Q) (i : ι)
    (h : left.comp (α (j i)) = axis ρ i) :
    restrictChar (α (j i)) (pull left ν) = localChar ρ i ν := by
  apply DFunLike.ext
  intro z
  change ν (Additive.ofMul ((left.comp (α (j i))) z.toMul)) =
    ν (Additive.ofMul (axis ρ i z.toMul))
  rw [h]

theorem restrict_one {W Q p : ℕ} (left : (ZMod W)ˣ →* (ZMod Q)ˣ)
    (a : (ZMod p)ˣ →* (ZMod W)ˣ) (ν : Char Q) (h : left.comp a = 1) :
    restrictChar a (pull left ν) = 1 := by
  apply DFunLike.ext
  intro z
  change ν (Additive.ofMul ((left.comp a) z.toMul)) = 1
  rw [h]
  exact ν.map_zero_eq_one

theorem split_eval {W P Q : ℕ} (left : (ZMod W)ˣ →* (ZMod Q)ˣ)
    (right : (ZMod P)ˣ →* (ZMod Q)ˣ) (ν : Char Q) (x : (ZMod W)ˣ) (y : (ZMod P)ˣ) :
    ν (Additive.ofMul (left x * right y)) =
      pull left ν (Additive.ofMul x) * pull right ν (Additive.ofMul y) :=
  ν.map_add_eq_mul (Additive.ofMul (left x)) (Additive.ofMul (right y))

end BPSW.MasterRestriction
end

/- Adapted from BPSW.MasterRecord in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterRecord

open NegFifteenClass LocalPrescription MasterRestriction MasterSupport MasterEnergy
open MasterShortage MasterThinning

set_option maxHeartbeats 440000 in
abbrev Ch := NegFifteenClass.Char

set_option maxHeartbeats 440000 in
structure Word (W d P : ℕ) (R : ℕ → ℕ) where
  high : Finset ℕ
  full : Finset ℕ
  tag : ℕ
  main : Ch W
  common : Ch d × Ch P
  extra : Ch (R tag)

variable {W d P : ℕ} {R : ℕ → ℕ}

set_option maxHeartbeats 440000 in
noncomputable def readLast {m : ℕ} (x : (ZMod m)ˣ) : Ch m →* ℂ where
  toFun χ := χ (Additive.ofMul x)
  map_one' := rfl
  map_mul' _ _ := rfl

set_option maxHeartbeats 440000 in
def valid (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ) (t : ℕ) (e : ℝ)
    (w : Word W d P R) : Prop :=
  (∀ p ∈ w.high, t ≤ orderOf (restrictChar (α p) w.main)) ∧
  (∀ p ∉ w.full, restrictChar (α p) w.main = 1) ∧
  (∑ j ∈ F, ‖w.main (Additive.ofMul (b j)) *
    (readPair u v j w.common * readLast (r w.tag j) w.extra) - 1‖) ≤ e

set_option maxHeartbeats 440000 in
def tags (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ) (t : ℕ) (e : ℝ)
    (X : Finset ℕ) (D l : ℕ) (selected : Finset ℕ) (a : ℕ) : Prop :=
  ∃ w : Word W d P R, MasterSupport.Eligible Word.high Word.full Word.tag
    (valid F b u v r α t e) X D l a w ∧ w.high ⊆ selected

variable {Ω : Type*} [NeZero W]

set_option maxHeartbeats 440000 in
theorem scarce_records (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    {B D m h s t A : ℕ} {e : ℝ} (hR : 0 < A) (hF : ∀ a, Fintype.card (Ch (R a)) ≤ A)
    (hB : 0 < B) (hD : D ≤ B)
    (hbin : (∑ j ∈ Finset.range (D + 1), B.choose j) < m)
    (hsmall : 4 * (t : ℝ) * (((h*s : ℕ) : ℝ) * e) ≤ Fintype.card ↥F)
    (M : Finset ℕ) (Ω₀ : Finset Ω) (T : Finset ℕ)
    (selected : Ω → Finset ℕ) (p : ℕ → ℝ) (w : Ω → ℝ)
    {l N k : ℕ} {ρ q₀ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hq : 0 ≤ q₀)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) (hw : DominatedThinning M Ω₀ selected p w)
    (hLower : (T.card : ℝ) * ρ ^ l * ((N - 1 : ℕ) : ℝ) <
      ((∑ ω ∈ Ω₀, w ω) - ((h*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ)) * q₀)
    (hNeed : B ^ h * m ≤ (B - D) ^ h * N)
    (hscarce : (Fintype.card (Ch d × Ch P) * A ^ s) *
      (Finset.univ.filter fun ψ : Ch W =>
        (Fintype.card ↥F : ℝ) ≤ 2 * ‖characterSum (fun j : ↥F => b j) ψ‖).card < t ^ (h * s)) :
    ∃ ω ∈ Ω₀, ∃ X : Finset ℕ, X.card < h*s ∧ (X ∩ selected ω).card ≤ k ∧
      ((T.filter (tags F b u v r α t e X D l (selected ω))).card : ℝ) < q₀ := by
  have hi : (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat :=
    Subsingleton.elim (α := DecidableEq ℕ) _ _
  rw [← hi]
  unfold tags
  refine exists_shortage (G := (ZMod W)ˣ) (ι := ↥F) (α := Word W d P R)
    (F := fun a => Ch (R a)) (H := Ch d × Ch P) (K := fun p => Ch p)
    (fun j => b j) Word.high Word.full Word.tag (valid F b u v r α t e)
    Word.main (fun _ => 1) (fun j => readPair u v j)
    (fun j a => readLast (r a j)) Word.common Word.extra (fun p => restrictChar (α p))
    hR hF hB hD hbin (fun _ hx => hx.1) (fun _ hx => hx.2.1)
    (fun _ _ => norm_one) ?_ ?_ hsmall M Ω₀ T selected p w hρ hρ1 hq hp hw
    hLower hNeed hscarce
  · intro x _ j
    change ‖x.common.1 (Additive.ofMul (u j)) * x.common.2 (Additive.ofMul (v j)) *
      x.extra (Additive.ofMul (r x.tag j))‖ = 1
    rw [norm_mul, norm_mul, x.common.1.norm_apply, x.common.2.norm_apply, x.extra.norm_apply,
      one_mul, one_mul]
  · intro x hx
    simp only [one_mul]
    change (∑ j ∈ F.attach, ‖x.main (Additive.ofMul (b j)) *
        (readPair u v j x.common * readLast (r x.tag j) x.extra) - 1‖) ≤ e
    rw [Finset.sum_attach F (fun j => ‖x.main (Additive.ofMul (b j)) *
        (readPair u v j x.common * readLast (r x.tag j) x.extra) - 1‖)]
    exact hx.2.2

end BPSW.MasterRecord
end

/- Adapted from BPSW.OldOddPower in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.OldOddPower

open OldPowerImage OldProjection

theorem exists_odd_power_of_exponent {U : Type*} [CommGroup U] [Finite U] {L : ℕ}
    (hL : 2 ^ (Monoid.exponent U).factorization 2 ∣ L) :
    ∀ x : U, ∃ n : ℕ, Odd n ∧ (x ^ L) ^ n = 1 := by
  intro x
  let n := ordCompl[2] (Monoid.exponent U)
  have hn : Odd n :=
    Nat.not_even_iff_odd.mp fun hEven =>
      Nat.not_dvd_ordCompl Nat.prime_two Monoid.exponent_ne_zero_of_finite
        (even_iff_two_dvd.mp hEven)
  have hDvd : Monoid.exponent U ∣ L * n := by
    calc
      Monoid.exponent U = 2 ^ (Monoid.exponent U).factorization 2 * n :=
        (Nat.ordProj_mul_ordCompl_eq_self _ 2).symm
      _ ∣ L * n := mul_dvd_mul hL dvd_rfl
  refine ⟨n, hn, ?_⟩
  rw [← pow_mul]
  exact orderOf_dvd_iff_pow_eq_one.mp ((Monoid.order_dvd_exponent x).trans hDvd)

theorem exists_odd_power_oldGroup {A U : Type*} [CommGroup A] [CommGroup U]
    (K : Subgroup U) (E : ℕ) {L : ℕ}
    (hA : ∀ a : A, ∃ m : ℕ, Odd m ∧ (a ^ L) ^ m = 1)
    (hU : ∀ u : U, ∃ n : ℕ, Odd n ∧ (u ^ L) ^ n = 1) :
    ∀ g : oldGroup A K E, ∃ n : ℕ, Odd n ∧ (g ^ L) ^ n = 1 := by
  rintro ⟨a, y⟩
  let f := QuotientGroup.mk' (powerImage K E)
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (powerImage K E) y
  obtain ⟨m, hm, ha⟩ := hA a
  obtain ⟨n, hn, hu⟩ := hU u
  refine ⟨m * n, hm.mul hn, ?_⟩
  apply Prod.ext
  · change (a ^ L) ^ (m * n) = 1
    rw [pow_mul, ha, one_pow]
  · change (f u ^ L) ^ (m * n) = 1
    rw [← map_pow, ← map_pow, Nat.mul_comm m n, pow_mul, hu, one_pow, map_one]

open NegFifteenClass NegFifteenProduct NegFifteenFullNeighbours

theorem class_or_mixed_of_exponents {d Q : ℕ} [NeZero d] [NeZero Q]
    (B : Finset ℕ) (t : ℕ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ) (K : Subgroup (ZMod Q)ˣ)
    (hu : ∀ i ∈ B, (u i : ZMod d) = i) (hv : ∀ i ∈ B, (v i : ZMod Q) = i)
    (hB : ∀ i ∈ B, i.Prime ∧ 13 < i ∧ Residues i)
    (hOld : ∀ i ∈ B, OldConditions i t d Q)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (ht : Residues t) (ht2 : t ^ 2 ≡ 1 [MOD d])
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ)
    {q : ℝ} (heq : q = 1 - (1 - p) ^ L) (hq : 0 < q) (hq1 : q < 1)
    (E M : ℕ) (hm : ∀ j : ℕ, 0 < j → j ≤ M → j ∣ E) (hL : E ∣ L)
    (hPaid : 2 ^ (Monoid.exponent (ZMod d)ˣ).factorization 2 ∣ L)
    (hLabel : 2 ^ (Monoid.exponent (ZMod Q)ˣ).factorization 2 ∣ L)
    (e : ℝ) (hpure : pure B u v K ((E : ℝ) ^ 2 * e)) :
    ∃ (g : oldGroup (ZMod d)ˣ K E) (t₀ : ℕ),
      Odd (orderOf (g ^ L)) ∧
      (∃ J ⊆ B, (∏ i ∈ J, labels K E u v i) = g) ∧
      2 ^ t₀ ≤ Fintype.card (oldGroup (ZMod d)ˣ K E) ∧
      ∀ (a R : ℕ) [NeZero R] (r : ℕ → (ZMod R)ˣ),
        (∀ i ∈ B, (r i : ZMod R) = i) → Eligible B t a R K E (g ^ L) →
        Gap B p q e L t₀ E R K d →
        (∃ A ⊆ B, ProductWitness A {a} t d Q) ∨ mixed B u v r e M := by
  have hPaidOdd := exists_odd_power_of_exponent hPaid
  obtain ⟨g, t₀, hg, ht₀, hTrial⟩ :=
    class_or_mixed B t u v K hu hv hB hOld hd ht ht2 p hp hp1 L heq hq hq1 E M hm hL
      hPaidOdd e hpure
  obtain ⟨n, hn, hPow⟩ :=
    exists_odd_power_oldGroup K E hPaidOdd (exists_odd_power_of_exponent hLabel) g
  exact ⟨g, t₀, hn.of_dvd_nat (orderOf_dvd_of_pow_eq_one hPow), hg, ht₀, hTrial⟩

end BPSW.OldOddPower
end

/- Adapted from BPSW.NegFifteenSupport in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.NegFifteenSupport

open NegFifteenClass NegFifteenProduct NegFifteenFullNeighbours OldOddPower
open LocalImage LocalPrescription OldPowerImage OldProjection

variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, CommGroup (G i)] {d Q : ℕ}

set_option maxHeartbeats 420000 in
noncomputable def mass (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ) (ν : NegFifteenClass.Char Q) : ℕ :=
  ∏ i, orderOf (localChar ρ i ν)

set_option maxHeartbeats 420000 in
def pureLarge (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ) (b : ℝ) (H : ℕ) : Prop :=
  ∃ (ψ : NegFifteenClass.Char d) (ν : NegFifteenClass.Char Q),
    (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j))‖ ^ 2)
      ≤ b ∧ H < mass ρ ν

set_option maxHeartbeats 420000 in
def supported (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    {R : ℕ} (r : ℕ → (ZMod R)ˣ) (b : ℝ) (H : ℕ) : Prop :=
  ∃ (ψ : NegFifteenClass.Char d) (ν : NegFifteenClass.Char Q) (χ : NegFifteenClass.Char R),
    (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j)) *
       χ (Additive.ofMul (r j))‖ ^ 2) ≤ b ∧ H < mass ρ ν

variable [∀ i, Fintype (G i)] [∀ i, IsCyclic (G i)] [NeZero d] [NeZero Q]

set_option maxHeartbeats 420000 in
def primeLists (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B T : Finset ℕ) (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (R : ℕ → ℕ) [∀ a, NeZero (R a)] (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (t E L W total : ℕ) (p q e : ℝ) : Prop :=
  ∀ (m : ι → ℕ), (∀ i, 0 < m i) → (∏ i, m i) ≤ W^2 →
    let K := localImage ρ m
    (powerImage K E).index ≤ W^2 * Nat.card {z : (ZMod Q)ˣ // z ^ E = 1} →
    ∀ (g : oldGroup (ZMod d)ˣ K E) (t₀ : ℕ),
      Odd (orderOf (g ^ L)) → (∃ J ⊆ B, (∏ i ∈ J, labels K E u v i) = g) →
      2 ^ t₀ ≤ Fintype.card (oldGroup (ZMod d)ˣ K E) →
      ∃ U ⊆ T, total ≤ U.card ∧ ∀ a ∈ U,
        (∀ i ∈ B, (r a i : ZMod (R a)) = i) ∧ Eligible B t a (R a) K E (g ^ L) ∧
        Gap B p q e L t₀ E (R a) K d

set_option maxHeartbeats 420000 in
theorem witness_or_support (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B T : Finset ℕ) (t : ℕ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ)
    (R : ℕ → ℕ) [∀ a, NeZero (R a)] (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (hu : ∀ i ∈ B, (u i : ZMod d) = i) (hv : ∀ i ∈ B, (v i : ZMod Q) = i)
    (hB : ∀ i ∈ B, i.Prime ∧ 13 < i ∧ Residues i)
    (hOld : ∀ i ∈ B, OldConditions i t d Q)
    (hd : 8 * 3 * 5 * 7 * 11 * 13 ∣ d) (ht : Residues t) (ht2 : t ^ 2 ≡ 1 [MOD d])
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ)
    {q : ℝ} (heq : q = 1 - (1-p)^L) (hq : 0 < q) (hq1 : q < 1)
    (E M : ℕ) (hm : ∀ j : ℕ, 0 < j → j ≤ M → j ∣ E) (hL : E ∣ L)
    (hPaid : 2 ^ (Monoid.exponent (ZMod d)ˣ).factorization 2 ∣ L)
    (hLabel : 2 ^ (Monoid.exponent (ZMod Q)ˣ).factorization 2 ∣ L)
    (e b : ℝ) (he : 0 ≤ e) (heb : e ≤ b) (N W H n z : ℕ)
    (hN : (∏ i, Nat.card (AddChar (Additive (G i)) ℂ)) ≤ 2 ^ N)
    (hscale : (N : ℝ)^2 * ((E : ℝ)^2 * e) ≤ b)
    (hn : n ≤ T.card)
    (hgap : ∀ (ψ : NegFifteenClass.Char d) (ν : NegFifteenClass.Char Q),
      (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j))‖ ^ 2)
        ≤ b → mass ρ ν ≤ W ∨ H < mass ρ ν)
    (htest : ¬ pureLarge ρ B u v b H →
      ∃ Z : Finset ℕ, Z.card ≤ z ∧ ∀ a ∈ T, a ∉ Z →
        ∀ (ψ : NegFifteenClass.Char d) (ν : NegFifteenClass.Char Q)
          (χ : NegFifteenClass.Char (R a)),
        (∑ j ∈ B, ‖1 - ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j)) *
          χ (Additive.ofMul (r a j))‖ ^ 2) < e → M < orderOf χ → H < mass ρ ν)
    (hsieve : primeLists ρ B T u v R r t E L W (n+z) p q e) :
    (∃ a ∈ T, ∃ A ⊆ B, ProductWitness A {a} t d Q) ∨
      ∃ U ⊆ T, n ≤ U.card ∧ ∀ a ∈ U, supported ρ B u v (r a) b H := by
  by_cases hpure : pureLarge ρ B u v b H
  · obtain ⟨ψ, ν, hnear, hbig⟩ := hpure
    refine Or.inr ⟨T, Finset.Subset.rfl, hn, fun a _ => ⟨ψ, ν, 1, ?_, hbig⟩⟩
    simpa only [AddChar.one_apply, mul_one] using hnear
  obtain ⟨Z, hz, hmix⟩ := htest hpure
  obtain ⟨m, hmpos, hprod, hpureK, hindex⟩ :=
    prescribe ρ B u v _ (mul_nonneg (sq_nonneg (E : ℝ)) he) N W E hN (by
      intro ψ ν hψ
      have hh := hψ.trans hscale
      exact (hgap ψ ν hh).resolve_right (fun h => hpure ⟨ψ, ν, hh, h⟩))
  obtain ⟨g, t₀, hodd, hrep, hloss, htrial⟩ :=
    class_or_mixed_of_exponents B t u v (localImage ρ m) hu hv hB hOld hd ht ht2
      p hp hp1 L heq hq hq1 E M hm hL hPaid hLabel e hpureK
  obtain ⟨U, hU, hsize, hall⟩ := hsieve m hmpos hprod hindex g t₀ hodd hrep hloss
  refine or_iff_not_imp_left.mpr fun hno => ⟨U \ Z, (Finset.sdiff_subset.trans hU), ?_, ?_⟩
  · have hh := Finset.le_card_sdiff Z U
    omega
  · intro a ha
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hr, hel, hnum⟩ := hall a hin
    rcases htrial a (R a) (r a) hr hel hnum with hw | ⟨ψ, ν, χ, hnear, ho⟩
    · exact (hno ⟨a, hU hin, hw⟩).elim
    · exact ⟨ψ, ν, χ, hnear.le.trans heb, hmix a (hU hin) hout ψ ν χ hnear ho⟩

end BPSW.NegFifteenSupport
end

/- Adapted from BPSW.NegFifteenPositions in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.NegFifteenPositions

open NegFifteenSupport LocalPrescription
variable {ι : Type}

theorem many_positions (I : Finset ι) (f : ι → ℕ) {x d l : ℕ}
    (hx : 0 < x) (hd : 0 < d) (hf : ∀ i ∈ I, f i ≤ x)
    (hbig : d ^ I.card * x ^ (l - 1) < ∏ i ∈ I, f i) :
    l ≤ (I.filter fun i => d ≤ f i).card := by
  by_contra! h
  apply hbig.not_ge
  calc
    _ ≤ ∏ i ∈ I, d * (if d ≤ f i then x else 1) := by
      refine Finset.prod_le_prod' fun i hi => ?_
      split
      · exact (hf i hi).trans (Nat.le_mul_of_pos_left _ hd)
      · rw [mul_one]; omega
    _ = d ^ I.card * x ^ (I.filter fun i => d ≤ f i).card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_filter, Finset.prod_const]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by omega))

theorem restrict_error (B F : Finset ℕ) (hF : F ⊆ B) (w : ℕ → ℂ) {b e : ℝ}
    (he : 0 ≤ e) (hscale : (F.card : ℝ) * b ≤ e^2)
    (h : (∑ j ∈ B, ‖1 - w j‖^2) ≤ b) :
    (∑ j ∈ F, ‖w j - 1‖) ≤ e := by
  have hsub : (∑ j ∈ F, ‖1 - w j‖^2) ≤ b :=
    (Finset.sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ => sq_nonneg _)).trans h
  have hs : (∑ j ∈ F, ‖w j - 1‖)^2 ≤ e^2 := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg F.card)).trans hscale)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, norm_sub_rev (1 : ℂ)]
      using Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ)) (fun j => ‖1 - w j‖)
  exact le_of_sq_le_sq hs he

variable [Fintype ι] {G : ι → Type} [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)] {d Q R : ℕ}

theorem prefix_positions (ρ : (∀ i, G i) ≃* (ZMod Q)ˣ)
    (B F : Finset ℕ) (hF : F ⊆ B) (P : Finset ι)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod Q)ˣ) (r : ℕ → (ZMod R)ˣ)
    {b e : ℝ} {x t l H : ℕ} (he : 0 ≤ e) (hscale : (F.card : ℝ) * b ≤ e^2)
    (hx : 0 < x) (ht : 0 < t)
    (hcard : ∀ i, Nat.card (G i) ≤ x)
    (hH : t ^ Fintype.card ι * x ^ (l + P.card - 1) ≤ H)
    (hs : supported ρ B u v r b H) :
    ∃ (ψ : NegFifteenClass.Char d) (ν : NegFifteenClass.Char Q) (χ : NegFifteenClass.Char R),
      (∑ j ∈ F, ‖ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j)) *
        χ (Additive.ofMul (r j)) - 1‖) ≤ e ∧
      l ≤ ((Finset.univ.filter fun i => t ≤ orderOf (localChar ρ i ν)) \ P).card := by
  obtain ⟨ψ, ν, χ, hnear, hbig⟩ := hs
  refine ⟨ψ, ν, χ, restrict_error B F hF (fun j =>
    ψ (Additive.ofMul (u j)) * ν (Additive.ofMul (v j)) *
      χ (Additive.ofMul (r j))) he hscale hnear, ?_⟩
  let f := fun i => orderOf (localChar ρ i ν)
  have hf (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) : f i ≤ x := by
    exact (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard (localChar ρ i ν))).trans (by
      rw [Nat.card_eq_fintype_card, AddChar.card_eq, Fintype.card_congr (Additive.ofMul : G i ≃ Additive (G i)).symm,
        ← Nat.card_eq_fintype_card]
      exact hcard i)
  have h := many_positions Finset.univ f (l := l + P.card) hx ht hf
    (by rw [Finset.card_univ]; exact hH.trans_lt hbig)
  exact (Nat.le_sub_of_add_le h).trans (Finset.le_card_sdiff P _)

end BPSW.NegFifteenPositions
end

/- Adapted from BPSW.MasterTag in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterTag

open MasterRestriction MasterRecord NegFifteenPositions NegFifteenSupport
open OldQuotient LocalPrescription

variable {W d P Q : ℕ} {R : ℕ → ℕ} {ι : Type} [Fintype ι]

set_option maxHeartbeats 440000 in
structure Placement (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (v : ℕ → (ZMod P)ˣ) (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    (j : ι → ℕ) (ρ : (∀ i, (ZMod (j i))ˣ) ≃* (ZMod Q)ˣ)
    (y : ℕ → (ZMod Q)ˣ) (X sel : Finset ℕ) (D : ℕ) (I : Finset ι) where
  left : (ZMod W)ˣ →* (ZMod Q)ˣ
  right : (ZMod P)ˣ →* (ZMod Q)ˣ
  full : Finset ℕ
  inj : Function.Injective j
  size : full.card ≤ D
  sub : full ⊆ sel
  avoid : ∀ p ∈ X, p ∉ full
  keep : ∀ i ∉ I, j i ∈ full
  axis_eq : ∀ i ∉ I, left.comp (α (j i)) = axis ρ i
  off : ∀ p ∉ full, left.comp (α p) = 1
  points : ∀ k ∈ F, y k = left (b k) * right (v k)

set_option maxHeartbeats 440000 in
theorem tag_of_support (F : Finset ℕ) (b : ℕ → (ZMod W)ˣ)
    (u : ℕ → (ZMod d)ˣ) (v : ℕ → (ZMod P)ˣ)
    (r : ∀ a, ℕ → (ZMod (R a))ˣ)
    (α : ∀ p : ℕ, (ZMod p)ˣ →* (ZMod W)ˣ)
    (j : ι → ℕ) (ρ : (∀ i, (ZMod (j i))ˣ) ≃* (ZMod Q)ˣ)
    (y : ℕ → (ZMod Q)ˣ) (X sel : Finset ℕ) (D : ℕ) (I : Finset ι)
    [∀ i, NeZero (j i)]
    (pl : Placement F b v α j ρ y X sel D I)
    (B : Finset ℕ) (hF : F ⊆ B)
    {δ e : ℝ} {x t l H a : ℕ} (he : 0 ≤ e) (hscale : (F.card : ℝ) * δ ≤ e^2)
    (hx : 0 < x) (ht : 0 < t)
    (hcard : ∀ i, Nat.card (ZMod (j i))ˣ ≤ x)
    (hH : t ^ Fintype.card ι * x ^ (l + I.card - 1) ≤ H)
    (hs : supported ρ B u y (r a) δ H) :
    tags F b u v r α t e X D l sel a := by
  obtain ⟨ψ, ν, χ, hnear, hbig⟩ :=
    prefix_positions ρ B F hF I u y (r a) he hscale hx ht hcard hH hs
  let S := (Finset.univ.filter fun i => t ≤ orderOf (localChar ρ i ν)) \ I
  let w : Word W d P R := ⟨S.image j, pl.full, a, pull pl.left ν, (ψ, pull pl.right ν), χ⟩
  have hsub : w.high ⊆ pl.full := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact pl.keep i (Finset.mem_sdiff.mp hi).2
  have hsize : l ≤ w.high.card := by
    change l ≤ (S.image j).card
    rw [Finset.card_image_of_injective S pl.inj]
    exact hbig
  refine ⟨w, ⟨⟨?_, ?_, ?_⟩, rfl, hsub, pl.size, pl.avoid, hsize⟩, hsub.trans pl.sub⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hh, hn⟩ := Finset.mem_sdiff.mp hi
    change t ≤ orderOf (restrictChar (α (j i)) (pull pl.left ν))
    rw [restrict_eq j ρ pl.left α ν i (pl.axis_eq i hn)]
    exact (Finset.mem_filter.mp hh).2
  · intro p hp
    exact restrict_one pl.left (α p) ν (pl.off p hp)
  · refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hnear
    intro k hk
    change ‖pull pl.left ν (Additive.ofMul (b k)) *
      (ψ (Additive.ofMul (u k)) * pull pl.right ν (Additive.ofMul (v k)) *
        χ (Additive.ofMul (r a k))) - 1‖ = _
    rw [pl.points k hk, split_eval]
    congr 2
    ac_rfl

end BPSW.MasterTag
end

/- Adapted from BPSW.MasterCrt in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterCrt

open LocalPrescription MasterTag

abbrev modulus (S : Finset ℕ) := ∏ p ∈ S, p
abbrev Factors (S : Finset ℕ) := ∀ p : ↥S, (ZMod p.val)ˣ
abbrev Primes (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p
variable {S : Finset ℕ}

private noncomputable def ringSplit (h : Primes S) :
    ZMod (modulus S) ≃+* ∀ p : ↥S, ZMod p.val := by
  let f := fun p : ↥S => p.val
  have he : modulus S = ∏ p : ↥S, f p := (Finset.prod_attach S id).symm
  have hc : Pairwise fun i j => (f i).Coprime (f j) := by
    intro i j hij
    exact (Nat.coprime_primes (h _ i.property) (h _ j.property)).mpr
      (fun heq => hij (Subtype.ext heq))
  exact (ZMod.ringEquivCongr he).trans (ZMod.prodEquivPi f hc)

noncomputable def split (h : Primes S) :
    (ZMod (modulus S))ˣ ≃* Factors S :=
  (Units.mapEquiv (ringSplit h).toMulEquiv).trans MulEquiv.piUnits

theorem split_nat (h : Primes S) (x : (ZMod (modulus S))ˣ) (n : ℕ)
    (hx : (x : ZMod (modulus S)) = n) (p : ↥S) :
    (split h x p : ZMod p.val) = n := by
  change ringSplit h (x : ZMod (modulus S)) p = _
  rw [hx, map_natCast]
  rfl

noncomputable def includeAt (h : Primes S) (p : ℕ) :
    (ZMod p)ˣ →* (ZMod (modulus S))ˣ :=
  if hp : p ∈ S then axis (split h).symm ⟨p, hp⟩ else 1

theorem same (h : Primes S) (p : ↥S) (x : (ZMod p.val)ˣ) :
    split h (includeAt h p.val x) p = x := by
  simp [includeAt, p.property, axis]

theorem other (h : Primes S) (p : ℕ) (x : (ZMod p)ˣ) (q : ↥S)
    (hne : q.val ≠ p) :
    split h (includeAt h p x) q = 1 := by
  by_cases hp : p ∈ S
  · have hh : q ≠ (⟨p, hp⟩ : ↥S) := fun he => hne (congrArg Subtype.val he)
    simp [includeAt, hp, axis, hh]
  · simp [includeAt, hp]

end BPSW.MasterCrt
end

/- Adapted from BPSW.ShortJoin in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.MasterCrt

namespace BPSW.ShortJoin

set_option maxHeartbeats 420000 in
abbrev Family := Finset (Finset ℕ)

set_option maxHeartbeats 420000 in
def inside (A : Family) (S : Finset ℕ) := ∀ U ∈ A, U ⊆ S
set_option maxHeartbeats 420000 in
def level (A : Family) (M : ℕ) := ∀ U ∈ A, modulus U ≤ M
set_option maxHeartbeats 420000 in
def pair (x : Finset ℕ × Finset ℕ) := x.1 ∪ x.2
set_option maxHeartbeats 420000 in
def join (A B : Family) := (A ×ˢ B).image pair
set_option maxHeartbeats 420000 in
noncomputable def eval (A : Family) (g : ℕ → ℝ) := ∑ U ∈ A, ∏ i ∈ U, -g i

variable {S T : Finset ℕ} {A B C D : Family} {M N : ℕ}

set_option maxHeartbeats 420000 in
theorem maps (ha : inside A S) (hb : inside B T) : inside (join A B) (S ∪ T) := by
  intro u hu
  obtain ⟨⟨x,y⟩,h,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
  exact Finset.union_subset_union (ha x hx) (hb y hy)

set_option maxHeartbeats 420000 in
private theorem recover (h : Disjoint S T) {x y : Finset ℕ} (hx : x ⊆ S) (hy : y ⊆ T) :
    (x ∪ y) ∩ S = x := by
  ext i
  simp only [Finset.mem_inter,Finset.mem_union]
  exact ⟨fun ⟨hh,hi⟩ => hh.resolve_right (fun hj => Finset.disjoint_left.mp h hi (hy hj)),
    fun hi => ⟨Or.inl hi,hx hi⟩⟩

set_option maxHeartbeats 420000 in
private theorem unique (h : Disjoint S T) {x y u v : Finset ℕ}
    (hx : x ⊆ S) (hy : y ⊆ T) (hu : u ⊆ S) (hv : v ⊆ T) (he : x ∪ y = u ∪ v) :
    x = u ∧ y = v := by
  constructor
  · rw [← recover h hx hy,he,recover h hu hv]
  · rw [← recover h.symm hy hx,Finset.union_comm y x,he,Finset.union_comm u v,
      recover h.symm hv hu]

set_option maxHeartbeats 420000 in
theorem disjoint (h : Disjoint S T)
    (ha : inside A S) (hb : inside B T) (hc : inside C S) (hd : inside D T)
    (he : Disjoint A C ∨ Disjoint B D) : Disjoint (join A B) (join C D) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨⟨u,v⟩,huv,hh⟩ := Finset.mem_image.mp hj
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
  obtain ⟨rfl,rfl⟩ := unique h (hc u hu) (hd v hv) (ha x hx) (hb y hy) hh
  exact he.elim (fun e => Finset.disjoint_left.mp e hx hu)
    (fun e => Finset.disjoint_left.mp e hy hv)

set_option maxHeartbeats 420000 in
theorem bound (h : Disjoint S T) (ha : inside A S) (hb : inside B T)
    (hu : level A M) (hv : level B N) : level (join A B) (M*N) := by
  intro i hi
  obtain ⟨⟨x,y⟩,hh,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hh
  have hd := h.mono (ha x hx) (hb y hy)
  change modulus (x ∪ y) ≤ _
  rw [modulus,Finset.prod_union hd]
  exact Nat.mul_le_mul (hu x hx) (hv y hy)

set_option maxHeartbeats 420000 in
theorem product (h : Disjoint S T) (ha : inside A S) (hb : inside B T) (g : ℕ → ℝ) :
    eval (join A B) g = eval A g * eval B g := by
  have hi : Set.InjOn pair ↑(A ×ˢ B) := by
    rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv hh
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
    obtain ⟨rfl,rfl⟩ := unique h (ha x hx) (hb y hy) (ha u hu) (hb v hv) hh
    rfl
  unfold eval join
  rw [Finset.sum_image hi, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy => Finset.prod_union (h.mono (ha x hx) (hb y hy))

set_option maxHeartbeats 420000 in
theorem add (h : Disjoint A B) (g : ℕ → ℝ) :
    eval (A ∪ B) g = eval A g + eval B g := Finset.sum_union h

end BPSW.ShortJoin
end

/- Adapted from BPSW.ShortPair in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open BPSW.ShortJoin

namespace BPSW.ShortPair

set_option maxHeartbeats 450000 in
structure Pack (S : Finset ℕ) (M z : ℕ) where
  U : Family
  B : Family
  iu : inside U S
  ib : inside B S
  dis : Disjoint U B
  lu : level U M
  lb : level B (M*z)

variable {S T : Finset ℕ} {M N z : ℕ} (a : Pack S M z) (b : Pack T N z)

set_option maxHeartbeats 450000 in
def lower := a.U ∪ a.B

set_option maxHeartbeats 450000 in
theorem lower_level (hz : 1 ≤ z) : level (lower a) (M*z) := by
  intro u hu
  rcases Finset.mem_union.mp hu with h | h
  · exact (a.lu u h).trans (Nat.le_mul_of_pos_right _ hz)
  · exact a.lb u h

set_option maxHeartbeats 450000 in
def merge (h : Disjoint S T) : Pack (S ∪ T) (M*N) z where
  U := join a.U b.U
  B := join a.B b.U ∪ join a.U b.B
  iu := maps a.iu b.iu
  ib := by
    intro u hu
    exact (Finset.mem_union.mp hu).elim (maps a.ib b.iu u) (maps a.iu b.ib u)
  dis := Finset.disjoint_union_right.mpr
    ⟨ShortJoin.disjoint h a.iu b.iu a.ib b.iu (.inl a.dis),
     ShortJoin.disjoint h a.iu b.iu a.iu b.ib (.inr b.dis)⟩
  lu := bound h a.iu b.iu a.lu b.lu
  lb := by
    intro u hu
    rcases Finset.mem_union.mp hu with h' | h'
    · simpa only [mul_right_comm M z N] using bound h a.ib b.iu a.lb b.lu u h'
    · simpa only [mul_assoc] using bound h a.iu b.ib a.lu b.lb u h'

set_option maxHeartbeats 450000 in
noncomputable def model (S : Finset ℕ) (g : ℕ → ℝ) := ∏ i ∈ S, (1-g i)

set_option maxHeartbeats 450000 in
structure Sandwich (a : Pack S M z) (g : ℕ → ℝ) : Prop where
  pos : 0 ≤ model S g
  hi : model S g ≤ eval a.U g
  lo : eval a.U g - model S g ≤ -eval a.B g

set_option maxHeartbeats 450000 in
def Error (a : Pack S M z) (g : ℕ → ℝ) (e : ℝ) :=
  -eval a.B g ≤ e * eval a.U g

variable {g : ℕ → ℝ} {e f : ℝ}

set_option maxHeartbeats 450000 in
theorem values (h : Disjoint S T) (g : ℕ → ℝ) :
    eval (merge a b h).U g = eval a.U g * eval b.U g ∧
    eval (merge a b h).B g = eval a.B g * eval b.U g + eval a.U g * eval b.B g := by
  refine ⟨product h a.iu b.iu g,?_⟩
  change eval (join a.B b.U ∪ join a.U b.B) g = _
  rw [ShortJoin.add (ShortJoin.disjoint h a.ib b.iu a.iu b.ib (.inl a.dis.symm)),
    product h a.ib b.iu, product h a.iu b.ib]

set_option maxHeartbeats 450000 in
theorem combine (h : Disjoint S T) (ha : Sandwich a g) (hb : Sandwich b g) :
    Sandwich (merge a b h) g := by
  have he : model (S ∪ T) g = model S g * model T g := Finset.prod_union h
  obtain ⟨hu,hv⟩ := values a b h g
  have hA := ha.pos.trans ha.hi
  have hB := hb.pos.trans hb.hi
  refine ⟨he.symm ▸ mul_nonneg ha.pos hb.pos,?_,?_⟩
  · rw [he,hu]
    exact mul_le_mul ha.hi hb.hi hb.pos hA
  · rw [he,hu,hv]
    have h1 := mul_le_mul_of_nonneg_right ha.lo hB
    have h2 := mul_le_mul_of_nonneg_left hb.lo hA
    have h3 := mul_nonneg (sub_nonneg.mpr ha.hi) (sub_nonneg.mpr hb.hi)
    linarith only [h1,h2,h3]

set_option maxHeartbeats 450000 in
theorem errors (h : Disjoint S T) (ha : Sandwich a g) (hb : Sandwich b g)
    (hu : Error a g e) (hv : Error b g f) : Error (merge a b h) g (e+f) := by
  obtain ⟨hU,hB⟩ := values a b h g
  unfold Error at *
  rw [hU,hB]
  linarith only [mul_le_mul_of_nonneg_right hu (hb.pos.trans hb.hi),
    mul_le_mul_of_nonneg_left hv (ha.pos.trans ha.hi)]

set_option maxHeartbeats 450000 in
theorem controls (ha : Sandwich a g) (hu : Error a g e) (he : e < 1) :
    (1-e) * model S g ≤ eval (lower a) g ∧ eval (lower a) g ≤ model S g ∧
    model S g ≤ eval a.U g ∧ eval a.U g ≤ model S g / (1-e) := by
  rw [lower,ShortJoin.add a.dis]
  unfold Error at hu
  refine ⟨?_,by linarith only [ha.lo],ha.hi,(le_div_iff₀ (sub_pos.mpr he)).mpr ?_⟩
  · linarith only [hu,mul_le_mul_of_nonneg_left ha.hi (sub_nonneg.mpr he.le)]
  · linarith only [hu,ha.lo]

end BPSW.ShortPair
end

/- Adapted from BPSW.ShortTail in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Real BPSW.ShortBlock BPSW.ShortPair

namespace BPSW.ShortTail

variable {S : Finset ℕ} {g : ℕ → ℝ}

set_option maxHeartbeats 480000 in
theorem coefficient (r : ℕ) (hg : ∀ i ∈ S, 0 ≤ g i) :
    4^(r+1) * extra S g r ≤ ∏ i ∈ S, (1 + 4*g i) := by
  rw [extra,Finset.mul_sum,Finset.prod_one_add]
  have hsub : S.powersetCard (r+1) ⊆ S.powerset := fun _ h =>
    Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
  · refine le_of_eq (Finset.sum_congr rfl fun s hs => ?_)
    rw [Finset.prod_mul_distrib,Finset.prod_const,(Finset.mem_powersetCard.mp hs).2]
  · intro s hs _
    exact Finset.prod_nonneg fun i hi => mul_nonneg (by norm_num)
      (hg i (Finset.mem_powerset.mp hs hi))

set_option maxHeartbeats 480000 in
theorem single {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1/2) :
    1+4*x ≤ exp (6*x) * (1-x) := by
  rw [show 6*x = 4*x + 2*x by ring,Real.exp_add,mul_assoc]
  have hh : 1 ≤ exp (2*x) * (1-x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*x)) (by linarith))
    nlinarith
  exact le_trans (by linarith only [Real.add_one_le_exp (4*x)] : 1+4*x ≤ exp (4*x))
    (le_mul_of_one_le_right (Real.exp_pos _).le hh)

set_option maxHeartbeats 480000 in
noncomputable def fee (r : ℕ) := exp 216 / 4^r

set_option maxHeartbeats 480000 in
theorem error (r : ℕ) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1/2)
    (hs : (∑ i ∈ S, g i) ≤ 36) :
    extra S g r ≤ fee (r+1) * model S g := by
  rw [fee,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  refine (coefficient r (fun i hi => (hg i hi).1)).trans ?_
  calc
    _ ≤ ∏ i ∈ S, (exp (6*g i) * (1-g i)) :=
      Finset.prod_le_prod₀ (fun i hi => by have h := (hg i hi).1; positivity)
        (fun i hi => single (hg i hi).1 (hg i hi).2)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
        (Finset.prod_nonneg fun i hi => by have h := (hg i hi).2; linarith)

end BPSW.ShortTail
end

/- Adapted from BPSW.ShortLocal in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
open Real BPSW.ShortBlock BPSW.ShortPair BPSW.ShortTail BPSW.ShortJoin BPSW.MasterCrt

namespace BPSW.ShortLocal

variable {S : Finset ℕ} {z r : ℕ} {g : ℕ → ℝ}

set_option maxHeartbeats 500000 in
private theorem cap (hz : 1 ≤ z) (hs : ∀ i ∈ S, i ≤ z)
    {A : Finset ℕ} (ht : A ⊆ S) (hr : A.card ≤ r) : modulus A ≤ z ^ r := by
  calc
    _ ≤ ∏ _i ∈ A, z := Finset.prod_le_prod' fun i hi => hs i (ht hi)
    _ = z^A.card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hz hr

set_option maxHeartbeats 500000 in
def block (hz : 1 ≤ z) (hs : ∀ i ∈ S, i ≤ z) (r : ℕ) : Pack S (z^r) z where
  U := terms S r
  B := S.powersetCard (r+1)
  iu := fun _ h => Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  ib := fun _ h => (Finset.mem_powersetCard.mp h).1
  dis := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    have h := (Finset.mem_filter.mp hi).2
    have hh := (Finset.mem_powersetCard.mp hj).2
    omega
  lu := fun _ h => cap hz hs (Finset.mem_powerset.mp (Finset.mem_filter.mp h).1)
    (Finset.mem_filter.mp h).2
  lb := by
    rw [← pow_succ]
    exact fun _ h => cap hz hs (Finset.mem_powersetCard.mp h).1
      (Finset.mem_powersetCard.mp h).2.le

variable (hz : 1 ≤ z) (hs : ∀ i ∈ S, i ≤ z)

set_option maxHeartbeats 500000 in
theorem tail (hr : Even r) (g : ℕ → ℝ) :
    -eval (block hz hs r).B g = extra S g r := by
  have ho : Odd (r+1) := Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hr)
  change -(∑ W ∈ S.powersetCard (r+1), ∏ i ∈ W, -g i) = _
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hW).2, ho.neg_one_pow,neg_one_mul,neg_neg]

set_option maxHeartbeats 500000 in
theorem sandwich (hr : Even r) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1) :
    Sandwich (block hz hs r) g := by
  have hh := ShortBlock.bounds S g r hg hr
  refine ⟨Finset.prod_nonneg (fun i hi => sub_nonneg.mpr (hg i hi).2),hh.1,?_⟩
  rw [tail hz hs hr,sub_le_iff_le_add,add_comm]
  exact hh.2

set_option maxHeartbeats 500000 in
theorem error (hr : Even r) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1/2)
    (hu : (∑ i ∈ S, g i) ≤ 36) :
    Error (block hz hs r) g (fee (r+1)) := by
  unfold Error
  rw [tail hz hs hr]
  have hb := sandwich hz hs hr (fun i hi => ⟨(hg i hi).1,(hg i hi).2.trans (by norm_num)⟩)
  exact (ShortTail.error r hg hu).trans (mul_le_mul_of_nonneg_left hb.hi (by unfold fee; positivity))

end BPSW.ShortLocal
end

