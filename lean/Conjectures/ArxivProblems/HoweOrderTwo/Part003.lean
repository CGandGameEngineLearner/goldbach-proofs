import Conjectures.ArxivProblems.HoweOrderTwo.Part002
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max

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

/- Adapted from BPSW.SimultaneousNeighbours in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.SimultaneousNeighbours

set_option maxHeartbeats 1500000 in
private theorem product_cast_of_constant {m : ℕ} {S : Finset ℕ} {c : ZMod m}
    (h : ∀ p ∈ S, (p : ZMod m) = c) : ((∏ p ∈ S, p : ℕ) : ZMod m) = c ^ S.card := by
  rw [Nat.cast_prod]
  calc
    (∏ p ∈ S, (p : ZMod m)) = ∏ _p ∈ S, c := Finset.prod_congr rfl h
    _ = _ := by simp

set_option maxHeartbeats 1500000 in
private theorem prime_three_mod_five_character {p : ℕ} (hp40 : p % 40 = 3) :
    jacobiSym 5 p = -1 := by
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  calc
    jacobiSym 5 p = jacobiSym (p : ℤ) 5 :=
      jacobiSym.quadratic_reciprocity_one_mod_four (by decide : (5 : ℕ) % 4 = 1) hpOdd
    _ = -1 := by
      rw [jacobiSym.mod_left, ← Int.natCast_mod, show p % 5 = 3 by omega]
      norm_num

set_option maxHeartbeats 1500000 in
private theorem product_character_five {S : Finset ℕ}
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 40 = 3) :
    jacobiSym 5 (∏ p ∈ S, p) = (-1 : ℤ) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    obtain ⟨hpPrime, hp40⟩ := hPrime p (Finset.mem_insert_self _ _)
    have hTail : ∀ q ∈ S, q.Prime ∧ q % 40 = 3 :=
      fun q hq => hPrime q (Finset.mem_insert_of_mem hq)
    have hTail0 : (∏ q ∈ S, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q hq => (hTail q hq).1.ne_zero)
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp,
      jacobiSym.mul_right' 5 hpPrime.ne_zero hTail0, prime_three_mod_five_character hp40,
      ih hTail, pow_succ, mul_comm]

set_option maxHeartbeats 1500000 in
private theorem product_mod_eight {S : Finset ℕ} (hOdd : Odd S.card)
    (hPrime : ∀ p ∈ S, p % 40 = 3) : (∏ p ∈ S, p) % 8 = 3 := by
  have hCasts (p : ℕ) (hp : p ∈ S) : (p : ZMod 8) = 3 := by
    apply ZMod.val_injective
    change p % 8 = 3
    have := hPrime p hp
    omega
  have hPower : (3 : ZMod 8) ^ S.card = 3 := by
    obtain ⟨k, hk⟩ := hOdd
    rw [hk, pow_add, pow_mul, show (3 : ZMod 8) ^ 2 = 1 by decide, one_pow, one_mul, pow_one]
  exact congrArg ZMod.val ((product_cast_of_constant hCasts).trans hPower)

set_option maxHeartbeats 1500000 in
private theorem prime_two_half_power {p : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 3) :
    (2 : ZMod p) ^ ((p - 1) / 2) = -1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  have hChar : jacobiSym 2 p = -1 := by
    rw [jacobiSym.at_two hpOdd, ZMod.χ₈_nat_eq_if_mod_eight, hp8, Nat.odd_iff.mp hpOdd]
    norm_num
  have hEuler := legendreSym.eq_pow p 2
  rw [jacobiSym.legendreSym.to_jacobiSym, hChar] at hEuler
  rw [show (p - 1) / 2 = p / 2 by omega]
  simpa only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] using hEuler.symm

set_option maxHeartbeats 1500000 in
private theorem prime_first_scalar_stage {p N : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 3) (hN8 : N % 8 = 3) (hPred : p - 1 ∣ N - 1) :
    (2 : ZMod p) ^ ((N - 1) / 2) = -1 := by
  have hTwo : 2 ∣ p - 1 := ⟨(p - 1) / 2, by omega⟩
  obtain ⟨k, hk⟩ := Nat.div_dvd_div hTwo hPred
  have hOdd : Odd ((N - 1) / 2) := Nat.odd_iff.mpr (by omega)
  rw [hk] at hOdd
  rw [hk, pow_mul, prime_two_half_power hp hp8, (Nat.odd_mul.mp hOdd).2.neg_one_pow]

set_option maxHeartbeats 1500000 in
private theorem prime_second_lucas_stage {p N : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 3) (hN8 : N % 8 = 3)
    (hChar : jacobiSym 5 p = -1) (hSucc : p + 1 ∣ N + 1) :
    lucasV (1 : ZMod p) (-1) ((N + 1) / 2) = 0 := by
  let Q : ℤ := -1
  have hp2 : p ≠ 2 := by omega
  have hQ : Q.natAbs.Coprime p := by simp [Q]
  have hJ : jacobiSym (1 - 4 * Q) p = -1 := by simpa [Q] using hChar
  have hRatio := prime_lucasRatio_half_inert hp hp2 Q hQ hJ
  have hQChar : jacobiSym Q p = -1 := by
    dsimp [Q]
    rw [jacobiSym.at_neg_one (hp.odd_of_ne_two hp2), ZMod.χ₄_nat_three_mod_four (by omega)]
  have hMap : algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1)
      (jacobiSym Q p : ZMod p) = -1 := by
    simp only [hQChar, Int.cast_neg, Int.cast_one, map_neg, map_one]
  have hRatioNeg := hRatio.trans hMap
  have hFour : 4 ∣ p + 1 := ⟨(p + 1) / 4, by omega⟩
  obtain ⟨k, hk⟩ := Nat.div_dvd_div hFour hSucc
  have he : Odd ((N + 1) / 4) := Nat.odd_iff.mpr (by omega)
  rw [hk] at he
  have hKOdd := (Nat.odd_mul.mp he).2
  have hIndex : (N + 1) / 2 = ((p + 1) / 2) * k := by
    rw [show (N + 1) / 2 = 2 * ((N + 1) / 4) by omega,
      show (p + 1) / 2 = 2 * ((p + 1) / 4) by omega, hk, Nat.mul_assoc]
  have hV : lucasV (1 : ZMod p) (Q : ZMod p) ((N + 1) / 2) = 0 := by
    apply (lucasV_eq_zero_iff_ratio_pow_eq_neg_one 1 (Q : ZMod p)
      (intCast_isUnit_of_coprime Q p hQ) _).mpr
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rw [hIndex, pow_mul, hRatioNeg, hKOdd.neg_one_pow]
  simpa only [Q, Int.cast_neg, Int.cast_one] using hV

set_option maxHeartbeats 1500000 in
private theorem prime_product_dvd_int {S : Finset ℕ} {z : ℤ}
    (hPrime : ∀ p ∈ S, Nat.Prime p) (hDiv : ∀ p ∈ S, (p : ℤ) ∣ z) :
    ((∏ p ∈ S, p : ℕ) : ℤ) ∣ z := by
  rw [Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hNe
    exact Nat.isCoprime_iff_coprime.mpr
      ((Nat.coprime_primes (hPrime p hp) (hPrime q hq)).mpr hNe)
  · exact hDiv

set_option maxHeartbeats 1500000 in
private theorem input_guards_first_five {N : ℕ} (hN : 3 ≤ N) (hOdd : Odd N)
    (hChar : jacobiSym 5 N = -1) : InputGuards N 0 := by
  have hGcd : Int.gcd 5 N = 1 := by
    by_contra hb
    have hh := jacobiSym.eq_zero_iff.mpr ⟨show N ≠ 0 by omega, hb⟩
    rw [hChar] at hh
    norm_num at hh
  have hSel : Selected N 0 := by
    refine ⟨⟨?_, fun j hj => (Nat.not_lt_zero j hj).elim⟩, ?_⟩
    · simpa only [show selfridgeD 0 = 5 by decide] using hChar
    · intro j hj
      have hj0 := Nat.eq_zero_of_le_zero hj
      subst j
      have hGcdNat : Nat.gcd 5 N = 1 := by simpa [Int.gcd_eq_natAbs] using hGcd
      simp only [NoProperFactorAt, selfridgeD_natAbs, show 2 * 0 + 5 = 5 by decide, hGcdNat]
      simp
  refine ⟨hN, hOdd, selectedCore_input_ne_square hSel.1, hSel, ?_⟩
  rw [show (selfridgeQ 0).natAbs = 1 by decide, Nat.gcd_one_left]

set_option maxHeartbeats 1500000 in
theorem simultaneous_neighbours_stages {N : ℕ} {S : Finset ℕ}
    (hN : N = ∏ p ∈ S, p) (hOdd : Odd S.card)
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ N - 1 ∧ p + 1 ∣ N + 1) :
    InputGuards N 0 ∧
      (N - 1 = 2 * ((N - 1) / 2) ∧ Odd ((N - 1) / 2) ∧
        (2 : ZMod N) ^ ((N - 1) / 2) = -1) ∧
      (N + 1 = 4 * ((N + 1) / 4) ∧ Odd ((N + 1) / 4) ∧
        lucasV (1 : ZMod N) (-1) (2 * ((N + 1) / 4)) = 0) := by
  have hN8 : N % 8 = 3 := hN.symm ▸ product_mod_eight hOdd (fun p hp => (hPrime p hp).2.1)
  have hChar : jacobiSym 5 N = -1 := by
    rw [hN]
    exact (product_character_five (fun p hp => ⟨(hPrime p hp).1, (hPrime p hp).2.1⟩)).trans
      hOdd.neg_one_pow
  have hScalar : (2 : ZMod N) ^ ((N - 1) / 2) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have hDiv : N ∣ 2 ^ ((N - 1) / 2) + 1 := by
      apply Int.natCast_dvd_natCast.mp
      nth_rw 1 [hN]
      apply prime_product_dvd_int (fun p hp => (hPrime p hp).1)
      intro p hp
      obtain ⟨hpP, hp40, hpPred, _⟩ := hPrime p hp
      apply Int.natCast_dvd_natCast.mpr
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        prime_first_scalar_stage hpP (by omega) hN8 hpPred, neg_add_cancel]
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hDiv
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hz
  have hLucas : lucasV (1 : ZMod N) (-1) ((N + 1) / 2) = 0 := by
    have hDiv : (N : ℤ) ∣ lucasV (1 : ℤ) (-1) ((N + 1) / 2) := by
      nth_rw 1 [hN]
      apply prime_product_dvd_int (fun p hp => (hPrime p hp).1)
      intro p hp
      obtain ⟨hpP, hp40, _, hpSucc⟩ := hPrime p hp
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [intCast_lucasV, Int.cast_neg, Int.cast_one]
      exact prime_second_lucas_stage hpP (by omega) hN8 (prime_three_mod_five_character hp40) hpSucc
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hDiv
    simpa only [intCast_lucasV, Int.cast_neg, Int.cast_one] using hz
  refine ⟨input_guards_first_five (by omega) (Nat.odd_iff.mpr (by omega)) hChar,
    ⟨by omega, Nat.odd_iff.mpr (by omega), hScalar⟩,
    ⟨by omega, Nat.odd_iff.mpr (by omega), ?_⟩⟩
  simpa only [show (N + 1) / 2 = 2 * ((N + 1) / 4) by omega] using hLucas

set_option maxHeartbeats 1500000 in
private theorem product_composite {N : ℕ} {S : Finset ℕ}
    (hN : N = ∏ p ∈ S, p) (hCard : 3 ≤ S.card)
    (hPrime : ∀ p ∈ S, p.Prime) : ¬ N.Prime := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hT : (S.erase p).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hp]
    omega)
  obtain ⟨q, hq⟩ := hT
  have hTailPos : 0 < ∏ q ∈ S.erase p, q := Finset.prod_pos
    (fun r hr => (hPrime r (Finset.mem_of_mem_erase hr)).pos)
  have hTail : 1 < ∏ q ∈ S.erase p, q :=
    (hPrime q (Finset.mem_of_mem_erase hq)).one_lt.trans_le
      (Nat.le_of_dvd hTailPos (Finset.dvd_prod_of_mem _ hq))
  rw [hN, ← Finset.mul_prod_erase S (fun q => q) hp]
  exact Nat.not_prime_mul (hPrime p hp).ne_one hTail.ne'

set_option maxHeartbeats 1500000 in
theorem simultaneous_neighbours_bpswSS {N : ℕ} {S : Finset ℕ}
    (hN : N = ∏ p ∈ S, p) (hOdd : Odd S.card) (hCard : 3 ≤ S.card)
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ N - 1 ∧ p + 1 ∣ N + 1) :
    bpswSS N = true ∧ ¬ N.Prime := by
  obtain ⟨hg, ⟨hNd, hd, hNeg⟩, ⟨hNe, he, hV⟩⟩ :=
    simultaneous_neighbours_stages hN hOdd hPrime
  have hScalar : StrongMR2 N := ⟨1, (N - 1) / 2, by simpa using hNd, hd,
    Or.inr ⟨0, by decide, by simpa only [pow_zero, one_mul] using hNeg⟩⟩
  have hQ : selfridgeQ 0 = -1 := by norm_num [selfridgeQ, selfridgeD]
  have hLucas : StrongLucas N 1 (-1) := ⟨2, (N + 1) / 4, by simpa using hNe, he,
    Or.inr ⟨1, by decide, by simpa only [pow_one] using hV⟩⟩
  exact ⟨(bpswSS_spec N).mpr (Or.inr ⟨0, hg, hScalar,
      by simpa only [hQ, Int.cast_neg, Int.cast_one] using hLucas⟩),
    product_composite hN hCard (fun p hp => (hPrime p hp).1)⟩

set_option maxHeartbeats 1500000 in
theorem not_correct_bools_of_simultaneous_neighbours {N : ℕ} {S : Finset ℕ}
    (hN : N = ∏ p ∈ S, p) (hOdd : Odd S.card) (hCard : 3 ≤ S.card)
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ N - 1 ∧ p + 1 ∣ N + 1) :
    (¬ ∀ n, bpswWW n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswSW n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswWS n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswSS n = true ↔ n.Prime) := by
  obtain ⟨hb, hComp⟩ := simultaneous_neighbours_bpswSS hN hOdd hCard hPrime
  have hSS := (bpswSS_spec N).mp hb
  exact ⟨fun h => hComp ((h N).mp ((bpswWW_spec N).mpr (acceptsSS_implies_WW hSS))),
    fun h => hComp ((h N).mp ((bpswSW_spec N).mpr (acceptsSS_implies_SW hSS))),
    fun h => hComp ((h N).mp ((bpswWS_spec N).mpr (acceptsSS_implies_WS hSS))),
    fun h => hComp ((h N).mp hb)⟩

set_option maxHeartbeats 1500000 in
private theorem neighbours_dvd_half_square {a : ℕ} (ha : Nat.Prime a) (ha40 : a % 40 = 3) :
    a - 1 ∣ (a ^ 2 - 1) / 2 ∧ a + 1 ∣ (a ^ 2 - 1) / 2 := by
  have hFactor : a ^ 2 - 1 = (a - 1) * (a + 1) := by
    apply Nat.sub_eq_of_eq_add
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha.one_lt.le
    rw [Nat.add_sub_cancel_left]
    ring
  have hMinus : 2 ∣ a - 1 := ⟨(a - 1) / 2, by omega⟩
  have hPlus : 2 ∣ a + 1 := ⟨(a + 1) / 2, by omega⟩
  constructor
  · rw [hFactor, Nat.mul_div_assoc _ hPlus]
    exact dvd_mul_right _ _
  · rw [hFactor, Nat.mul_comm (a - 1) (a + 1), Nat.mul_div_assoc _ hMinus]
    exact dvd_mul_right _ _

set_option maxHeartbeats 1500000 in
theorem starter_neighbour_hypotheses {a : ℕ} {J : Finset ℕ}
    (ha : Nat.Prime a) (ha40 : a % 40 = 3) (haJ : a ∉ J) (hJ : J.Nonempty)
    (hPrime : ∀ p ∈ J, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ a - 1 ∧ p + 1 ∣ a + 1)
    (hNeutral : (∏ p ∈ J, p) ≡ 1 [MOD (a ^ 2 - 1) / 2]) :
    let S := insert a J
    let N := a * ∏ p ∈ J, p
    Odd S.card ∧ 3 ≤ S.card ∧
      ∀ p ∈ S, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ N - 1 ∧ p + 1 ∣ N + 1 := by
  let B := ∏ p ∈ J, p
  let N := a * B
  change Odd (insert a J).card ∧ 3 ≤ (insert a J).card ∧
    ∀ p ∈ insert a J, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ N - 1 ∧ p + 1 ∣ N + 1
  obtain ⟨haMinus, haPlus⟩ := neighbours_dvd_half_square ha ha40
  have hBminus : B ≡ 1 [MOD a - 1] := hNeutral.of_dvd haMinus
  have hBplus : B ≡ 1 [MOD a + 1] := hNeutral.of_dvd haPlus
  have h4 : 4 ∣ a + 1 := ⟨(a + 1) / 4, by omega⟩
  have hB4 : B ≡ 1 [MOD 4] := hBplus.of_dvd h4
  have hCasts (p : ℕ) (hp : p ∈ J) : (p : ZMod 4) = -1 := by
    have hp40 := (hPrime p hp).2.1
    have hpCast : (p : ZMod 4) = ((3 : ℕ) : ZMod 4) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by omega)
    exact hpCast.trans (by decide)
  have hBCast : (B : ZMod 4) = (-1 : ZMod 4) ^ J.card := product_cast_of_constant hCasts
  have hBOne : (B : ZMod 4) = 1 :=
    (ZMod.natCast_eq_natCast_iff B 1 4).mpr hB4
  have hEven : Even J.card := by
    rcases Nat.even_or_odd J.card with he | ho
    · exact he
    · rw [ho.neg_one_pow] at hBCast
      exact ((by decide : (-1 : ZMod 4) ≠ 1) (hBCast.symm.trans hBOne)).elim
  have hJpos := Finset.card_pos.mpr hJ
  have hCard := Finset.card_insert_of_notMem haJ
  have hCardOdd : Odd (insert a J).card := Nat.odd_iff.mpr (by
    have := Nat.even_iff.mp hEven
    omega)
  have hCardThree : 3 ≤ (insert a J).card := by have := Nat.even_iff.mp hEven; omega
  have hBpos : 0 < B := Finset.prod_pos (fun p hp => (hPrime p hp).1.pos)
  have hNpos : 0 < N := Nat.mul_pos ha.pos hBpos
  have hMinusCong : N - 1 ≡ a - 1 [MOD a - 1] := by
    have hh : N ≡ a [MOD a - 1] := by simpa only [N, mul_one] using hBminus.mul_left a
    exact hh.sub hNpos ha.pos (Nat.ModEq.refl 1)
  have hPlusCong : N + 1 ≡ a + 1 [MOD a + 1] := by
    simpa only [N, mul_one] using (hBplus.mul_left a).add_right 1
  have hMinusN := (hMinusCong.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hPlusN := (hPlusCong.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  refine ⟨hCardOdd, hCardThree, ?_⟩
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hpJ
  · exact ⟨ha, ha40, hMinusN, hPlusN⟩
  · obtain ⟨hP, hp40, hpMinus, hpPlus⟩ := hPrime p hpJ
    exact ⟨hP, hp40, hpMinus.trans hMinusN, hpPlus.trans hPlusN⟩

set_option maxHeartbeats 1500000 in
theorem starter_neighbours_bpswSS {a : ℕ} {J : Finset ℕ}
    (ha : Nat.Prime a) (ha40 : a % 40 = 3) (haJ : a ∉ J) (hJ : J.Nonempty)
    (hPrime : ∀ p ∈ J, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ a - 1 ∧ p + 1 ∣ a + 1)
    (hNeutral : (∏ p ∈ J, p) ≡ 1 [MOD (a ^ 2 - 1) / 2]) :
    bpswSS (a * ∏ p ∈ J, p) = true ∧ ¬ (a * ∏ p ∈ J, p).Prime := by
  obtain ⟨hOdd, hCard, hS⟩ := starter_neighbour_hypotheses ha ha40 haJ hJ hPrime hNeutral
  have hN : a * (∏ p ∈ J, p) = ∏ p ∈ insert a J, p := by rw [Finset.prod_insert haJ]
  exact simultaneous_neighbours_bpswSS hN hOdd hCard hS

end BPSW.SimultaneousNeighbours
end

/- Adapted from BPSW.NeutralSubsetFourierStarter in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.NeutralSubsetFourierStarter

open BPSW.NeutralSubsetFourier

set_option maxHeartbeats 1500000 in
theorem exists_starter_subset_bpswSS_of_fourier {G : Type*} [CommGroup G] [Fintype G]
    {a : ℕ} {S : Finset ℕ}
    (ha : Nat.Prime a) (ha40 : a % 40 = 3) (haS : a ∉ S)
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ a - 1 ∧ p + 1 ∣ a + 1)
    (g : ℕ → G) (φ : G →* (ZMod ((a ^ 2 - 1) / 2))ˣ)
    (hLabels : ∀ p ∈ S, (↑(φ (g p)) : ZMod ((a ^ 2 - 1) / 2)) = (p : ZMod ((a ^ 2 - 1) / 2)))
    (hBound :
      (∑ χ ∈ Finset.univ.erase (1 : AddChar (Additive G) ℂ),
        ‖∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))‖) + (Fintype.card G : ℝ) <
        (2 : ℝ) ^ S.card) :
    ∃ J : Finset ℕ, J ⊆ S ∧ J.Nonempty ∧ (∏ p ∈ J, p) ≡ 1 [MOD (a ^ 2 - 1) / 2] ∧
      bpswSS (a * ∏ p ∈ J, p) = true ∧ ¬ (a * ∏ p ∈ J, p).Prime := by
  obtain ⟨J, hJS, hJ, hNeutral⟩ := exists_nonempty_neutral_subset_of_fourier S g hBound
  let M := (a ^ 2 - 1) / 2
  let ρ : G →* ZMod M := (Units.coeHom (ZMod M)).comp φ
  have hReduce : ((∏ p ∈ J, p : ℕ) : ZMod M) = 1 := calc
    ((∏ p ∈ J, p : ℕ) : ZMod M) = ∏ p ∈ J, (p : ZMod M) := Nat.cast_prod (fun p : ℕ => p) J
    _ = ∏ p ∈ J, ρ (g p) := Finset.prod_congr rfl fun p hp => (hLabels p (hJS hp)).symm
    _ = ρ (∏ p ∈ J, g p) := (map_prod ρ g J).symm
    _ = 1 := by rw [hNeutral, map_one]
  have hResidue : (∏ p ∈ J, p) ≡ 1 [MOD M] :=
    (ZMod.natCast_eq_natCast_iff _ 1 M).mp (by simpa only [Nat.cast_one] using hReduce)
  have hStarter := SimultaneousNeighbours.starter_neighbours_bpswSS ha ha40
    (fun h => haS (hJS h)) hJ (fun p hp => hPrime p (hJS hp)) hResidue
  exact ⟨J, hJS, hJ, hResidue, hStarter.1, hStarter.2⟩

end BPSW.NeutralSubsetFourierStarter
end

/- Adapted from BPSW.NeutralSubsetEnergy in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.NeutralSubsetEnergy

variable {ι G : Type*} [CommGroup G] [Fintype G]

set_option maxHeartbeats 1500000 in
noncomputable def characterEnergy (S : Finset ι) (g : ι → G)
    (χ : AddChar (Additive G) ℂ) : ℝ :=
  ∑ i ∈ S, (1 - (χ (Additive.ofMul (g i))).re)

set_option maxHeartbeats 1500000 in
private theorem norm_one_add_le_energy (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1 + z‖ ≤ 2 * Real.exp (-(1 - z.re) / 4) := by
  have hzSq : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
  have hSq : ‖1 + z‖ ^ 2 = 4 - 2 * (1 - z.re) := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one, hzSq,
      one_mul, Complex.conj_re]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    ‖1 + z‖ ^ 2 = 4 - 2 * (1 - z.re) := hSq
    _ ≤ 4 * Real.exp (-(1 - z.re) / 2) := by
      linarith only [Real.add_one_le_exp (-(1 - z.re) / 2)]
    _ = (2 * Real.exp (-(1 - z.re) / 4)) ^ 2 := by
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add,
        show -(1 - z.re) / 4 + -(1 - z.re) / 4 = -(1 - z.re) / 2 by ring]
      norm_num

set_option maxHeartbeats 1500000 in
theorem character_product_norm_le_energy (S : Finset ι) (g : ι → G)
    (χ : AddChar (Additive G) ℂ) :
    ‖∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))‖ ≤
      (2 : ℝ) ^ S.card * Real.exp (-characterEnergy S g χ / 4) := by
  rw [norm_prod]
  calc
    (∏ i ∈ S, ‖1 + χ (Additive.ofMul (g i))‖) ≤
        ∏ i ∈ S, (2 * Real.exp (-(1 - (χ (Additive.ofMul (g i))).re) / 4)) := by
      apply Finset.prod_le_prod₀ (fun p _ => norm_nonneg _)
      intro i _
      exact norm_one_add_le_energy _ (χ.norm_apply _)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
      rw [characterEnergy, ← Finset.sum_div, ← Finset.sum_neg_distrib]

set_option maxHeartbeats 1500000 in
theorem fourier_bound_of_character_energy (S : Finset ι) (g : ι → G)
    (hEnergy : ∀ χ : AddChar (Additive G) ℂ, χ ≠ 1 →
      4 * Real.log (2 * (Fintype.card G : ℝ)) ≤ characterEnergy S g χ)
    (hSize : 2 * (Fintype.card G : ℝ) < (2 : ℝ) ^ S.card) :
    (∑ χ ∈ Finset.univ.erase (1 : AddChar (Additive G) ℂ),
        ‖∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))‖) + (Fintype.card G : ℝ) <
      (2 : ℝ) ^ S.card := by
  let m : ℝ := Fintype.card G
  have hm : 0 < m := by
    change (0 : ℝ) < (Fintype.card G : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have h2m : 0 < 2 * m := by positivity
  let T := Finset.univ.erase (1 : AddChar (Additive G) ℂ)
  have hCount : (T.card : ℝ) ≤ m := by
    have hh := Finset.card_le_card (Finset.erase_subset
      (1 : AddChar (Additive G) ℂ) Finset.univ)
    rw [Finset.card_univ, AddChar.card_eq, Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm] at hh
    change ((Finset.univ.erase (1 : AddChar (Additive G) ℂ)).card : ℝ) ≤ (Fintype.card G : ℝ)
    exact_mod_cast hh
  have hTerm (χ : AddChar (Additive G) ℂ) (hχ : χ ∈ T) :
      ‖∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))‖ ≤ (2 : ℝ) ^ S.card / (2 * m) := by
    have he := hEnergy χ (Finset.mem_erase.mp hχ).1
    change 4 * Real.log (2 * m) ≤ characterEnergy S g χ at he
    have hExp : Real.exp (-characterEnergy S g χ / 4) ≤ Real.exp (-Real.log (2 * m)) :=
      Real.exp_le_exp.mpr (by linarith only [he])
    rw [Real.exp_neg, Real.exp_log h2m] at hExp
    exact (character_product_norm_le_energy S g χ).trans
      (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hExp (by positivity))
  have hTotal : (∑ χ ∈ T, ‖∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))‖) ≤ (2 : ℝ) ^ S.card / 2 := calc
    _ ≤ ∑ _χ ∈ T, (2 : ℝ) ^ S.card / (2 * m) := Finset.sum_le_sum hTerm
    _ = (T.card : ℝ) * ((2 : ℝ) ^ S.card / (2 * m)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ m * ((2 : ℝ) ^ S.card / (2 * m)) :=
      mul_le_mul_of_nonneg_right hCount (by positivity)
    _ = (2 : ℝ) ^ S.card / 2 := by field_simp
  change (∑ χ ∈ T, ‖∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))‖) + m < _
  change 2 * m < (2 : ℝ) ^ S.card at hSize
  linarith only [hTotal, hSize]

set_option maxHeartbeats 1500000 in
theorem not_correct_bools_of_starter_energy {a : ℕ} {S : Finset ℕ}
    (ha : Nat.Prime a) (ha40 : a % 40 = 3) (haS : a ∉ S)
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ a - 1 ∧ p + 1 ∣ a + 1)
    (g : ℕ → G) (φ : G →* (ZMod ((a ^ 2 - 1) / 2))ˣ)
    (hLabels : ∀ p ∈ S, (↑(φ (g p)) : ZMod ((a ^ 2 - 1) / 2)) = (p : ZMod ((a ^ 2 - 1) / 2)))
    (hEnergy : ∀ χ : AddChar (Additive G) ℂ, χ ≠ 1 →
      4 * Real.log (2 * (Fintype.card G : ℝ)) ≤ characterEnergy S g χ)
    (hSize : 2 * (Fintype.card G : ℝ) < (2 : ℝ) ^ S.card) :
    (¬ ∀ n, bpswWW n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswSW n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswWS n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswSS n = true ↔ n.Prime) := by
  obtain ⟨J, hJS, hJ, hResidue, _, _⟩ :=
    NeutralSubsetFourierStarter.exists_starter_subset_bpswSS_of_fourier
      ha ha40 haS hPrime g φ hLabels (fourier_bound_of_character_energy S g hEnergy hSize)
  obtain ⟨hOdd, hCard, hS⟩ := SimultaneousNeighbours.starter_neighbour_hypotheses ha ha40
    (fun h => haS (hJS h)) hJ (fun p hp => hPrime p (hJS hp)) hResidue
  have hN : a * (∏ p ∈ J, p) = ∏ p ∈ insert a J, p := by
    rw [Finset.prod_insert (fun h => haS (hJS h))]
  exact SimultaneousNeighbours.not_correct_bools_of_simultaneous_neighbours hN hOdd hCard hS

end BPSW.NeutralSubsetEnergy
end

/- Adapted from BPSW.NeutralSubsetPrune in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.NeutralSubsetPrune

open NeutralSubsetEnergy (characterEnergy character_product_norm_le_energy)

variable {ι G : Type*} [CommGroup G] [Fintype G]

set_option maxHeartbeats 1500000 in
theorem exists_neutral_subset_of_trivial_or_energy (S : Finset ι) (g : ι → G)
    (hEnergy : ∀ χ : AddChar (Additive G) ℂ,
      (∀ i ∈ S, χ (Additive.ofMul (g i)) = 1) ∨
        4 * Real.log (2 * (Fintype.card G : ℝ)) ≤ characterEnergy S g χ)
    (hSize : 2 * (Fintype.card G : ℝ) < (2 : ℝ) ^ S.card) :
    ∃ J : Finset ι, J ⊆ S ∧ J.Nonempty ∧ (∏ i ∈ J, g i) = 1 := by
  by_contra hNo
  have hFilter : (S.powerset.filter fun J => (∏ i ∈ J, g i) = 1) = {∅} := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · intro hJ
      by_contra hj
      exact hNo ⟨J, hJ.1, Finset.nonempty_iff_ne_empty.mpr hj, hJ.2⟩
    · rintro rfl
      simp
  let m : ℝ := Fintype.card G
  let c : ℝ := 2 ^ S.card
  let f (χ : AddChar (Additive G) ℂ) := ∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))
  let U := Finset.univ.erase (1 : AddChar (Additive G) ℂ)
  have hm : 0 < m := by
    change (0 : ℝ) < (Fintype.card G : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hc : 0 < c := by dsimp [c]; positivity
  have h2m : 0 < 2 * m := by positivity
  have hSum : (∑ χ, f χ) = (Fintype.card G : ℂ) := by
    change (∑ χ : AddChar (Additive G) ℂ, ∏ i ∈ S, (1 + χ (Additive.ofMul (g i)))) = _
    rw [NeutralSubsetFourier.sum_character_products_eq_neutral_count, hFilter,
      Finset.card_singleton, Nat.cast_one, one_mul]
  have hReSum : (∑ χ, (f χ).re) = m := calc
    _ = (∑ χ, f χ).re := (map_sum Complex.reAddGroupHom f Finset.univ).symm
    _ = m := by rw [hSum]; exact Complex.natCast_re _
  have hTrivial (χ : AddChar (Additive G) ℂ)
      (hχ : ∀ i ∈ S, χ (Additive.ofMul (g i)) = 1) : (f χ).re = c := by
    have hProd : f χ = ((c : ℝ) : ℂ) := by
      calc
        f χ = ∏ _i ∈ S, (2 : ℂ) := Finset.prod_congr rfl (fun i hi => by rw [hχ i hi]; norm_num)
        _ = _ := by simp [c, Complex.ofReal_pow]
    rw [hProd, Complex.ofReal_re]
  have hCount : (U.card : ℝ) ≤ m := by
    have hh := Finset.card_le_card (Finset.erase_subset
      (1 : AddChar (Additive G) ℂ) Finset.univ)
    rw [Finset.card_univ, AddChar.card_eq, Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm] at hh
    change ((Finset.univ.erase (1 : AddChar (Additive G) ℂ)).card : ℝ) ≤ (Fintype.card G : ℝ)
    exact_mod_cast hh
  have hTerm (χ : AddChar (Additive G) ℂ) : -(c / (2 * m)) ≤ (f χ).re := by
    rcases hEnergy χ with hχ | hχ
    · rw [hTrivial χ hχ]
      have hNonneg : 0 ≤ c / (2 * m) := (div_pos hc h2m).le
      linarith only [hc, hNonneg]
    · change 4 * Real.log (2 * m) ≤ characterEnergy S g χ at hχ
      have hExp : Real.exp (-characterEnergy S g χ / 4) ≤ Real.exp (-Real.log (2 * m)) :=
        Real.exp_le_exp.mpr (by linarith only [hχ])
      rw [Real.exp_neg, Real.exp_log h2m] at hExp
      have hNorm : ‖f χ‖ ≤ c / (2 * m) :=
        (character_product_norm_le_energy S g χ).trans
          (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hExp hc.le)
      exact (neg_le_neg hNorm).trans (by linarith only [neg_le_abs (f χ).re, Complex.abs_re_le_norm (f χ)])
  have hRest : -(c / 2) ≤ ∑ χ ∈ U, (f χ).re := calc
    _ = m * (-(c / (2 * m))) := by field_simp
    _ ≤ (U.card : ℝ) * (-(c / (2 * m))) :=
      mul_le_mul_of_nonpos_right hCount (neg_nonpos.mpr (div_pos hc h2m).le)
    _ = ∑ _χ ∈ U, -(c / (2 * m)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun χ _ => hTerm χ)
  have hSplit := Finset.add_sum_erase Finset.univ (fun χ => (f χ).re)
    (Finset.mem_univ (1 : AddChar (Additive G) ℂ))
  rw [hReSum] at hSplit
  change (f 1).re + (∑ χ ∈ U, (f χ).re) = m at hSplit
  rw [hTrivial 1 (fun _ _ => AddChar.one_apply _)] at hSplit
  change 2 * m < c at hSize
  linarith only [hSplit, hSize, hRest]

set_option maxHeartbeats 1500000 in
private def characterHom (χ : AddChar (Additive G) ℂ) : G →* ℂ where
  toFun x := χ (Additive.ofMul x)
  map_one' := χ.map_zero_eq_one
  map_mul' x y := χ.map_add_eq_mul (Additive.ofMul x) (Additive.ofMul y)

set_option maxHeartbeats 1500000 in
theorem exists_pruned_carrier (T : Finset ι) (g : ι → G)
    (χ : AddChar (Additive G) ℂ) (H : Subgroup G) (B : ℕ)
    (hLabels : ∀ i ∈ T, g i ∈ H)
    (hActive : ∃ i ∈ T, χ (Additive.ofMul (g i)) ≠ 1)
    (hSupport : (T.filter fun i => χ (Additive.ofMul (g i)) ≠ 1).card ≤ B) :
    ∃ (T' : Finset ι) (H' : Subgroup G), T' ⊆ T ∧ H' ≤ H ∧
      T.card ≤ T'.card + B ∧ (∀ i ∈ T', g i ∈ H') ∧
      (∀ i ∈ T', χ (Additive.ofMul (g i)) = 1) ∧
      2 * Nat.card H' ≤ Nat.card H := by
  let T' := T.filter fun i => χ (Additive.ofMul (g i)) = 1
  let H' := H ⊓ (characterHom χ).ker
  have hSub : H' ≤ H := inf_le_left
  refine ⟨T', H', Finset.filter_subset _ _, hSub, ?_, ?_, ?_, ?_⟩
  · have hSplit := Finset.card_filter_add_card_filter_not
      (s := T) (p := fun i => χ (Additive.ofMul (g i)) = 1)
    change T'.card + (T.filter fun i => χ (Additive.ofMul (g i)) ≠ 1).card = T.card at hSplit
    omega
  · intro i hi
    have hi' := Finset.mem_filter.mp hi
    exact ⟨hLabels i hi'.1, hi'.2⟩
  · exact fun i hi => (Finset.mem_filter.mp hi).2
  · let K := H'.subgroupOf H
    obtain ⟨i, hi, hiχ⟩ := hActive
    have hProper : K ≠ ⊤ := by
      intro hTop
      have hiK : (⟨g i, hLabels i hi⟩ : H) ∈ K := by rw [hTop]; exact Subgroup.mem_top _
      exact hiχ hiK.2
    have hIndex : 2 ≤ K.index := K.one_lt_index_of_ne_top hProper
    have hCard : Nat.card K = Nat.card H' :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hSub).toEquiv
    calc
      2 * Nat.card H' ≤ K.index * Nat.card K := by
        rw [← hCard]
        exact Nat.mul_le_mul_right _ hIndex
      _ = Nat.card H := K.index_mul_card

set_option maxHeartbeats 1500000 in
theorem exists_subset_of_low_energy_support (S : Finset ι) (g : ι → G) (m k B : ℕ)
    (hGroup : Fintype.card G < 2 ^ (k + 1)) (hSize : m + k * B ≤ S.card)
    (hSupport : ∀ T : Finset ι, T ⊆ S → m ≤ T.card →
      ∀ χ : AddChar (Additive G) ℂ,
        characterEnergy T g χ < 4 * Real.log (2 * (Fintype.card G : ℝ)) →
          (T.filter fun i => χ (Additive.ofMul (g i)) ≠ 1).card ≤ B) :
    ∃ T : Finset ι, T ⊆ S ∧ m ≤ T.card ∧
      ∀ χ : AddChar (Additive G) ℂ, (∀ i ∈ T, χ (Additive.ofMul (g i)) = 1) ∨
        4 * Real.log (2 * (Fintype.card G : ℝ)) ≤ characterEnergy T g χ := by
  have hAux (j : ℕ) (T : Finset ι) (H : Subgroup G)
      (hTS : T ⊆ S) (hT : m + j * B ≤ T.card)
      (hH : Nat.card H < 2 ^ (j + 1)) (hLabels : ∀ i ∈ T, g i ∈ H) :
      ∃ V : Finset ι, V ⊆ T ∧ m ≤ V.card ∧
        ∀ χ : AddChar (Additive G) ℂ, (∀ i ∈ V, χ (Additive.ofMul (g i)) = 1) ∨
          4 * Real.log (2 * (Fintype.card G : ℝ)) ≤ characterEnergy V g χ := by
    induction j generalizing T H with
    | zero =>
      have hmT : m ≤ T.card := by simpa only [zero_mul, add_zero] using hT
      letI : Fintype H := Fintype.ofFinite H
      have hSmall : Fintype.card H ≤ 1 := by
        rw [← Nat.card_eq_fintype_card]
        simp only [Nat.zero_add, pow_one] at hH
        omega
      refine ⟨T, Finset.Subset.rfl, hmT, fun χ => Or.inl (fun i hi => ?_)⟩
      have hEq : (⟨g i, hLabels i hi⟩ : H) = 1 := (Fintype.card_le_one_iff.mp hSmall) _ _
      have hGi : g i = 1 := congrArg Subtype.val hEq
      rw [hGi]
      exact χ.map_zero_eq_one
    | succ j ih =>
      have hmT : m ≤ T.card := (Nat.le_add_right _ _).trans hT
      by_cases hGood : ∀ χ : AddChar (Additive G) ℂ,
          (∀ i ∈ T, χ (Additive.ofMul (g i)) = 1) ∨
            4 * Real.log (2 * (Fintype.card G : ℝ)) ≤ characterEnergy T g χ
      · exact ⟨T, Finset.Subset.rfl, hmT, hGood⟩
      · push Not at hGood
        obtain ⟨χ, hActive, hLow⟩ := hGood
        obtain ⟨T', H', hT'T, _, hLoss, hLabels', _, hHalf⟩ :=
          exists_pruned_carrier T g χ H B hLabels hActive (hSupport T hTS hmT χ hLow)
        have hSize' : m + j * B ≤ T'.card := by rw [Nat.succ_mul] at hT; omega
        have hH' : Nat.card H' < 2 ^ (j + 1) := by
          rw [pow_succ] at hH
          omega
        obtain ⟨V, hVT', hmV, hV⟩ := ih T' H' (hT'T.trans hTS) hSize' hH' hLabels'
        exact ⟨V, hVT'.trans hT'T, hmV, hV⟩
  have hTop : Nat.card (⊤ : Subgroup G) < 2 ^ (k + 1) := by
    rwa [Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toEquiv,
      Nat.card_eq_fintype_card]
  exact hAux k S ⊤ Finset.Subset.rfl hSize hTop (fun i _ => Subgroup.mem_top (g i))

set_option maxHeartbeats 1500000 in
theorem exists_neutral_subset_of_low_energy_support (S : Finset ι) (g : ι → G) (m k B : ℕ)
    (hGroup : Fintype.card G < 2 ^ (k + 1)) (hSize : m + k * B ≤ S.card)
    (hGrowth : 2 * Fintype.card G < 2 ^ m)
    (hSupport : ∀ T : Finset ι, T ⊆ S → m ≤ T.card →
      ∀ χ : AddChar (Additive G) ℂ,
        characterEnergy T g χ < 4 * Real.log (2 * (Fintype.card G : ℝ)) →
          (T.filter fun i => χ (Additive.ofMul (g i)) ≠ 1).card ≤ B) :
    ∃ J : Finset ι, J ⊆ S ∧ J.Nonempty ∧ (∏ i ∈ J, g i) = 1 := by
  obtain ⟨T, hTS, hmT, hEnergy⟩ := exists_subset_of_low_energy_support S g m k B hGroup hSize hSupport
  have hPow : (2 : ℕ) ^ m ≤ 2 ^ T.card := Nat.pow_le_pow_right (by decide) hmT
  have hSizeT : 2 * (Fintype.card G : ℝ) < (2 : ℝ) ^ T.card := by
    exact_mod_cast hGrowth.trans_le hPow
  obtain ⟨J, hJT, hJ, hNeutral⟩ := exists_neutral_subset_of_trivial_or_energy T g hEnergy hSizeT
  exact ⟨J, hJT.trans hTS, hJ, hNeutral⟩

end BPSW.NeutralSubsetPrune
end

/- Adapted from BPSW.NeutralSubsetMoment in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.NeutralSubsetMoment

open NeutralSubsetEnergy (characterEnergy not_correct_bools_of_starter_energy)

set_option maxHeartbeats 1500000 in
private theorem norm_pow_sub_one_le (z : ℂ) (hz : ‖z‖ ≤ 1) (j : ℕ) :
    ‖z ^ j - 1‖ ≤ (j : ℝ) * ‖z - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show z ^ j.succ - 1 = (z ^ j - 1) * z + (z - 1) by rw [pow_succ]; ring]
    calc
      _ ≤ ‖(z ^ j - 1) * z‖ + ‖z - 1‖ := norm_add_le _ _
      _ ≤ ‖z ^ j - 1‖ + ‖z - 1‖ := by
        rw [norm_mul]
        exact add_le_add_left
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hz (norm_nonneg (z ^ j - 1))) _
      _ ≤ (j : ℝ) * ‖z - 1‖ + ‖z - 1‖ := add_le_add_left ih _
      _ = (j.succ : ℝ) * ‖z - 1‖ := by rw [Nat.cast_succ]; ring

set_option maxHeartbeats 1500000 in
private theorem norm_sub_one_sq (z : ℂ) (hz : ‖z‖ = 1) :
    ‖z - 1‖ ^ 2 = 2 * (1 - z.re) := by
  have hzSq : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
  rw [Complex.normSq_apply] at hzSq
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, sub_zero]
  nlinarith only [hzSq]

set_option maxHeartbeats 1500000 in
private theorem re_pow_lower (z : ℂ) (hz : ‖z‖ = 1) (j : ℕ) :
    1 - (j : ℝ) ^ 2 * (1 - z.re) ≤ (z ^ j).re := by
  have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_pow_sub_one_le z hz.le j)
  rw [mul_pow, norm_sub_one_sq (z ^ j) (by rw [norm_pow, hz, one_pow]), norm_sub_one_sq z hz] at h
  nlinarith only [h]

set_option maxHeartbeats 1500000 in
theorem geom_moment_lower (z : ℂ) (hz : ‖z‖ = 1) (K : ℕ) :
    (K : ℝ) ^ 2 - 2 * (K : ℝ) ^ 4 * (1 - z.re) ≤
      ‖∑ j ∈ Finset.range K, z ^ j‖ ^ 2 := by
  have hDeficit : 0 ≤ 1 - z.re := by
    linarith only [norm_sub_one_sq z hz, sq_nonneg ‖z - 1‖]
  have hTerm (j : ℕ) (hj : j ∈ Finset.range K) :
      1 - (K : ℝ) ^ 2 * (1 - z.re) ≤ (z ^ j).re := by
    have hjR : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hjSq := pow_le_pow_left₀ (show 0 ≤ (j : ℝ) by positivity) hjR 2
    have hMul := mul_le_mul_of_nonneg_right hjSq hDeficit
    linarith only [hMul, re_pow_lower z hz j]
  let w : ℂ := ∑ j ∈ Finset.range K, z ^ j
  have hRe : (K : ℝ) * (1 - (K : ℝ) ^ 2 * (1 - z.re)) ≤ w.re := calc
    _ = ∑ _j ∈ Finset.range K, (1 - (K : ℝ) ^ 2 * (1 - z.re)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range K, (z ^ j).re := Finset.sum_le_sum hTerm
    _ = w.re := (map_sum Complex.reAddGroupHom (fun j => z ^ j) (Finset.range K)).symm
  have hMul := mul_le_mul_of_nonneg_left hRe (show 0 ≤ 2 * (K : ℝ) by positivity)
  have hSquare : 2 * (K : ℝ) * w.re - (K : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [sq_nonneg (w.re - (K : ℝ)), sq_nonneg w.im]
  have hLower : (K : ℝ) ^ 2 - 2 * (K : ℝ) ^ 4 * (1 - z.re) ≤
      2 * (K : ℝ) * w.re - (K : ℝ) ^ 2 := by nlinarith only [hMul]
  exact hLower.trans hSquare

variable {ι G : Type*} [CommGroup G] [Fintype G]

set_option maxHeartbeats 1500000 in
theorem character_energy_ge_of_moment (S T : Finset ι) (g : ι → G)
    (χ : AddChar (Additive G) ℂ) (z : ι → ℂ) (K : ℕ) (L : ℝ)
    (hST : S ⊆ T) (hZ : ∀ i ∈ S, z i = χ (Additive.ofMul (g i))) (hK : 0 < K)
    (hMoment : (∑ i ∈ T, ‖∑ j ∈ Finset.range K, z i ^ j‖ ^ 2) ≤
      (K : ℝ) ^ 2 * (S.card : ℝ) - 2 * (K : ℝ) ^ 4 * L) :
    L ≤ characterEnergy S g χ := by
  have hLocal (i : ι) (hi : i ∈ S) :
      (K : ℝ) ^ 2 - 2 * (K : ℝ) ^ 4 * (1 - (χ (Additive.ofMul (g i))).re) ≤
        ‖∑ j ∈ Finset.range K, z i ^ j‖ ^ 2 := by
    rw [hZ i hi]
    exact geom_moment_lower _ (χ.norm_apply _) K
  have hSum := Finset.sum_le_sum hLocal
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    mul_comm (S.card : ℝ) ((K : ℝ) ^ 2)] at hSum
  change (K : ℝ) ^ 2 * (S.card : ℝ) - 2 * (K : ℝ) ^ 4 * characterEnergy S g χ ≤ _ at hSum
  have hRestrict : (∑ i ∈ S, ‖∑ j ∈ Finset.range K, z i ^ j‖ ^ 2) ≤
      ∑ i ∈ T, ‖∑ j ∈ Finset.range K, z i ^ j‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => sq_nonneg _)
  have hBoth := hSum.trans (hRestrict.trans hMoment)
  have hCoeff : 0 < 2 * (K : ℝ) ^ 4 := by positivity
  by_contra! hBad
  have hScaled := mul_lt_mul_of_pos_left hBad hCoeff
  linarith only [hBoth, hScaled]

set_option maxHeartbeats 1500000 in
theorem not_correct_bools_of_starter_moments {a : ℕ} {S : Finset ℕ}
    (ha : Nat.Prime a) (ha40 : a % 40 = 3) (haS : a ∉ S)
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ a - 1 ∧ p + 1 ∣ a + 1)
    (g : ℕ → G) (φ : G →* (ZMod ((a ^ 2 - 1) / 2))ˣ)
    (hLabels : ∀ p ∈ S, (↑(φ (g p)) : ZMod ((a ^ 2 - 1) / 2)) = (p : ZMod ((a ^ 2 - 1) / 2)))
    (hDichotomy : ∀ χ : AddChar (Additive G) ℂ, χ ≠ 1 →
      4 * Real.log (2 * (Fintype.card G : ℝ)) ≤ characterEnergy S g χ ∨
        ∃ (T : Finset ℕ) (z : ℕ → ℂ) (K : ℕ),
          S ⊆ T ∧ (∀ i ∈ S, z i = χ (Additive.ofMul (g i))) ∧ 0 < K ∧
            (∑ i ∈ T, ‖∑ j ∈ Finset.range K, z i ^ j‖ ^ 2) ≤
              (K : ℝ) ^ 2 * (S.card : ℝ) -
                2 * (K : ℝ) ^ 4 * (4 * Real.log (2 * (Fintype.card G : ℝ))))
    (hSize : 2 * (Fintype.card G : ℝ) < (2 : ℝ) ^ S.card) :
    (¬ ∀ n, bpswWW n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswSW n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswWS n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswSS n = true ↔ n.Prime) := by
  apply not_correct_bools_of_starter_energy ha ha40 haS hPrime g φ hLabels _ hSize
  intro χ hχ
  rcases hDichotomy χ hχ with hEnergy | ⟨T, z, K, hST, hZ, hK, hMoment⟩
  · exact hEnergy
  · exact character_energy_ge_of_moment S T g χ z K _ hST hZ hK hMoment

end BPSW.NeutralSubsetMoment
end

/- Adapted from BPSW.NeutralSubsetPruneMoment in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.NeutralSubsetPruneMoment

open NeutralSubsetEnergy (characterEnergy)
open NeutralSubsetMoment (geom_moment_lower character_energy_ge_of_moment)

variable {ι G : Type*} [CommGroup G] [Fintype G]

set_option maxHeartbeats 1500000 in
theorem character_support_le_of_pow_eq_one (T : Finset ι) (g : ι → G)
    (χ : AddChar (Additive G) ℂ) {d K : ℕ} (hd : 0 < d) (hdK : d ≤ K)
    (hPow : χ ^ d = 1) :
    ((T.filter fun i => χ (Additive.ofMul (g i)) ≠ 1).card : ℝ) ≤
      2 * (K : ℝ) ^ 2 * characterEnergy T g χ := by
  let z (i : ι) : ℂ := χ (Additive.ofMul (g i))
  let A := T.filter fun i => z i ≠ 1
  let δ (i : ι) : ℝ := 1 - (z i).re
  have hδ (i : ι) : 0 ≤ δ i := by
    have hz : ‖z i‖ = 1 := χ.norm_apply _
    exact sub_nonneg.mpr ((Complex.re_le_norm (z i)).trans_eq hz)
  have hD : 0 < (d : ℝ) ^ 2 := by positivity
  have hDK : (d : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdK) 2
  have hTerm (i : ι) (hi : i ∈ A) : 1 ≤ 2 * (K : ℝ) ^ 2 * δ i := by
    have hzi : z i ≠ 1 := (Finset.mem_filter.mp hi).2
    have hPower : z i ^ d = 1 := by
      simpa only [AddChar.pow_apply, AddChar.one_apply] using
        DFunLike.congr_fun hPow (Additive.ofMul (g i))
    have hSum : (∑ j ∈ Finset.range d, z i ^ j) = 0 := by
      have h := geom_sum_mul (z i) d
      rw [hPower, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hzi)
    have hLocal := geom_moment_lower (z i) (χ.norm_apply _) d
    rw [hSum, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hLocal
    change (d : ℝ) ^ 2 - 2 * (d : ℝ) ^ 4 * δ i ≤ 0 at hLocal
    have hNonneg : 0 ≤ (d : ℝ) ^ 2 * (2 * (d : ℝ) ^ 2 * δ i - 1) := by
      nlinarith only [hLocal]
    have hBound := sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hD).mp hNonneg)
    have hScale := mul_le_mul_of_nonneg_right hDK (hδ i)
    linarith only [hBound, hScale]
  have hRestrict : (∑ i ∈ A, δ i) ≤ characterEnergy T g χ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hδ i)
  change (A.card : ℝ) ≤ _
  calc
    (A.card : ℝ) = ∑ _i ∈ A, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ A, (2 * (K : ℝ) ^ 2 * δ i) := Finset.sum_le_sum hTerm
    _ = 2 * (K : ℝ) ^ 2 * ∑ i ∈ A, δ i := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hRestrict (by positivity)

set_option maxHeartbeats 1500000 in
theorem exists_neutral_subset_of_pruned_moment_supersets
    (S : Finset ι) (g : ι → G) (m k B K : ℕ) (hK : 0 < K)
    (hGroup : Fintype.card G < 2 ^ (k + 1)) (hSize : m + k * B ≤ S.card)
    (hGrowth : 2 * Fintype.card G < 2 ^ m)
    (hBudget : 2 * (K : ℝ) ^ 2 * (4 * Real.log (2 * (Fintype.card G : ℝ))) ≤ (B : ℝ))
    (hMoment : ∀ χ : AddChar (Additive G) ℂ, (∀ d : ℕ, 0 < d → d ≤ K → χ ^ d ≠ 1) →
      ∃ (U : Finset ι) (z : ι → ℂ), S ⊆ U ∧
        (∀ i ∈ S, z i = χ (Additive.ofMul (g i))) ∧
          (∑ i ∈ U, ‖∑ j ∈ Finset.range K, z i ^ j‖ ^ 2) ≤
            (K : ℝ) ^ 2 * (m : ℝ) -
              2 * (K : ℝ) ^ 4 * (4 * Real.log (2 * (Fintype.card G : ℝ)))) :
    ∃ J : Finset ι, J ⊆ S ∧ J.Nonempty ∧ (∏ i ∈ J, g i) = 1 := by
  apply NeutralSubsetPrune.exists_neutral_subset_of_low_energy_support S g m k B
    hGroup hSize hGrowth
  intro T hTS hmT χ hLow
  by_cases hShort : ∃ d : ℕ, 0 < d ∧ d ≤ K ∧ χ ^ d = 1
  · obtain ⟨d, hd, hdK, hPow⟩ := hShort
    have hSupport := character_support_le_of_pow_eq_one T g χ hd hdK hPow
    have hCoeff : 0 < 2 * (K : ℝ) ^ 2 := by positivity
    have hScale := mul_le_mul_of_nonneg_left hLow.le hCoeff.le
    exact_mod_cast hSupport.trans (hScale.trans hBudget)
  · obtain ⟨U, z, hSU, hZ, hUpper⟩ :=
      hMoment χ (fun d hd hdK hPow => hShort ⟨d, hd, hdK, hPow⟩)
    have hCard : (m : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hmT
    have hScale := mul_le_mul_of_nonneg_left hCard (sq_nonneg (K : ℝ))
    have hEnergy := character_energy_ge_of_moment T U g χ z K
      (4 * Real.log (2 * (Fintype.card G : ℝ))) (hTS.trans hSU)
      (fun i hi => hZ i (hTS hi)) hK (hUpper.trans (sub_le_sub_right hScale _))
    exact (not_lt_of_ge hEnergy hLow).elim

set_option maxHeartbeats 1500000 in
theorem exists_neutral_subset_of_pruned_moment
    (S : Finset ι) (g : ι → G) (m k B K : ℕ) (hK : 0 < K)
    (hGroup : Fintype.card G < 2 ^ (k + 1)) (hSize : m + k * B ≤ S.card)
    (hGrowth : 2 * Fintype.card G < 2 ^ m)
    (hBudget : 2 * (K : ℝ) ^ 2 * (4 * Real.log (2 * (Fintype.card G : ℝ))) ≤ (B : ℝ))
    (hMoment : ∀ χ : AddChar (Additive G) ℂ, (∀ d : ℕ, 0 < d → d ≤ K → χ ^ d ≠ 1) →
      (∑ i ∈ S, ‖∑ j ∈ Finset.range K, χ (Additive.ofMul (g i)) ^ j‖ ^ 2) ≤
        (K : ℝ) ^ 2 * (m : ℝ) -
          2 * (K : ℝ) ^ 4 * (4 * Real.log (2 * (Fintype.card G : ℝ)))) :
    ∃ J : Finset ι, J ⊆ S ∧ J.Nonempty ∧ (∏ i ∈ J, g i) = 1 := by
  apply exists_neutral_subset_of_pruned_moment_supersets S g m k B K hK
    hGroup hSize hGrowth hBudget
  intro χ hχ
  exact ⟨S, fun i => χ (Additive.ofMul (g i)), Finset.Subset.rfl, fun _ _ => rfl, hMoment χ hχ⟩

set_option maxHeartbeats 1500000 in
theorem not_correct_bools_of_starter_pruned_moment {a : ℕ} {S : Finset ℕ}
    (ha : Nat.Prime a) (ha40 : a % 40 = 3) (haS : a ∉ S)
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 40 = 3 ∧ p - 1 ∣ a - 1 ∧ p + 1 ∣ a + 1)
    (g : ℕ → G) (φ : G →* (ZMod ((a ^ 2 - 1) / 2))ˣ)
    (hLabels : ∀ p ∈ S, (↑(φ (g p)) : ZMod ((a ^ 2 - 1) / 2)) = (p : ZMod ((a ^ 2 - 1) / 2)))
    (m k B K : ℕ) (hK : 0 < K)
    (hGroup : Fintype.card G < 2 ^ (k + 1)) (hSize : m + k * B ≤ S.card)
    (hGrowth : 2 * Fintype.card G < 2 ^ m)
    (hBudget : 2 * (K : ℝ) ^ 2 * (4 * Real.log (2 * (Fintype.card G : ℝ))) ≤ (B : ℝ))
    (hMoment : ∀ χ : AddChar (Additive G) ℂ, (∀ d : ℕ, 0 < d → d ≤ K → χ ^ d ≠ 1) →
      (∑ i ∈ S, ‖∑ j ∈ Finset.range K, χ (Additive.ofMul (g i)) ^ j‖ ^ 2) ≤
        (K : ℝ) ^ 2 * (m : ℝ) -
          2 * (K : ℝ) ^ 4 * (4 * Real.log (2 * (Fintype.card G : ℝ)))) :
    (¬ ∀ n, bpswWW n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswSW n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswWS n = true ↔ n.Prime) ∧
      (¬ ∀ n, bpswSS n = true ↔ n.Prime) := by
  obtain ⟨J, hJS, hJ, hNeutral⟩ :=
    exists_neutral_subset_of_pruned_moment S g m k B K hK hGroup hSize hGrowth hBudget hMoment
  let M := (a ^ 2 - 1) / 2
  let ρ : G →* ZMod M := (Units.coeHom (ZMod M)).comp φ
  have hReduce : ((∏ p ∈ J, p : ℕ) : ZMod M) = 1 := calc
    ((∏ p ∈ J, p : ℕ) : ZMod M) = ∏ p ∈ J, (p : ZMod M) := Nat.cast_prod (fun p : ℕ => p) J
    _ = ∏ p ∈ J, ρ (g p) := Finset.prod_congr rfl fun p hp => (hLabels p (hJS hp)).symm
    _ = ρ (∏ p ∈ J, g p) := (map_prod ρ g J).symm
    _ = 1 := by rw [hNeutral, map_one]
  have hResidue : (∏ p ∈ J, p) ≡ 1 [MOD M] :=
    (ZMod.natCast_eq_natCast_iff _ 1 M).mp (by simpa only [Nat.cast_one] using hReduce)
  obtain ⟨hOdd, hCard, hS⟩ := SimultaneousNeighbours.starter_neighbour_hypotheses ha ha40
    (fun h => haS (hJS h)) hJ (fun p hp => hPrime p (hJS hp)) hResidue
  have hN : a * (∏ p ∈ J, p) = ∏ p ∈ insert a J, p := by
    rw [Finset.prod_insert (fun h => haS (hJS h))]
  exact SimultaneousNeighbours.not_correct_bools_of_simultaneous_neighbours hN hOdd hCard hS

end BPSW.NeutralSubsetPruneMoment
end

/- Adapted from BPSW.WeakNeutralStarter in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.WeakNeutralStarter

set_option maxHeartbeats 1500000 in
theorem selfridge_character_of_congruence {n a : ℕ} (j : ℕ)
    (hn : Odd n) (ha : Odd a) (hFour : n ≡ a [MOD 4])
    (hD : n ≡ a [MOD (selfridgeD j).natAbs]) :
    jacobiSym (selfridgeD j) n = jacobiSym (selfridgeD j) a := by
  let d := (selfridgeD j).natAbs
  have hd : Odd d := by dsimp [d]; rw [selfridgeD_natAbs]; exact Nat.odd_iff.mpr (by omega)
  have hFourCast : (n : ZMod 4) = (a : ZMod 4) :=
    (ZMod.natCast_eq_natCast_iff n a 4).mpr hFour
  have hChi₄ : ZMod.χ₄ (n : ZMod 4) = ZMod.χ₄ (a : ZMod 4) :=
    congrArg ZMod.χ₄ hFourCast
  have hNum : jacobiSym (n : ℤ) d = jacobiSym (a : ℤ) d := by
    apply jacobiSym.mod_left'
    rw [← Int.natCast_mod, ← Int.natCast_mod]
    exact congrArg (fun x : ℕ => (x : ℤ)) hD
  have hAbs : jacobiSym (d : ℤ) n = jacobiSym (d : ℤ) a := by
    rw [jacobiSym.quadratic_reciprocity' hd hn, jacobiSym.quadratic_reciprocity' hd ha, hNum]
    unfold qrSign
    rw [hChi₄]
  rcases Int.natAbs_eq (selfridgeD j) with hPos | hNeg
  · rw [hPos]
    exact hAbs
  · rw [hNeg, neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.mul_left,
      jacobiSym.at_neg_one hn, jacobiSym.at_neg_one ha, hChi₄]
    exact congrArg (fun x : ℤ => ZMod.χ₄ (a : ZMod 4) * x) hAbs

set_option maxHeartbeats 1500000 in
private theorem input_guards_of_same_prefix {N k : ℕ} (hN : 3 ≤ N) (hOdd : Odd N)
    (hPrefix : ∀ j < k, jacobiSym (selfridgeD j) N = 1)
    (hFinal : jacobiSym (selfridgeD k) N = -1)
    (hQ : Nat.Coprime (selfridgeQ k).natAbs N) : InputGuards N k := by
  have hCore : SelectedCore N k :=
    ⟨hFinal, fun j hj => by rw [hPrefix j hj]; norm_num⟩
  refine ⟨hN, hOdd, selectedCore_input_ne_square hCore, ⟨hCore, ?_⟩, hQ⟩
  intro j hj
  have hNonzero : jacobiSym (selfridgeD j) N ≠ 0 := by
    rcases lt_or_eq_of_le hj with hj | rfl
    · rw [hPrefix j hj]
      norm_num
    · rw [hFinal]
      norm_num
  have hGcd : Int.gcd (selfridgeD j) N = 1 := by
    by_contra hBad
    exact hNonzero (jacobiSym.eq_zero_iff.mpr ⟨by omega, hBad⟩)
  have hNatGcd : (selfridgeD j).natAbs.gcd N = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hGcd
  unfold NoProperFactorAt
  rw [hNatGcd]
  omega

set_option maxHeartbeats 1500000 in
theorem weak_neutral_starter {a k M : ℕ} {J : Finset ℕ}
    (ha : Nat.Prime a) (haOdd : Odd a) (haJ : a ∉ J) (hJ : J.Nonempty)
    (hPrefix : ∀ j < k, jacobiSym (selfridgeD j) a = 1)
    (hFinal : jacobiSym (selfridgeD k) a = -1)
    (haQ : Nat.Coprime (selfridgeQ k).natAbs a)
    (hMinus : a - 1 ∣ M) (hPlus : a + 1 ∣ M) (hFour : 4 ∣ M)
    (hDisc : ∀ j ≤ k, (selfridgeD j).natAbs ∣ M)
    (hPrime : ∀ p ∈ J, p.Prime ∧ Odd p ∧ Nat.Coprime (selfridgeQ k).natAbs p)
    (h z : ℕ → ℕ)
    (hPeriods : ∀ p ∈ J, h p ∣ a - 1 ∧ z p ∣ a + 1 ∧ 0 < z p ∧
      (2 : ZMod p) ^ h p = 1 ∧ lucasU (1 : ZMod p) (selfridgeQ k : ZMod p) (z p) = 0)
    (hNeutral : (∏ p ∈ J, p) ≡ 1 [MOD M]) :
    let N := a * ∏ p ∈ J, p
    InputGuards N k ∧ bpswWW N = true ∧ ¬ N.Prime := by
  let P := ∏ p ∈ J, p
  let N := a * P
  change InputGuards N k ∧ bpswWW N = true ∧ ¬ N.Prime
  have hPPos : 0 < P := Finset.prod_pos (fun p hp => (hPrime p hp).1.pos)
  have hNPos : 0 < N := Nat.mul_pos ha.pos hPPos
  have hNThree : 3 ≤ N := by
    have hLe : a ≤ N := Nat.le_of_dvd hNPos (dvd_mul_right a P)
    have hTwo := ha.two_le
    have hOdd := Nat.odd_iff.mp haOdd
    omega
  have hPOdd : Odd P := Nat.coprime_two_left.mp
    (Nat.Coprime.prod_right (fun p hp => Nat.coprime_two_left.mpr (hPrime p hp).2.1))
  have hNOdd : Odd N := haOdd.mul hPOdd
  have hQ : Nat.Coprime (selfridgeQ k).natAbs N :=
    haQ.mul_right (Nat.Coprime.prod_right (fun p hp => (hPrime p hp).2.2))
  have hCong (m : ℕ) (hm : m ∣ M) : N ≡ a [MOD m] := by
    simpa only [N, P, mul_one] using (hNeutral.of_dvd hm).mul_left a
  have hSelect (j : ℕ) (hj : j ≤ k) :
      jacobiSym (selfridgeD j) N = jacobiSym (selfridgeD j) a :=
    selfridge_character_of_congruence j hNOdd haOdd (hCong 4 hFour)
      (hCong (selfridgeD j).natAbs (hDisc j hj))
  have hGuard : InputGuards N k := input_guards_of_same_prefix hNThree hNOdd
    (fun j hj => (hSelect j hj.le).trans (hPrefix j hj)) ((hSelect k le_rfl).trans hFinal) hQ
  have hMinusDiv : a - 1 ∣ N - 1 := by
    have hh := (hCong (a - 1) hMinus).sub hNPos ha.pos (Nat.ModEq.refl 1)
    exact (hh.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hPlusDiv : a + 1 ∣ N + 1 := by
    have hh := (hCong (a + 1) hPlus).add_right 1
    exact (hh.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hA2 : a ≠ 2 := by
    have hOdd := Nat.odd_iff.mp haOdd
    omega
  have hFac : N = ∏ p ∈ insert a J, p := by rw [Finset.prod_insert haJ]
  have hFacPrime (p : ℕ) (hp : p ∈ insert a J) : p.Prime := by
    rcases Finset.mem_insert.mp hp with rfl | hpJ
    · exact ha
    · exact (hPrime p hpJ).1
  have hLocal (p : ℕ) (hp : p ∈ insert a J) :
      ∃ (H Z : ℕ), H ∣ N - 1 ∧ Z ∣ N + 1 ∧ Odd p ∧
        Nat.Coprime (selfridgeQ k).natAbs p ∧
        (2 : ZMod p) ^ H = 1 ∧ lucasU (1 : ZMod p) (selfridgeQ k : ZMod p) Z = 0 := by
    rcases Finset.mem_insert.mp hp with hpA | hpJ
    · subst p
      have hJ' : jacobiSym (1 - 4 * selfridgeQ k) a = -1 := by
        rwa [selfridge_discriminant]
      exact ⟨a - 1, a + 1, hMinusDiv, hPlusDiv, haOdd, haQ, prime_implies_fermat2 ha hA2,
        prime_ordinaryLucas_of_jacobi ha hA2 (selfridgeQ k) hJ'⟩
    · obtain ⟨hH, hZ, _, hF, hL⟩ := hPeriods p hpJ
      exact ⟨h p, z p, hH.trans hMinusDiv, hZ.trans hPlusDiv, (hPrime p hpJ).2.1,
        (hPrime p hpJ).2.2, hF, hL⟩
  have hTransport (w : ℤ) (hw : ∀ p ∈ insert a J, (w : ZMod p) = 0) :
      (w : ZMod N) = 0 := hFac.symm ▸ intCast_zero_of_distinct_primes _ _ hFacPrime hw
  have hScalar : Fermat2 N := by
    have hZero : (((2 : ℤ) ^ (N - 1) - 1 : ℤ) : ZMod N) = 0 := by
      apply hTransport
      intro p hp
      obtain ⟨H, _, hDiv, _, _, _, hF, _⟩ := hLocal p hp
      push_cast
      apply sub_eq_zero.mpr
      exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hF).trans
        hDiv)
    push_cast at hZero
    exact sub_eq_zero.mp hZero
  have hLucas : OrdinaryLucas N 1 (selfridgeQ k : ZMod N) := by
    have hZero : ((lucasU (1 : ℤ) (selfridgeQ k) (N + 1) : ℤ) : ZMod N) = 0 := by
      apply hTransport
      intro p hp
      obtain ⟨_, Z, _, hDiv, hpOdd, hQp, _, hL⟩ := hLocal p hp
      rw [intCast_lucasU, Int.cast_one]
      have hTwo : IsUnit (2 : ZMod p) :=
        (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr hpOdd)
      have hUnit := intCast_isUnit_of_coprime (selfridgeQ k) p hQp
      have hRank := (lucasU_eq_zero_iff_rank_dvd _ _ hTwo hUnit Z).mp hL
      exact (lucasU_eq_zero_iff_rank_dvd _ _ hTwo hUnit _).mpr (hRank.trans hDiv)
    simpa only [intCast_lucasU, Int.cast_one, OrdinaryLucas] using hZero
  obtain ⟨p, hp⟩ := hJ
  have hpDiv : p ∣ P := Finset.dvd_prod_of_mem id hp
  have hPOne : 1 < P := (hPrime p hp).1.one_lt.trans_le (Nat.le_of_dvd hPPos hpDiv)
  refine ⟨hGuard, (bpswWW_spec N).mpr (Or.inr ⟨k, hGuard, hScalar, hLucas⟩), ?_⟩
  exact Nat.not_prime_mul ha.ne_one hPOne.ne'

variable {G : Type*} [CommGroup G] [Fintype G]

set_option maxHeartbeats 1500000 in
theorem weak_neutral_starter_of_pruned_moment {a k M : ℕ} {S : Finset ℕ}
    (ha : Nat.Prime a) (haOdd : Odd a) (haS : a ∉ S)
    (hPrefix : ∀ j < k, jacobiSym (selfridgeD j) a = 1)
    (hFinal : jacobiSym (selfridgeD k) a = -1)
    (haQ : Nat.Coprime (selfridgeQ k).natAbs a)
    (hMinus : a - 1 ∣ M) (hPlus : a + 1 ∣ M) (hFour : 4 ∣ M)
    (hDisc : ∀ j ≤ k, (selfridgeD j).natAbs ∣ M)
    (hPrime : ∀ p ∈ S, p.Prime ∧ Odd p ∧ Nat.Coprime (selfridgeQ k).natAbs p)
    (h z : ℕ → ℕ)
    (hPeriods : ∀ p ∈ S, h p ∣ a - 1 ∧ z p ∣ a + 1 ∧ 0 < z p ∧
      (2 : ZMod p) ^ h p = 1 ∧ lucasU (1 : ZMod p) (selfridgeQ k : ZMod p) (z p) = 0)
    (g : ℕ → G) (φ : G →* (ZMod M)ˣ)
    (hLabels : ∀ p ∈ S, (↑(φ (g p)) : ZMod M) = (p : ZMod M))
    (m t B K : ℕ) (hK : 0 < K)
    (hGroup : Fintype.card G < 2 ^ (t + 1)) (hSize : m + t * B ≤ S.card)
    (hGrowth : 2 * Fintype.card G < 2 ^ m)
    (hBudget : 2 * (K : ℝ) ^ 2 * (4 * Real.log (2 * (Fintype.card G : ℝ))) ≤ (B : ℝ))
    (hMoment : ∀ χ : AddChar (Additive G) ℂ, (∀ d : ℕ, 0 < d → d ≤ K → χ ^ d ≠ 1) →
      (∑ i ∈ S, ‖∑ j ∈ Finset.range K, χ (Additive.ofMul (g i)) ^ j‖ ^ 2) ≤
        (K : ℝ) ^ 2 * (m : ℝ) -
          2 * (K : ℝ) ^ 4 * (4 * Real.log (2 * (Fintype.card G : ℝ)))) :
    ∃ J : Finset ℕ, J ⊆ S ∧ J.Nonempty ∧ (∏ p ∈ J, p) ≡ 1 [MOD M] ∧
      let N := a * ∏ p ∈ J, p
      InputGuards N k ∧ bpswWW N = true ∧ ¬ N.Prime := by
  obtain ⟨J, hJS, hJ, hNeutral⟩ := NeutralSubsetPruneMoment.exists_neutral_subset_of_pruned_moment
    S g m t B K hK hGroup hSize hGrowth hBudget hMoment
  let ρ : G →* ZMod M := (Units.coeHom (ZMod M)).comp φ
  have hReduce : ((∏ p ∈ J, p : ℕ) : ZMod M) = 1 := calc
    ((∏ p ∈ J, p : ℕ) : ZMod M) = ∏ p ∈ J, (p : ZMod M) := Nat.cast_prod (fun p : ℕ => p) J
    _ = ∏ p ∈ J, ρ (g p) := Finset.prod_congr rfl fun p hp => (hLabels p (hJS hp)).symm
    _ = ρ (∏ p ∈ J, g p) := (map_prod ρ g J).symm
    _ = 1 := by rw [hNeutral, map_one]
  have hResidue : (∏ p ∈ J, p) ≡ 1 [MOD M] :=
    (ZMod.natCast_eq_natCast_iff _ 1 M).mp (by simpa only [Nat.cast_one] using hReduce)
  exact ⟨J, hJS, hJ, hResidue, weak_neutral_starter ha haOdd (fun h => haS (hJS h)) hJ
    hPrefix hFinal haQ hMinus hPlus hFour hDisc (fun p hp => hPrime p (hJS hp))
    h z (fun p hp => hPeriods p (hJS hp)) hResidue⟩

end BPSW.WeakNeutralStarter
end

/- Adapted from BPSW.StrongNeutralStarter in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.StrongNeutralStarter

set_option maxHeartbeats 1500000 in
private theorem odd_parts_of_dvd {i s c d : ℕ} (hc : Odd c) (hd : Odd d)
    (hDiv : 2 ^ i * c ∣ 2 ^ s * d) : i ≤ s ∧ ∃ q : ℕ, Odd q ∧ d = c * q := by
  constructor
  · by_contra! h
    have hTwo : 2 ^ (s + 1) ∣ 2 ^ s * d :=
      (pow_dvd_pow 2 (show s + 1 ≤ i by omega)).trans ((dvd_mul_right _ _).trans hDiv)
    rw [pow_succ] at hTwo
    have hdTwo := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2 ^ s) hTwo
    exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr hdTwo)
  · have hcDiv : c ∣ 2 ^ s * d := (dvd_mul_left _ _).trans hDiv
    obtain ⟨q, hq⟩ := (hc.coprime_two_right.pow_right s).dvd_of_dvd_mul_left hcDiv
    exact ⟨q, (Nat.odd_mul.mp (hq ▸ hd)).2, hq⟩

set_option maxHeartbeats 1500000 in
private theorem two_pow_mul_eq_double {i d : ℕ} (hi : 0 < i) :
    2 ^ i * d = (2 ^ (i - 1) * d) * 2 := by
  rw [Nat.mul_right_comm (2 ^ (i - 1)) d 2, ← pow_succ, Nat.sub_add_cancel hi]

set_option maxHeartbeats 1500000 in
private theorem local_annihilators_of_stages {p i j d e : ℕ} {Q : ℤ}
    (hpOdd : Odd p) (hQp : Nat.Coprime Q.natAbs p)
    (hMR : if i = 0 then (2 : ZMod p) ^ d = 1 else (2 : ZMod p) ^ (2 ^ (i - 1) * d) = -1)
    (hLucas : if j = 0 then lucasU (1 : ZMod p) (Q : ZMod p) e = 0
      else lucasV (1 : ZMod p) (Q : ZMod p) (2 ^ (j - 1) * e) = 0) :
    (2 : ZMod p) ^ (2 ^ i * d) = 1 ∧ lucasU (1 : ZMod p) (Q : ZMod p) (2 ^ j * e) = 0 := by
  constructor
  · by_cases hi : i = 0
    · simpa only [hi, if_pos, pow_zero, one_mul] using hMR
    · rw [if_neg hi] at hMR
      rw [two_pow_mul_eq_double (Nat.pos_of_ne_zero hi), pow_mul, hMR]
      ring
  · by_cases hj : j = 0
    · simpa only [hj, if_pos, pow_zero, one_mul] using hLucas
    · rw [if_neg hj] at hLucas
      have hTwo : IsUnit (2 : ZMod p) :=
        (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr hpOdd)
      have hUnit := intCast_isUnit_of_coprime Q p hQp
      have hPow := (lucasV_eq_zero_iff_ratio_pow_eq_neg_one _ _ hUnit _).mp hLucas
      apply (lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hTwo hUnit _).mpr
      rw [two_pow_mul_eq_double (Nat.pos_of_ne_zero hj), pow_mul, hPow,
        pow_two, neg_mul_neg, one_mul]

set_option maxHeartbeats 1500000 in
theorem strong_components_of_common_local_stages
    {N i j : ℕ} {Q : ℤ} {S : Finset ℕ} (D E : ℕ → ℕ)
    (hN : N = ∏ p ∈ S, p) (hNOne : 1 < N) (hS : S.Nonempty)
    (hPrime : ∀ p ∈ S, p.Prime ∧ Odd p ∧ Nat.Coprime Q.natAbs p)
    (hPeriods : ∀ p ∈ S, Odd (D p) ∧ Odd (E p) ∧
      2 ^ i * D p ∣ N - 1 ∧ 2 ^ j * E p ∣ N + 1)
    (hMR : ∀ p ∈ S, if i = 0 then (2 : ZMod p) ^ D p = 1
      else (2 : ZMod p) ^ (2 ^ (i - 1) * D p) = -1)
    (hLucas : ∀ p ∈ S, if j = 0 then lucasU (1 : ZMod p) (Q : ZMod p) (E p) = 0
      else lucasV (1 : ZMod p) (Q : ZMod p) (2 ^ (j - 1) * E p) = 0) :
    StrongMR2 N ∧ StrongLucas N 1 (Q : ZMod N) := by
  obtain ⟨s, d, hd, hMinus⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : N - 1 ≠ 0)
  obtain ⟨t, e, he, hPlus⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : N + 1 ≠ 0)
  have hDFactor (p : ℕ) (hp : p ∈ S) : i ≤ s ∧ ∃ q : ℕ, Odd q ∧ d = D p * q := by
    obtain ⟨hD, _, hDiv, _⟩ := hPeriods p hp
    rw [hMinus] at hDiv
    exact odd_parts_of_dvd hD hd hDiv
  have hEFactor (p : ℕ) (hp : p ∈ S) : j ≤ t ∧ ∃ q : ℕ, Odd q ∧ e = E p * q := by
    obtain ⟨_, hE, _, hDiv⟩ := hPeriods p hp
    rw [hPlus] at hDiv
    exact odd_parts_of_dvd hE he hDiv
  obtain ⟨p₀, hp₀⟩ := hS
  have hiS := (hDFactor p₀ hp₀).1
  have hjT := (hEFactor p₀ hp₀).1
  have hCast (w : ℤ) (hw : ∀ p ∈ S, (w : ZMod p) = 0) : (w : ZMod N) = 0 :=
    hN.symm ▸ intCast_zero_of_distinct_primes S w (fun p hp => (hPrime p hp).1) hw
  refine ⟨⟨s, d, hMinus, hd, ?_⟩, ⟨t, e, hPlus, he, ?_⟩⟩
  · by_cases hi : i = 0
    · left
      apply sub_eq_zero.mp
      have hZero : (((2 : ℤ) ^ d - 1 : ℤ) : ZMod N) = 0 := by
        apply hCast
        intro p hp
        obtain ⟨q, _, hq⟩ := (hDFactor p hp).2
        have hLocal := hMR p hp
        rw [if_pos hi] at hLocal
        push_cast
        rw [hq, pow_mul, hLocal, one_pow, sub_self]
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using hZero
    · refine Or.inr ⟨i - 1, by omega, ?_⟩
      apply eq_neg_iff_add_eq_zero.mpr
      have hZero : (((2 : ℤ) ^ (2 ^ (i - 1) * d) + 1 : ℤ) : ZMod N) = 0 := by
        apply hCast
        intro p hp
        obtain ⟨q, hqOdd, hq⟩ := (hDFactor p hp).2
        have hLocal := hMR p hp
        rw [if_neg hi] at hLocal
        push_cast
        rw [hq, ← Nat.mul_assoc, pow_mul, hLocal, hqOdd.neg_one_pow, neg_add_cancel]
      simpa only [Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using hZero
  · by_cases hj : j = 0
    · left
      have hZero : ((lucasU (1 : ℤ) Q e : ℤ) : ZMod N) = 0 := by
        apply hCast
        intro p hp
        obtain ⟨q, _, hq⟩ := (hEFactor p hp).2
        have hTwo : IsUnit (2 : ZMod p) :=
          (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr (hPrime p hp).2.1)
        have hUnit := intCast_isUnit_of_coprime Q p (hPrime p hp).2.2
        have hLocal := hLucas p hp
        rw [if_pos hj] at hLocal
        have hPow := (lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hTwo hUnit _).mp hLocal
        rw [intCast_lucasU, Int.cast_one]
        apply (lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hTwo hUnit _).mpr
        rw [hq, pow_mul, hPow, one_pow]
      simpa only [intCast_lucasU, Int.cast_one] using hZero
    · refine Or.inr ⟨j - 1, by omega, ?_⟩
      have hZero : ((lucasV (1 : ℤ) Q (2 ^ (j - 1) * e) : ℤ) : ZMod N) = 0 := by
        apply hCast
        intro p hp
        obtain ⟨q, hqOdd, hq⟩ := (hEFactor p hp).2
        have hUnit := intCast_isUnit_of_coprime Q p (hPrime p hp).2.2
        have hLocal := hLucas p hp
        rw [if_neg hj] at hLocal
        have hPow := (lucasV_eq_zero_iff_ratio_pow_eq_neg_one _ _ hUnit _).mp hLocal
        rw [intCast_lucasV, Int.cast_one]
        apply (lucasV_eq_zero_iff_ratio_pow_eq_neg_one _ _ hUnit _).mpr
        rw [hq, ← Nat.mul_assoc, pow_mul, hPow, hqOdd.neg_one_pow]
      simpa only [intCast_lucasV, Int.cast_one] using hZero

set_option maxHeartbeats 1500000 in
theorem strong_neutral_starter {a k M i j : ℕ} {J : Finset ℕ}
    (ha : Nat.Prime a) (haOdd : Odd a) (haJ : a ∉ J) (hJ : J.Nonempty)
    (hPrefix : ∀ l < k, jacobiSym (selfridgeD l) a = 1)
    (hFinal : jacobiSym (selfridgeD k) a = -1)
    (haQ : Nat.Coprime (selfridgeQ k).natAbs a)
    (hMinus : a - 1 ∣ M) (hPlus : a + 1 ∣ M) (hFour : 4 ∣ M)
    (hDisc : ∀ l ≤ k, (selfridgeD l).natAbs ∣ M)
    (hPrime : ∀ p ∈ J, p.Prime ∧ Odd p ∧ Nat.Coprime (selfridgeQ k).natAbs p)
    (D E : ℕ → ℕ)
    (hPeriods : ∀ p ∈ insert a J, Odd (D p) ∧ Odd (E p) ∧
      2 ^ i * D p ∣ a - 1 ∧ 2 ^ j * E p ∣ a + 1)
    (hMR : ∀ p ∈ insert a J, if i = 0 then (2 : ZMod p) ^ D p = 1
      else (2 : ZMod p) ^ (2 ^ (i - 1) * D p) = -1)
    (hLucas : ∀ p ∈ insert a J, if j = 0 then lucasU (1 : ZMod p) (selfridgeQ k : ZMod p) (E p) = 0
      else lucasV (1 : ZMod p) (selfridgeQ k : ZMod p) (2 ^ (j - 1) * E p) = 0)
    (hNeutral : (∏ p ∈ J, p) ≡ 1 [MOD M]) :
    let N := a * ∏ p ∈ J, p
    InputGuards N k ∧ bpswSS N = true ∧ ¬ N.Prime := by
  let N := a * ∏ p ∈ J, p
  change InputGuards N k ∧ bpswSS N = true ∧ ¬ N.Prime
  have hWeakPeriods (p : ℕ) (hp : p ∈ J) :
      2 ^ i * D p ∣ a - 1 ∧ 2 ^ j * E p ∣ a + 1 ∧ 0 < 2 ^ j * E p ∧
        (2 : ZMod p) ^ (2 ^ i * D p) = 1 ∧
          lucasU (1 : ZMod p) (selfridgeQ k : ZMod p) (2 ^ j * E p) = 0 := by
    have hp' : p ∈ insert a J := Finset.mem_insert_of_mem hp
    obtain ⟨_, hEOdd, hD, hE⟩ := hPeriods p hp'
    have hEPos : 0 < E p := hEOdd.pos
    exact ⟨hD, hE, by positivity, local_annihilators_of_stages (hPrime p hp).2.1
      (hPrime p hp).2.2 (hMR p hp') (hLucas p hp')⟩
  obtain ⟨hGuard, _, hComposite⟩ := WeakNeutralStarter.weak_neutral_starter
    ha haOdd haJ hJ hPrefix hFinal haQ hMinus hPlus hFour hDisc hPrime
    (fun p => 2 ^ i * D p) (fun p => 2 ^ j * E p) hWeakPeriods hNeutral
  have hNOne : 1 < N := by have := hGuard.1; omega
  have hNPos : 0 < N := by omega
  have hCong (m : ℕ) (hm : m ∣ M) : N ≡ a [MOD m] := by
    simpa only [N, mul_one] using (hNeutral.of_dvd hm).mul_left a
  have hMinusDiv : a - 1 ∣ N - 1 := by
    have hh := (hCong (a - 1) hMinus).sub hNPos ha.pos (Nat.ModEq.refl 1)
    exact (hh.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hPlusDiv : a + 1 ∣ N + 1 := by
    have hh := (hCong (a + 1) hPlus).add_right 1
    exact (hh.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hFac : N = ∏ p ∈ insert a J, p := by simp only [N, Finset.prod_insert haJ]
  have hFacPrime (p : ℕ) (hp : p ∈ insert a J) :
      p.Prime ∧ Odd p ∧ Nat.Coprime (selfridgeQ k).natAbs p := by
    rcases Finset.mem_insert.mp hp with rfl | hpJ
    · exact ⟨ha, haOdd, haQ⟩
    · exact hPrime p hpJ
  have hFacPeriods (p : ℕ) (hp : p ∈ insert a J) : Odd (D p) ∧ Odd (E p) ∧
      2 ^ i * D p ∣ N - 1 ∧ 2 ^ j * E p ∣ N + 1 := by
    obtain ⟨hDOdd, hEOdd, hD, hE⟩ := hPeriods p hp
    exact ⟨hDOdd, hEOdd, hD.trans hMinusDiv, hE.trans hPlusDiv⟩
  obtain ⟨hStrongMR, hStrongLucas⟩ := strong_components_of_common_local_stages D E hFac hNOne
    (Finset.insert_nonempty _ _) hFacPrime hFacPeriods hMR hLucas
  exact ⟨hGuard, (bpswSS_spec N).mpr (Or.inr ⟨k, hGuard, hStrongMR, hStrongLucas⟩), hComposite⟩

end BPSW.StrongNeutralStarter
end

/- Adapted from BPSW.SharedNeighbourStarter in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.SharedNeighbourStarter

set_option maxHeartbeats 1500000 in
private theorem negative_power_at_odd_index {R : Type*} [Monoid R] [HasDistribNeg R]
    (g : R) {m c d : ℕ} (hd : Odd d) (hNe : (-1 : R) ≠ 1)
    (hKnown : g ^ (m * c) = -1) (hSquare : (g ^ (m * d)) ^ 2 = 1) :
    g ^ (m * d) = -1 := by
  have hFirstNe : g ^ (m * d) ≠ 1 := by
    intro hOne
    have h := congrArg (fun x : R => x ^ c) hOne
    rw [← pow_mul, show m * d * c = m * c * d by ring, pow_mul,
      hKnown, hd.neg_one_pow, one_pow] at h
    exact hNe h
  have hKnownSquare : (g ^ (m * c)) ^ 2 = 1 := by
    rw [hKnown, pow_two, neg_mul_neg, one_mul]
  exact (pow_involution_unique g (m * d) (m * c) hSquare hFirstNe
    hKnownSquare (fun h => hNe (hKnown.symm.trans h))).trans hKnown

set_option maxHeartbeats 1500000 in
private theorem prime_two_half_power {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) :
    (2 : ZMod p) ^ ((p - 1) / 2) = -1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  have hChar : jacobiSym 2 p = -1 := by
    rw [jacobiSym.at_two hpOdd, ZMod.χ₈_nat_eq_if_mod_eight, hp8, Nat.odd_iff.mp hpOdd]
    norm_num
  have hEuler := legendreSym.eq_pow p 2
  rw [jacobiSym.legendreSym.to_jacobiSym, hChar] at hEuler
  rw [show (p - 1) / 2 = p / 2 by omega]
  simpa only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] using hEuler.symm

set_option maxHeartbeats 1500000 in
private theorem prime_ratio_half_power {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hpChar : jacobiSym 5 p = -1) (hQp : (-1 : ℤ).natAbs.Coprime p) :
    lucasRatio (1 : ZMod p) ((-1 : ℤ) : ZMod p)
        (intCast_isUnit_of_coprime (-1) p hQp) ^ ((p + 1) / 2) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have hJ : jacobiSym (1 - 4 * (-1)) p = -1 := by simpa using hpChar
  have hChar : jacobiSym (-1) p = -1 := by
    rw [jacobiSym.at_neg_one (hp.odd_of_ne_two hp2), ZMod.χ₄_nat_three_mod_four (by omega)]
  apply Units.ext
  simpa only [hChar, Int.cast_neg, Int.cast_one, map_neg, map_one,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using
    prime_lucasRatio_half_inert hp hp2 (-1) hQp hJ

set_option maxHeartbeats 1500000 in
theorem prime_strong_stages_of_local_weak {p N : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 3) (hpChar : jacobiSym 5 p = -1) (hN8 : N % 8 = 3)
    (hF : (2 : ZMod p) ^ (N - 1) = 1)
    (hL : lucasU (1 : ZMod p) (-1) (N + 1) = 0) :
    (2 : ZMod p) ^ ((N - 1) / 2) = -1 ∧ lucasV (1 : ZMod p) (-1) ((N + 1) / 2) = 0 := by
  letI : Fact (2 < p) := ⟨by omega⟩
  have hd : Odd ((N - 1) / 2) := Nat.odd_iff.mpr (by omega)
  have he : Odd ((N + 1) / 4) := Nat.odd_iff.mpr (by omega)
  have hNd : (N - 1) / 2 * 2 = N - 1 := by omega
  have hNe : (N + 1) / 2 * 2 = N + 1 := by omega
  constructor
  · have hKnown : (2 : ZMod p) ^ (1 * ((p - 1) / 2)) = -1 := by
      simpa only [one_mul] using prime_two_half_power hp hp8
    have hSqu : ((2 : ZMod p) ^ (1 * ((N - 1) / 2))) ^ 2 = 1 := by
      rw [one_mul, ← pow_mul, hNd]
      exact hF
    simpa only [one_mul] using
      negative_power_at_odd_index (2 : ZMod p) hd ZMod.neg_one_ne_one hKnown hSqu
  · let Q : ℤ := -1
    have hQp : Q.natAbs.Coprime p := by simp [Q]
    let A := QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1
    have hu := intCast_isUnit_of_coprime Q p hQp
    let g : Aˣ := lucasRatio (1 : ZMod p) (Q : ZMod p) hu
    have hTwo : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega)))
    have hNeg : (-1 : Aˣ) ≠ 1 := by
      intro h
      have hre := congrArg (fun x : Aˣ => (x : A).re) h
      change (-1 : ZMod p) = 1 at hre
      exact ZMod.neg_one_ne_one hre
    have hKnown : g ^ (2 * ((p + 1) / 4)) = -1 := by
      rw [show 2 * ((p + 1) / 4) = (p + 1) / 2 by omega]
      exact prime_ratio_half_power hp hp8 hpChar hQp
    have hPow : g ^ (N + 1) = 1 :=
      (lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hTwo hu _).mp
        (by simpa only [Q, Int.cast_neg, Int.cast_one] using hL)
    have hIdx : 2 * ((N + 1) / 4) = (N + 1) / 2 := by omega
    have hSqu : (g ^ (2 * ((N + 1) / 4))) ^ 2 = 1 := by rw [hIdx, ← pow_mul, hNe, hPow]
    have hResult := negative_power_at_odd_index g he hNeg hKnown hSqu
    rw [hIdx] at hResult
    have hh := (lucasV_eq_zero_iff_ratio_pow_eq_neg_one _ _ hu _).mpr hResult
    simpa only [Q, Int.cast_neg, Int.cast_one] using hh

set_option maxHeartbeats 1500000 in
theorem local_weak_at_prime_iff_cofactor_index {a P : ℕ}
    (ha : a.Prime) (haOdd : Odd a) (haChar : jacobiSym 5 a = -1) (hP : 0 < P) :
    ((2 : ZMod a) ^ (a * P - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (a * P + 1) = 0) ↔
      ((2 : ZMod a) ^ (P - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (P - 1) = 0) := by
  have ha2 := haOdd.ne_two_of_dvd_nat (dvd_refl a)
  have hScalar : (2 : ZMod a) ^ (a * P - 1) = (2 : ZMod a) ^ (P - 1) := by
    have hSplit : a * P = (a - 1) * P + P := calc
      a * P = (a - 1 + 1) * P := by rw [Nat.sub_add_cancel ha.one_le]
      _ = _ := by ring
    have hExp : a * P - 1 = (a - 1) * P + (P - 1) := by omega
    have hF : (2 : ZMod a) ^ (a - 1) = 1 := prime_implies_fermat2 ha ha2
    rw [hExp, pow_add, pow_mul _ (a - 1), hF, one_pow, one_mul]
  have hTwo : IsUnit (2 : ZMod a) := (ZMod.isUnit_iff_coprime 2 a).mpr (Nat.coprime_two_left.mpr haOdd)
  have hUnit : IsUnit (-1 : ZMod a) := isUnit_one.neg
  let g := lucasRatio (1 : ZMod a) (-1) hUnit
  have hChar : jacobiSym (1 - 4 * (-1)) a = -1 := by simpa using haChar
  have hOrd : lucasU (1 : ZMod a) (-1) (a + 1) = 0 := by
    simpa only [OrdinaryLucas, Int.cast_neg, Int.cast_one] using
      prime_ordinaryLucas_of_jacobi ha ha2 (-1) hChar
  have hPow : g ^ (a + 1) = 1 :=
    (lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hTwo hUnit _).mp hOrd
  have hSplit : (a + 1) * P = a * P + P := by ring
  have hExp : (a * P + 1) + (P - 1) = (a + 1) * P := by omega
  have hBoth : g ^ (a * P + 1) * g ^ (P - 1) = 1 := by
    rw [← pow_add, hExp, pow_mul, hPow, one_pow]
  rw [hScalar, lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hTwo hUnit,
    lucasU_eq_zero_iff_ratio_pow_eq_one _ _ hTwo hUnit]
  change ((2 : ZMod a) ^ (P - 1) = 1 ∧ g ^ (a * P + 1) = 1) ↔
    ((2 : ZMod a) ^ (P - 1) = 1 ∧ g ^ (P - 1) = 1)
  exact and_congr_right (fun _ => ⟨fun hh => by rwa [hh, one_mul] at hBoth,
    fun hh => by rwa [hh, mul_one] at hBoth⟩)

set_option maxHeartbeats 1500000 in
theorem shared_neighbour_starter_iff_at_prime {a : ℕ} {J : Finset ℕ}
    (ha : a.Prime) (ha5 : 5 < a) (ha8 : a % 8 = 3) (haChar : jacobiSym 5 a = -1)
    (haJ : a ∉ J) (hJ : J.Nonempty)
    (hPrime : ∀ p ∈ J, p.Prime ∧ 5 < p ∧ p % 8 = 3 ∧ jacobiSym 5 p = -1)
    (hResidue : (∏ p ∈ J, p) ≡ 1 [MOD 40])
    (hNeighbours : ∀ p ∈ J, p - 1 ∣ a * (∏ q ∈ J, q) - 1 ∧
      p + 1 ∣ a * (∏ q ∈ J, q) + 1) :
    let N := a * ∏ p ∈ J, p
    InputGuards N 0 ∧ ¬ N.Prime ∧ (bpswSS N = true ↔ bpswWW N = true) ∧
      (bpswWW N = true ↔ (2 : ZMod a) ^ (N - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (N + 1) = 0) := by
  let P := ∏ p ∈ J, p
  let N := a * P
  change InputGuards N 0 ∧ ¬ N.Prime ∧ (bpswSS N = true ↔ bpswWW N = true) ∧
    (bpswWW N = true ↔ (2 : ZMod a) ^ (N - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (N + 1) = 0)
  have hP : 0 < P := Finset.prod_pos (fun p hp => (hPrime p hp).1.pos)
  have hNPos : 0 < N := Nat.mul_pos ha.pos hP
  have haN : a ∣ N := dvd_mul_right a P
  have hN3 : 3 ≤ N := (by omega : 3 ≤ a).trans (Nat.le_of_dvd hNPos haN)
  have hMod40 : N ≡ a [MOD 40] := by simpa only [N, P, mul_one] using hResidue.mul_left a
  have hN8 : N % 8 = 3 :=
    (show N % 8 = a % 8 from hMod40.of_dvd (by decide : 8 ∣ 40)).trans ha8
  have hNOdd : Odd N := Nat.odd_iff.mpr (by omega)
  have hZeroD : selfridgeD 0 = 5 := by decide
  have hZeroQ : selfridgeQ 0 = -1 := by decide
  have hSame := WeakNeutralStarter.selfridge_character_of_congruence 0 hNOdd
    (Nat.odd_iff.mpr (by omega : a % 2 = 1)) (hMod40.of_dvd (by decide))
    (hMod40.of_dvd (by decide))
  have hNChar : jacobiSym 5 N = -1 := by
    rw [hZeroD] at hSame
    exact hSame.trans haChar
  have hGuard := d5_inputGuards_of_jacobi_neg_one hN3 hNOdd hNChar
  have hFac : N = ∏ p ∈ insert a J, p := by rw [Finset.prod_insert haJ]
  have hPrimeAll (p : ℕ) (hp : p ∈ insert a J) : p.Prime ∧ p % 8 = 3 ∧ jacobiSym 5 p = -1 := by
    rcases Finset.mem_insert.mp hp with rfl | hpJ
    · exact ⟨ha, ha8, haChar⟩
    · exact ⟨(hPrime p hpJ).1, (hPrime p hpJ).2.2.1, (hPrime p hpJ).2.2.2⟩
  have hComposite : ¬ N.Prime := by
    rw [hFac]
    apply distinct_prime_product_not_prime _ (fun p hp => (hPrimeAll p hp).1)
    rw [Finset.card_insert_of_notMem haJ]
    have := Finset.card_pos.mpr hJ
    omega
  have hWWLocal (hWW : bpswWW N = true) :
      (2 : ZMod a) ^ (N - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (N + 1) = 0 := by
    rcases (bpswWW_spec N).mp hWW with hTwo | ⟨l, hGuard', hF, hL⟩
    · omega
    · have hSel : l = 0 := selected_unique hGuard'.2.2.2.1 hGuard.2.2.2.1
      subst l
      have hF' := congrArg (ZMod.castHom haN (ZMod a)) hF
      have hL' : lucasU (1 : ZMod N) (-1) (N + 1) = 0 := by
        simpa only [OrdinaryLucas, hZeroQ, Int.cast_neg, Int.cast_one] using hL
      have hL'' := congrArg (ZMod.castHom haN (ZMod a)) hL'
      exact ⟨by simpa only [map_pow, map_ofNat, map_one] using hF',
        by simpa only [map_lucasU, map_one, map_neg, map_zero] using hL''⟩
  have hLocalSS
      (hLocal : (2 : ZMod a) ^ (N - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (N + 1) = 0) :
      bpswSS N = true := by
    have hStages (p : ℕ) (hp : p ∈ insert a J) :
        (2 : ZMod p) ^ ((N - 1) / 2) = -1 ∧ lucasV (1 : ZMod p) (-1) ((N + 1) / 2) = 0 := by
      obtain ⟨hpPrime, hp8, hpChar⟩ := hPrimeAll p hp
      apply prime_strong_stages_of_local_weak hpPrime hp8 hpChar hN8
      · rcases Finset.mem_insert.mp hp with hpA | hpJ
        · subst p
          exact hLocal.1
        · obtain ⟨r, hr⟩ := (hNeighbours p hpJ).1
          have hp2 : p ≠ 2 := by omega
          have hF : (2 : ZMod p) ^ (p - 1) = 1 := prime_implies_fermat2 hpPrime hp2
          rw [hr, pow_mul, hF, one_pow]
      · rcases Finset.mem_insert.mp hp with hpA | hpJ
        · subst p
          exact hLocal.2
        · have hp2 : p ≠ 2 := by omega
          have hJ' : jacobiSym (1 - 4 * (-1)) p = -1 := by simpa using hpChar
          have hU : lucasU (1 : ZMod p) (-1) (p + 1) = 0 := by
            simpa only [OrdinaryLucas, Int.cast_neg, Int.cast_one] using
              prime_ordinaryLucas_of_jacobi hpPrime hp2 (-1) hJ'
          have hTwo : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr
            (Nat.coprime_two_left.mpr (hpPrime.odd_of_ne_two hp2))
          have hUnit : IsUnit (-1 : ZMod p) := isUnit_one.neg
          have hRank := (lucasU_eq_zero_iff_rank_dvd _ _ hTwo hUnit _).mp hU
          exact (lucasU_eq_zero_iff_rank_dvd _ _ hTwo hUnit _).mpr
            (hRank.trans (hNeighbours p hpJ).2)
    obtain ⟨hMR, hLucas⟩ := StrongNeutralStarter.strong_components_of_common_local_stages
      (i := 1) (j := 2) (Q := -1) (fun _ => (N - 1) / 2) (fun _ => (N + 1) / 4)
      hFac (by omega) (Finset.insert_nonempty _ _)
      (fun p hp => ⟨(hPrimeAll p hp).1, Nat.odd_iff.mpr (by have := (hPrimeAll p hp).2.1; omega),
        by simp⟩)
      (fun _ _ => ⟨Nat.odd_iff.mpr (by omega), Nat.odd_iff.mpr (by omega),
        by norm_num only [pow_one]; rw [show 2 * ((N - 1) / 2) = N - 1 by omega],
        by norm_num only [show (2 : ℕ) ^ 2 = 4 by decide];
           rw [show 4 * ((N + 1) / 4) = N + 1 by omega]⟩)
      (fun p hp => by simpa only [show (1 : ℕ) ≠ 0 by decide, if_false,
        Nat.sub_self, pow_zero, one_mul] using (hStages p hp).1)
      (fun p hp => by simpa only [show (2 : ℕ) ≠ 0 by decide, if_false,
        show (2 : ℕ) - 1 = 1 by decide, pow_one, Int.cast_neg, Int.cast_one,
        show 2 * ((N + 1) / 4) = (N + 1) / 2 by omega] using (hStages p hp).2)
    exact (bpswSS_spec N).mpr (Or.inr ⟨0, hGuard, hMR, by simpa only [hZeroQ] using hLucas⟩)
  have hSSWW (hSS : bpswSS N = true) : bpswWW N = true :=
    (bpswWW_spec N).mpr (acceptsSS_implies_WW ((bpswSS_spec N).mp hSS))
  exact ⟨hGuard, hComposite, ⟨hSSWW, fun h => hLocalSS (hWWLocal h)⟩,
    ⟨hWWLocal, fun h => hSSWW (hLocalSS h)⟩⟩

set_option maxHeartbeats 1500000 in
theorem shared_neighbour_starter_iff_cofactor_index {a : ℕ} {J : Finset ℕ}
    (ha : a.Prime) (ha5 : 5 < a) (ha8 : a % 8 = 3) (haChar : jacobiSym 5 a = -1)
    (haJ : a ∉ J) (hJ : J.Nonempty)
    (hPrime : ∀ p ∈ J, p.Prime ∧ 5 < p ∧ p % 8 = 3 ∧ jacobiSym 5 p = -1)
    (hResidue : (∏ p ∈ J, p) ≡ 1 [MOD 40])
    (hNeighbours : ∀ p ∈ J, p - 1 ∣ a * (∏ q ∈ J, q) - 1 ∧
      p + 1 ∣ a * (∏ q ∈ J, q) + 1) :
    let P := ∏ p ∈ J, p
    let N := a * P
    InputGuards N 0 ∧ ¬ N.Prime ∧ (bpswSS N = true ↔ bpswWW N = true) ∧
      (bpswWW N = true ↔ (2 : ZMod a) ^ (P - 1) = 1 ∧ lucasU (1 : ZMod a) (-1) (P - 1) = 0) := by
  obtain ⟨hGuard, hComposite, hSSWW, hLocal⟩ := shared_neighbour_starter_iff_at_prime
    ha ha5 ha8 haChar haJ hJ hPrime hResidue hNeighbours
  exact ⟨hGuard, hComposite, hSSWW, hLocal.trans (local_weak_at_prime_iff_cofactor_index
    ha (Nat.odd_iff.mpr (by omega)) haChar (Finset.prod_pos (fun p hp => (hPrime p hp).1.pos)))⟩

end BPSW.SharedNeighbourStarter
end

/- Adapted from BPSW.JointTargetFourier in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.JointTargetFourier

variable {ι κ G : Type*} [CommGroup G]

set_option maxHeartbeats 1500000 in
noncomputable def targetFourierTerm (S : Finset ι) (T : Finset κ)
    (g : ι → G) (h : κ → G) (target : G) (χ : AddChar (Additive G) ℂ) : ℂ :=
  χ (Additive.ofMul target⁻¹) * (∑ s ∈ S, χ (Additive.ofMul (g s))) *
    (∑ u ∈ T, χ (Additive.ofMul (h u)))

set_option maxHeartbeats 1500000 in
noncomputable def targetPairCount (S : Finset ι) (T : Finset κ)
    (g : ι → G) (h : κ → G) (target : G) : ℕ :=
  ((S.product T).filter fun p => g p.1 * h p.2 = target).card

variable [Fintype G]

set_option maxHeartbeats 1500000 in
theorem sum_target_fourier_eq_pair_count (S : Finset ι) (T : Finset κ)
    (g : ι → G) (h : κ → G) (target : G) :
    (∑ χ : AddChar (Additive G) ℂ, targetFourierTerm S T g h target χ) =
      (Fintype.card G : ℂ) * (targetPairCount S T g h target : ℂ) := by
  let f (χ : AddChar (Additive G) ℂ) (s : ι) (u : κ) :=
    χ (Additive.ofMul (target⁻¹ * g s * h u))
  have hExpand (χ : AddChar (Additive G) ℂ) :
      targetFourierTerm S T g h target χ = ∑ s ∈ S, ∑ u ∈ T, f χ s u := by
    calc
      _ = (∑ s ∈ S, χ (Additive.ofMul target⁻¹) * χ (Additive.ofMul (g s))) *
          (∑ u ∈ T, χ (Additive.ofMul (h u))) := by
        unfold targetFourierTerm
        rw [← Finset.mul_sum]
      _ = ∑ s ∈ S, (χ (Additive.ofMul target⁻¹) * χ (Additive.ofMul (g s))) *
          (∑ u ∈ T, χ (Additive.ofMul (h u))) := Finset.sum_mul _ _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        change χ (Additive.ofMul target⁻¹) * χ (Additive.ofMul (g s)) * χ (Additive.ofMul (h u)) =
          χ ((Additive.ofMul target⁻¹ + Additive.ofMul (g s)) + Additive.ofMul (h u))
        rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  have hHit (s : ι) (u : κ) :
      Additive.ofMul (target⁻¹ * g s * h u) = 0 ↔ g s * h u = target := by
    change target⁻¹ * g s * h u = 1 ↔ g s * h u = target
    rw [mul_assoc, inv_mul_eq_one, eq_comm]
  calc
    _ = ∑ χ : AddChar (Additive G) ℂ, ∑ s ∈ S, ∑ u ∈ T, f χ s u :=
      Finset.sum_congr rfl (fun χ _ => hExpand χ)
    _ = ∑ s ∈ S, ∑ u ∈ T, ∑ χ : AddChar (Additive G) ℂ, f χ s u := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ s ∈ S, ∑ u ∈ T, if g s * h u = target then (Fintype.card G : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro u _
      simp only [f, AddChar.sum_apply_eq_ite, hHit,
        Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm]
    _ = ∑ p ∈ S.product T, if g p.1 * h p.2 = target then (Fintype.card G : ℂ) else 0 :=
      (Finset.sum_product' S T (fun s u => if g s * h u = target then (Fintype.card G : ℂ) else 0)).symm
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, targetPairCount, mul_comm]

omit [Fintype G] in
set_option maxHeartbeats 1500000 in
private theorem target_pair_count_pos_iff (S : Finset ι) (T : Finset κ)
    (g : ι → G) (h : κ → G) (target : G) :
    0 < targetPairCount S T g h target ↔ ∃ s ∈ S, ∃ u ∈ T, g s * h u = target := by
  unfold targetPairCount
  rw [Finset.card_pos]
  constructor
  · rintro ⟨⟨s, u⟩, hmem⟩
    obtain ⟨hProd, hEq⟩ := Finset.mem_filter.mp hmem
    exact ⟨s, (Finset.mem_product.mp hProd).1, u, (Finset.mem_product.mp hProd).2, hEq⟩
  · rintro ⟨s, hs, u, hu, hEq⟩
    exact ⟨(s, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, hu⟩, hEq⟩⟩

set_option maxHeartbeats 1500000 in
theorem norm_partial_fourier_le_count_add_complement (S : Finset ι) (T : Finset κ)
    (g : ι → G) (h : κ → G) (target : G) (Low : Finset (AddChar (Additive G) ℂ)) :
    ‖∑ χ ∈ Low, targetFourierTerm S T g h target χ‖ ≤
      (Fintype.card G : ℝ) * (targetPairCount S T g h target : ℝ) +
        ∑ χ ∈ Lowᶜ, ‖∑ s ∈ S, χ (Additive.ofMul (g s))‖ *
          ‖∑ u ∈ T, χ (Additive.ofMul (h u))‖ := by
  let f := targetFourierTerm S T g h target
  have hDisjoint : Disjoint Low Lowᶜ := Finset.disjoint_left.mpr
    (fun χ hχ hNot => (Finset.mem_compl.mp hNot) hχ)
  have hSplit : (∑ χ ∈ Low, f χ) + (∑ χ ∈ Lowᶜ, f χ) = ∑ χ, f χ := by
    rw [← Finset.sum_union hDisjoint, Finset.union_compl]
  have hFull : (∑ χ, f χ) = (Fintype.card G : ℂ) * (targetPairCount S T g h target : ℂ) :=
    sum_target_fourier_eq_pair_count S T g h target
  have hRest := eq_sub_of_add_eq (hSplit.trans hFull)
  let c : ℂ := (Fintype.card G : ℂ) * (targetPairCount S T g h target : ℂ)
  have hc : ‖c‖ = (Fintype.card G : ℝ) * (targetPairCount S T g h target : ℝ) := by
    change ‖(Fintype.card G : ℂ) * (targetPairCount S T g h target : ℂ)‖ = _
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hNorm (χ : AddChar (Additive G) ℂ) :
      ‖f χ‖ = ‖∑ s ∈ S, χ (Additive.ofMul (g s))‖ *
        ‖∑ u ∈ T, χ (Additive.ofMul (h u))‖ := by
    unfold f targetFourierTerm
    rw [norm_mul, norm_mul, χ.norm_apply, one_mul]
  calc
    ‖∑ χ ∈ Low, f χ‖ = ‖c - ∑ χ ∈ Lowᶜ, f χ‖ := congrArg norm hRest
    _ ≤ ‖c‖ + ‖∑ χ ∈ Lowᶜ, f χ‖ := norm_sub_le _ _
    _ ≤ ‖c‖ + ∑ χ ∈ Lowᶜ, ‖f χ‖ := add_le_add (le_refl _) (norm_sum_le _ _)
    _ = _ := by simp only [hc, hNorm]

set_option maxHeartbeats 1500000 in
theorem exists_pair_of_partial_fourier_dominance (S : Finset ι) (T : Finset κ)
    (g : ι → G) (h : κ → G) (target : G) (Low : Finset (AddChar (Additive G) ℂ))
    (hBound : (∑ χ ∈ Lowᶜ, ‖∑ s ∈ S, χ (Additive.ofMul (g s))‖ *
        ‖∑ u ∈ T, χ (Additive.ofMul (h u))‖) <
      ‖∑ χ ∈ Low, targetFourierTerm S T g h target χ‖) :
    ∃ s ∈ S, ∃ u ∈ T, g s * h u = target := by
  apply (target_pair_count_pos_iff S T g h target).mp
  by_contra! hb
  have hZero : targetPairCount S T g h target = 0 := Nat.eq_zero_of_le_zero hb
  have hLe := norm_partial_fourier_le_count_add_complement S T g h target Low
  rw [hZero, Nat.cast_zero, mul_zero, zero_add] at hLe
  exact (not_lt_of_ge hLe) hBound

set_option maxHeartbeats 1500000 in
theorem exists_common_character_of_missing_target (S : Finset ι) (T : Finset κ)
    (g : ι → G) (h : κ → G) (target : G) (Low : Finset (AddChar (Additive G) ℂ))
    (c : ℝ) (hc : 0 < c)
    (hPartial : c < ‖∑ χ ∈ Low, targetFourierTerm S T g h target χ‖)
    (hMissing : ¬ ∃ s ∈ S, ∃ u ∈ T, g s * h u = target) :
    ∃ χ : AddChar (Additive G) ℂ, χ ∉ Low ∧ c / (Fintype.card G : ℝ) <
      ‖∑ s ∈ S, χ (Additive.ofMul (g s))‖ * ‖∑ u ∈ T, χ (Additive.ofMul (h u))‖ := by
  let m : ℝ := Fintype.card G
  have hm : 0 < m := by
    change (0 : ℝ) < (Fintype.card G : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  have hCard : (Lowᶜ.card : ℝ) ≤ m := by
    have hh := Finset.card_le_univ Lowᶜ
    rw [AddChar.card_eq, Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm] at hh
    change (Lowᶜ.card : ℝ) ≤ (Fintype.card G : ℝ)
    exact_mod_cast hh
  by_contra hNone
  push Not at hNone
  have hBound : (∑ χ ∈ Lowᶜ, ‖∑ s ∈ S, χ (Additive.ofMul (g s))‖ *
        ‖∑ u ∈ T, χ (Additive.ofMul (h u))‖) ≤ c := calc
    _ ≤ ∑ _χ ∈ Lowᶜ, c / m :=
      Finset.sum_le_sum (fun χ hχ => hNone χ (Finset.mem_compl.mp hχ))
    _ = (Lowᶜ.card : ℝ) * (c / m) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ m * (c / m) := mul_le_mul_of_nonneg_right hCard (div_pos hc hm).le
    _ = c := by field_simp
  exact hMissing (exists_pair_of_partial_fourier_dominance S T g h target Low (hBound.trans_lt hPartial))

set_option maxHeartbeats 1500000 in
theorem exists_starter_bpswSS_of_joint_target_dominance {a : ℕ}
    (ha : Nat.Prime a) (ha5 : 5 < a) (ha8 : a % 8 = 3) (haChar : jacobiSym 5 a = -1)
    (S T : Finset (Finset ℕ)) (label : ℕ → G) (target : G)
    (Low : Finset (AddChar (Additive G) ℂ))
    (hBound :
      let g (V : Finset ℕ) := ∏ p ∈ V, label p
      (∑ χ ∈ Lowᶜ, ‖∑ V ∈ S, χ (Additive.ofMul (g V))‖ *
          ‖∑ W ∈ T, χ (Additive.ofMul (g W))‖) <
        ‖∑ χ ∈ Low, targetFourierTerm S T g g target χ‖)
    (hLocal : ∀ V ∈ S, ∀ W ∈ T, (∏ p ∈ V, label p) * (∏ p ∈ W, label p) = target →
      let J := V ∪ W
      let P := ∏ p ∈ J, p
      J.Nonempty ∧ a ∉ J ∧ (∀ p ∈ J, p.Prime ∧ 5 < p ∧ p % 8 = 3 ∧ jacobiSym 5 p = -1) ∧
        P ≡ 1 [MOD 40] ∧ (∀ p ∈ J, p - 1 ∣ a * P - 1 ∧ p + 1 ∣ a * P + 1) ∧
        orderOf (2 : ZMod a) ∣ P - 1 ∧ lucasRankMod 1 (-1) a (by simp) ∣ P - 1) :
    ∃ V ∈ S, ∃ W ∈ T, (∏ p ∈ V, label p) * (∏ p ∈ W, label p) = target ∧
      let N := a * ∏ p ∈ V ∪ W, p
      InputGuards N 0 ∧ bpswSS N = true ∧ ¬ N.Prime := by
  obtain ⟨V, hV, W, hW, hHit⟩ := exists_pair_of_partial_fourier_dominance S T
    (fun J => ∏ p ∈ J, label p) (fun J => ∏ p ∈ J, label p) target Low hBound
  obtain ⟨hJ, haJ, hPrime, hResidue, hNeighbours, hScalarOrder, hLucasRank⟩ := hLocal V hV W hW hHit
  obtain ⟨hGuard, hComposite, hSSWW, hReduced⟩ :=
    SharedNeighbourStarter.shared_neighbour_starter_iff_cofactor_index
      ha ha5 ha8 haChar haJ hJ hPrime hResidue hNeighbours
  have hTwo : Nat.Coprime 2 a := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have hLu : lucasU (1 : ZMod a) (-1) ((∏ p ∈ V ∪ W, p) - 1) = 0 := by
    simpa only [Int.cast_one, Int.cast_neg] using
      (lucasU_mod_eq_zero_iff_rank_dvd 1 (-1) a hTwo (by simp) _).mpr hLucasRank
  exact ⟨V, hV, W, hW, hHit, hGuard,
    hSSWW.mpr (hReduced.mpr ⟨orderOf_dvd_iff_pow_eq_one.mp hScalarOrder, hLu⟩), hComposite⟩

end BPSW.JointTargetFourier
end

/- Adapted from BPSW.JointBernoulli in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.JointBernoulli

variable {ι G : Type*} [CommGroup G]

set_option maxHeartbeats 1500000 in
noncomputable def bernoulliWeight (S : Finset ι) (p : ι → ℝ) (J : Finset ι) : ℝ :=
  (∏ i ∈ J, p i) * (∏ i ∈ S \ J, (1 - p i))

set_option maxHeartbeats 1500000 in
noncomputable def bernoulliCoefficient (S : Finset ι) (p : ι → ℝ) (b : ι → G)
    (χ : AddChar (Additive G) ℂ) : ℂ :=
  ∏ i ∈ S, (1 - (p i : ℂ) + (p i : ℂ) * χ (Additive.ofMul (b i)))

set_option maxHeartbeats 1500000 in
noncomputable def bernoulliEnergy (S : Finset ι) (p : ι → ℝ) (b : ι → G)
    (χ : AddChar (Additive G) ℂ) : ℝ :=
  ∑ i ∈ S, p i * (1 - p i) * ‖1 - χ (Additive.ofMul (b i))‖ ^ 2

set_option maxHeartbeats 1500000 in
private theorem norm_bernoulli_factor_le (p : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1 - (p : ℂ) + (p : ℂ) * z‖ ≤ Real.exp (-(p * (1 - p) * ‖1 - z‖ ^ 2) / 2) := by
  have hzSq : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  have hDist : ‖1 - z‖ ^ 2 = (1 - z.re) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have hMod : ‖1 - (p : ℂ) + (p : ℂ) * z‖ ^ 2 =
      (1 - p + p * z.re) ^ 2 + (p * z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im]
    ring
  have hSq : ‖1 - (p : ℂ) + (p : ℂ) * z‖ ^ 2 = 1 - p * (1 - p) * ‖1 - z‖ ^ 2 := by
    rw [hDist, hMod]
    linear_combination p * hzSq
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [hSq, pow_two (Real.exp _), ← Real.exp_add, show
    -(p * (1 - p) * ‖1 - z‖ ^ 2) / 2 + -(p * (1 - p) * ‖1 - z‖ ^ 2) / 2 =
      -(p * (1 - p) * ‖1 - z‖ ^ 2) by ring]
  linarith only [Real.add_one_le_exp (-(p * (1 - p) * ‖1 - z‖ ^ 2))]

set_option maxHeartbeats 1500000 in
theorem norm_bernoulli_coefficient_le [Finite G] (S : Finset ι) (p : ι → ℝ) (b : ι → G)
    (χ : AddChar (Additive G) ℂ) :
    ‖bernoulliCoefficient S p b χ‖ ≤ Real.exp (-(bernoulliEnergy S p b χ) / 2) := by
  rw [bernoulliCoefficient, norm_prod]
  calc
    _ ≤ ∏ i ∈ S, Real.exp (-(p i * (1 - p i) * ‖1 - χ (Additive.ofMul (b i))‖ ^ 2) / 2) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
        norm_bernoulli_factor_le (p i) _ (χ.norm_apply _))
    _ = _ := by rw [← Real.exp_sum, bernoulliEnergy, ← Finset.sum_div, ← Finset.sum_neg_distrib]

set_option maxHeartbeats 1500000 in
private theorem character_prod (χ : AddChar (Additive G) ℂ) (b : ι → G) (J : Finset ι) :
    χ (Additive.ofMul (∏ i ∈ J, b i)) = ∏ i ∈ J, χ (Additive.ofMul (b i)) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    change χ (Additive.ofMul (b i) + Additive.ofMul (∏ r ∈ J, b r)) = _
    rw [AddChar.map_add_eq_mul, ih]

set_option maxHeartbeats 1500000 in
theorem bernoulli_coefficient_eq_subset_sum (S : Finset ι) (p : ι → ℝ) (b : ι → G)
    (χ : AddChar (Additive G) ℂ) :
    bernoulliCoefficient S p b χ =
      ∑ J ∈ S.powerset, (bernoulliWeight S p J : ℂ) *
        χ (Additive.ofMul (∏ i ∈ J, b i)) := by
  calc
    _ = ∏ i ∈ S, ((p i : ℂ) * χ (Additive.ofMul (b i)) + (1 - (p i : ℂ))) :=
      Finset.prod_congr rfl (fun _ _ => add_comm _ _)
    _ = ∑ J ∈ S.powerset, (∏ i ∈ J, (p i : ℂ) * χ (Additive.ofMul (b i))) *
        (∏ i ∈ S \ J, (1 - (p i : ℂ))) := Finset.prod_add _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro J _
      have hA : (∏ i ∈ J, (p i : ℂ)) = ((∏ i ∈ J, p i : ℝ) : ℂ) :=
        (map_prod Complex.ofRealHom p J).symm
      have hB : (∏ i ∈ S \ J, (1 - (p i : ℂ))) = ((∏ i ∈ S \ J, (1 - p i) : ℝ) : ℂ) := by
        have hh := (map_prod Complex.ofRealHom (fun i => 1 - p i) (S \ J)).symm
        change (∏ i ∈ S \ J, ((1 - p i : ℝ) : ℂ)) = ((∏ i ∈ S \ J, (1 - p i) : ℝ) : ℂ) at hh
        simpa only [Complex.ofReal_sub, Complex.ofReal_one] using hh
      rw [Finset.prod_mul_distrib, hA, hB, ← character_prod, mul_right_comm, ← Complex.ofReal_mul]
      rfl

variable [Fintype G]

set_option maxHeartbeats 1500000 in
theorem bernoulli_target_fourier_eq_weight (S : Finset ι) (p : ι → ℝ) (b : ι → G)
    (target : G) :
    (∑ χ : AddChar (Additive G) ℂ, χ (Additive.ofMul target⁻¹) * bernoulliCoefficient S p b χ) =
      (Fintype.card G : ℂ) * ∑ J ∈ S.powerset.filter (fun J => (∏ i ∈ J, b i) = target),
        (bernoulliWeight S p J : ℂ) := by
  let f (χ : AddChar (Additive G) ℂ) (J : Finset ι) :=
    χ (Additive.ofMul (target⁻¹ * ∏ i ∈ J, b i))
  have hExpand (χ : AddChar (Additive G) ℂ) :
      χ (Additive.ofMul target⁻¹) * bernoulliCoefficient S p b χ =
        ∑ J ∈ S.powerset, (bernoulliWeight S p J : ℂ) * f χ J := by
    rw [bernoulli_coefficient_eq_subset_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro J _
    change χ (Additive.ofMul target⁻¹) * ((bernoulliWeight S p J : ℂ) *
      χ (Additive.ofMul (∏ i ∈ J, b i))) =
        (bernoulliWeight S p J : ℂ) *
          χ (Additive.ofMul target⁻¹ + Additive.ofMul (∏ i ∈ J, b i))
    rw [AddChar.map_add_eq_mul, mul_left_comm]
  have hHit (J : Finset ι) :
      Additive.ofMul (target⁻¹ * ∏ i ∈ J, b i) = 0 ↔ (∏ i ∈ J, b i) = target := by
    change target⁻¹ * (∏ i ∈ J, b i) = 1 ↔ (∏ i ∈ J, b i) = target
    rw [inv_mul_eq_one, eq_comm]
  simp_rw [hExpand]
  rw [Finset.sum_comm]
  calc
    (∑ J ∈ S.powerset, ∑ χ : AddChar (Additive G) ℂ, (bernoulliWeight S p J : ℂ) * f χ J) =
        ∑ J ∈ S.powerset, if (∏ i ∈ J, b i) = target then
          (Fintype.card G : ℂ) * (bernoulliWeight S p J : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro J _
      rw [← Finset.mul_sum]
      simp only [f, AddChar.sum_apply_eq_ite, hHit,
        Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm]
      split_ifs
      · exact mul_comm _ _
      · exact mul_zero _
    _ = _ := by rw [← Finset.sum_filter, ← Finset.mul_sum]

set_option maxHeartbeats 1500000 in
theorem exists_low_energy_character_of_missing_nonempty_target
    (S : Finset ι) (p : ι → ℝ) (b : ι → G) (target : G)
    (Low : Finset (AddChar (Additive G) ℂ)) (E : ℝ)
    (hProb : ∀ i ∈ S, 0 ≤ p i ∧ p i ≤ 1)
    (hMissing : ¬ ∃ J : Finset ι, J ⊆ S ∧ J.Nonempty ∧ (∏ i ∈ J, b i) = target)
    (hPartial : (Fintype.card G : ℝ) * ((∏ i ∈ S, (1 - p i)) + Real.exp (-E / 2)) <
      ‖∑ χ ∈ Low, χ (Additive.ofMul target⁻¹) * bernoulliCoefficient S p b χ‖) :
    ∃ χ : AddChar (Additive G) ℂ, χ ∉ Low ∧ bernoulliEnergy S p b χ < E := by
  let m : ℝ := Fintype.card G
  let w : ℝ := ∏ i ∈ S, (1 - p i)
  let A := S.powerset.filter (fun J => (∏ i ∈ J, b i) = target)
  let f (χ : AddChar (Additive G) ℂ) :=
    χ (Additive.ofMul target⁻¹) * bernoulliCoefficient S p b χ
  have hA : A ⊆ {∅} := by
    intro J hj
    obtain ⟨hSub, hh⟩ := Finset.mem_filter.mp hj
    by_contra hBad
    have hNe := Finset.nonempty_iff_ne_empty.mpr (fun h => hBad (Finset.mem_singleton.mpr h))
    exact hMissing ⟨J, Finset.mem_powerset.mp hSub, hNe, hh⟩
  have hw : 0 ≤ w := Finset.prod_nonneg (fun i hi => sub_nonneg.mpr (hProb i hi).2)
  have hFull : ‖∑ χ, f χ‖ ≤ m * w := calc
    _ = m * ‖∑ J ∈ A, (bernoulliWeight S p J : ℂ)‖ := by
      rw [show (∑ χ, f χ) = (Fintype.card G : ℂ) * ∑ J ∈ A, (bernoulliWeight S p J : ℂ) from
        bernoulli_target_fourier_eq_weight S p b target, norm_mul, Complex.norm_natCast]
    _ ≤ m * ∑ J ∈ A, ‖(bernoulliWeight S p J : ℂ)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ m * ∑ J ∈ ({∅} : Finset (Finset ι)), ‖(bernoulliWeight S p J : ℂ)‖ :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => norm_nonneg _)) (by positivity)
    _ = _ := by
      rw [Finset.sum_singleton, show bernoulliWeight S p ∅ = w by simp [bernoulliWeight, w],
        Complex.norm_real, Real.norm_of_nonneg hw]
  by_contra hNone
  push Not at hNone
  have hTerm (χ : AddChar (Additive G) ℂ) (hχ : χ ∈ Lowᶜ) : ‖f χ‖ ≤ Real.exp (-E / 2) := by
    have he := hNone χ (Finset.mem_compl.mp hχ)
    have hExp : Real.exp (-(bernoulliEnergy S p b χ) / 2) ≤ Real.exp (-E / 2) :=
      Real.exp_le_exp.mpr (by linarith only [he])
    unfold f
    rw [norm_mul, χ.norm_apply, one_mul]
    exact (norm_bernoulli_coefficient_le S p b χ).trans hExp
  have hCard : (Lowᶜ.card : ℝ) ≤ m := by
    have hh := Finset.card_le_univ Lowᶜ
    rw [AddChar.card_eq, Fintype.card_congr (Additive.ofMul : G ≃ Additive G).symm] at hh
    change (Lowᶜ.card : ℝ) ≤ (Fintype.card G : ℝ)
    exact_mod_cast hh
  have hHigh : ‖∑ χ ∈ Lowᶜ, f χ‖ ≤ m * Real.exp (-E / 2) := calc
    _ ≤ ∑ χ ∈ Lowᶜ, ‖f χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ ∈ Lowᶜ, Real.exp (-E / 2) := Finset.sum_le_sum hTerm
    _ = (Lowᶜ.card : ℝ) * Real.exp (-E / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard (Real.exp_pos _).le
  have hDisjoint : Disjoint Low Lowᶜ := Finset.disjoint_left.mpr
    (fun χ hχ hNot => (Finset.mem_compl.mp hNot) hχ)
  have hSplit : (∑ χ ∈ Low, f χ) + (∑ χ ∈ Lowᶜ, f χ) = ∑ χ, f χ := by
    rw [← Finset.sum_union hDisjoint, Finset.union_compl]
  have hLow : ‖∑ χ ∈ Low, f χ‖ ≤ m * w + m * Real.exp (-E / 2) := by
    rw [eq_sub_of_add_eq hSplit]
    exact (norm_sub_le _ _).trans (add_le_add hFull hHigh)
  rw [← mul_add] at hLow
  exact (not_lt_of_ge hLow) hPartial

end BPSW.JointBernoulli
end

/- Adapted from BPSW.MasterThinning in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MasterThinning

open BPSW.JointBernoulli

variable {α β γ Ω : Type*}

private theorem sum_bernoulliWeight_eq_one (M : Finset β) (p : β → ℝ) :
    (∑ J ∈ M.powerset, bernoulliWeight M p J) = 1 := by
  unfold bernoulliWeight
  rw [← Finset.prod_add]
  simp

theorem sum_containing_eq_prod (M U : Finset β) (p : β → ℝ) (hUM : U ⊆ M) :
    (∑ J ∈ M.powerset.filter (fun J => U ⊆ J), bernoulliWeight M p J) =
      ∏ i ∈ U, p i := by
  let V := (M \ U).powerset
  have hDisj (J : Finset β) (hJ : J ∈ V) : Disjoint J U :=
    Finset.disjoint_left.mpr fun i hi hiU =>
      (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hJ) hi)).2 hiU
  have hSets : M.powerset.filter (fun J => U ⊆ J) = V.image (fun J => J ∪ U) := by
    ext J
    constructor
    · intro hJ
      obtain ⟨hJM, hUJ⟩ := Finset.mem_filter.mp hJ
      exact Finset.mem_image.mpr ⟨J \ U,
        Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff_left U (Finset.mem_powerset.mp hJM)),
        Finset.sdiff_union_of_subset hUJ⟩
    · intro hJ
      obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hJ
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset ((Finset.mem_powerset.mp hK).trans Finset.sdiff_subset) hUM),
        Finset.subset_union_right⟩
  have hInj : Set.InjOn (fun J : Finset β => J ∪ U) ↑V := by
    intro J hJ K hK hEq
    simpa only [Finset.union_sdiff_cancel_right (hDisj J hJ),
      Finset.union_sdiff_cancel_right (hDisj K hK)] using congrArg (· \ U) hEq
  rw [hSets, Finset.sum_image hInj]
  calc
    _ = ∑ J ∈ V, (∏ i ∈ U, p i) * bernoulliWeight (M \ U) p J := by
      apply Finset.sum_congr rfl
      intro J hJ
      have hRest : M \ (J ∪ U) = (M \ U) \ J := by
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
        tauto
      rw [bernoulliWeight, Finset.prod_union (hDisj J hJ), hRest,
        bernoulliWeight, mul_comm (∏ i ∈ J, p i), mul_assoc]
    _ = _ := by
      rw [← Finset.mul_sum]
      change (∏ i ∈ U, p i) * (∑ J ∈ (M \ U).powerset, bernoulliWeight (M \ U) p J) = _
      rw [sum_bernoulliWeight_eq_one, mul_one]

private theorem bernoulliWeight_nonneg (M J : Finset β) (p : β → ℝ) (hJM : J ⊆ M)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ 1) :
    0 ≤ bernoulliWeight M p J :=
  mul_nonneg (Finset.prod_nonneg (fun i hi => (hp i (hJM hi)).1))
    (Finset.prod_nonneg (fun i hi => sub_nonneg.mpr (hp i (Finset.mem_sdiff.mp hi).1).2))

structure DominatedThinning (M : Finset β) (E : Finset Ω) (selected : Ω → Finset β)
    (p : β → ℝ) (w : Ω → ℝ) : Prop where
  subset_master : ∀ ω ∈ E, selected ω ⊆ M
  nonnegative : ∀ ω ∈ E, 0 ≤ w ω
  marginal_le : ∀ J ∈ M.powerset, (∑ ω ∈ E.filter (fun ω => selected ω = J), w ω) ≤
    bernoulliWeight M p J

theorem dominatedThinning_of_marginal_eq {M : Finset β} {E F : Finset Ω}
    {selected : Ω → Finset β} {p : β → ℝ} {w : Ω → ℝ}
    (hEF : E ⊆ F) (hSub : ∀ ω ∈ F, selected ω ⊆ M) (hw : ∀ ω ∈ F, 0 ≤ w ω)
    (hMarginal : ∀ J ∈ M.powerset,
      (∑ ω ∈ F.filter (fun ω => selected ω = J), w ω) = bernoulliWeight M p J) :
    DominatedThinning M E selected p w := by
  refine ⟨fun ω hω => hSub ω (hEF hω), fun ω hω => hw ω (hEF hω), ?_⟩
  intro J hJ
  rw [← hMarginal J hJ]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => Finset.mem_filter.mpr
      ⟨hEF (Finset.mem_filter.mp hω).1, (Finset.mem_filter.mp hω).2⟩)
    (fun ω hω _ => hw ω (Finset.mem_filter.mp hω).1)

theorem sum_event_le_marginal {M : Finset β} {E : Finset Ω} {selected : Ω → Finset β}
    {p : β → ℝ} {w : Ω → ℝ} (h : DominatedThinning M E selected p w)
    (event : Finset β → Prop) [DecidablePred event]
    [DecidablePred (fun ω => event (selected ω))] :
    (∑ ω ∈ E.filter (fun ω => event (selected ω)), w ω) ≤
      ∑ J ∈ M.powerset.filter event, bernoulliWeight M p J := by
  let E' := E.filter (fun ω => event (selected ω))
  let T := M.powerset.filter event
  have hMaps (ω : Ω) (hω : ω ∈ E') : selected ω ∈ T := by
    obtain ⟨hωE, he⟩ := Finset.mem_filter.mp hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (h.subset_master ω hωE), he⟩
  change (∑ ω ∈ E', w ω) ≤ ∑ J ∈ T, bernoulliWeight M p J
  rw [← Finset.sum_fiberwise_of_maps_to hMaps w]
  apply Finset.sum_le_sum
  intro J hJ
  obtain ⟨hJM, he⟩ := Finset.mem_filter.mp hJ
  have heq : E'.filter (fun ω => selected ω = J) =
      E.filter (fun ω => selected ω = J) := by
    ext ω
    simp only [E', Finset.mem_filter]
    constructor
    · rintro ⟨⟨hωE, _⟩, hEq⟩
      exact ⟨hωE, hEq⟩
    · rintro ⟨hωE, hEq⟩
      exact ⟨⟨hωE, hEq.symm ▸ he⟩, hEq⟩
  rw [heq]
  exact h.marginal_le J hJM

theorem sum_success_containing_le {M : Finset β} {E : Finset Ω} {selected : Ω → Finset β}
    {p : β → ℝ} {w : Ω → ℝ} (h : DominatedThinning M E selected p w)
    (U : Finset β) {ρ : ℝ} {l : ℕ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) (hSize : l ≤ U.card) :
    (∑ ω ∈ E.filter (fun ω => U ⊆ selected ω), w ω) ≤ ρ ^ l := by
  refine (sum_event_le_marginal h (fun J => U ⊆ J)).trans ?_
  by_cases hUM : U ⊆ M
  · rw [sum_containing_eq_prod M U p hUM]
    calc
      _ ≤ ρ ^ U.card := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i hi => (hp i (hUM hi)).1)
          (fun i hi => (hp i (hUM hi)).2)
      _ ≤ _ := pow_le_pow_of_le_one hρ hρ1 hSize
  · have hEmpty : M.powerset.filter (fun J => U ⊆ J) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro J hJ
      obtain ⟨hJM, hUJ⟩ := Finset.mem_filter.mp hJ
      exact hUM (hUJ.trans (Finset.mem_powerset.mp hJM))
    rw [hEmpty, Finset.sum_empty]
    exact pow_nonneg hρ _

theorem sum_card_inter_eq (M X : Finset β) (p : β → ℝ) :
    (∑ J ∈ M.powerset, bernoulliWeight M p J * ((X ∩ J).card : ℝ)) =
      ∑ i ∈ X ∩ M, p i := by
  calc
    _ = ∑ i ∈ X ∩ M, ∑ J ∈ M.powerset.filter (fun J => i ∈ X ∩ J), bernoulliWeight M p J := by
      apply MasterSupport.sum_weight_card_tags
      intro J hJ i hi
      obtain ⟨hiX, hiJ⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_inter.mpr ⟨hiX, Finset.mem_powerset.mp hJ hiJ⟩
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hiX, hiM⟩ := Finset.mem_inter.mp hi
      have hFilter : M.powerset.filter (fun J => i ∈ X ∩ J) =
          M.powerset.filter (fun J => ({i} : Finset β) ⊆ J) := by
        ext J
        simp [hiX]
      rw [hFilter, sum_containing_eq_prod M {i} p (Finset.singleton_subset_iff.mpr hiM),
        Finset.prod_singleton]

theorem sum_success_card_inter_gt_le {M : Finset β} {E : Finset Ω} {selected : Ω → Finset β}
    {p : β → ℝ} {w : Ω → ℝ} (h : DominatedThinning M E selected p w)
    (X : Finset β) (k : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) :
    (∑ ω ∈ E.filter (fun ω => k < (X ∩ selected ω).card), w ω) ≤
      (X.card : ℝ) * ρ / ((k + 1 : ℕ) : ℝ) := by
  refine (sum_event_le_marginal h (fun J => k < (X ∩ J).card)).trans ?_
  let F := M.powerset.filter (fun J => k < (X ∩ J).card)
  have hk : 0 < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  change (∑ J ∈ F, bernoulliWeight M p J) ≤ (X.card : ℝ) * ρ / ((k + 1 : ℕ) : ℝ)
  apply (le_div_iff₀ hk).mpr
  have hw (J : Finset β) (hJ : J ∈ M.powerset) : 0 ≤ bernoulliWeight M p J :=
    bernoulliWeight_nonneg M J p (Finset.mem_powerset.mp hJ)
      (fun i hi => ⟨(hp i hi).1, (hp i hi).2.trans hρ1⟩)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ J ∈ F, bernoulliWeight M p J * ((X ∩ J).card : ℝ) := by
      apply Finset.sum_le_sum
      intro J hJ
      obtain ⟨hJM, hCard⟩ := Finset.mem_filter.mp hJ
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt hCard) (hw J hJM)
    _ ≤ ∑ J ∈ M.powerset, bernoulliWeight M p J * ((X ∩ J).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun J hJ _ => mul_nonneg (hw J hJ) (Nat.cast_nonneg _))
    _ = ∑ i ∈ X ∩ M, p i := sum_card_inter_eq M X p
    _ ≤ ∑ _i ∈ X ∩ M, ρ :=
      Finset.sum_le_sum (fun i hi => (hp i (Finset.mem_inter.mp hi).2).2)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_left : X ∩ M ⊆ X)) hρ

theorem available_of_thinning (high full : α → Finset β) (tag : α → γ)
    (valid : α → Prop) (X M : Finset β) (E : Finset Ω) (T : Finset γ)
    (tags : Ω → Finset γ) (selected : Ω → Finset β) (p : β → ℝ) (w : Ω → ℝ)
    {B D m r l N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) (h : DominatedThinning M E selected p w)
    (hTags : ∀ ω ∈ E, tags ω ⊆ T)
    (hRecord : ∀ ω ∈ E, ∀ t ∈ tags ω, ∃ a : α,
      MasterSupport.Eligible high full tag valid X D l t a ∧ high a ⊆ selected ω)
    (hLower : (T.card : ℝ) * ρ ^ l * ((N - 1 : ℕ) : ℝ) <
      ∑ ω ∈ E, w ω * ((tags ω).card : ℝ))
    (hNeed : B ^ r * m ≤ (B - D) ^ r * N) :
    MasterStages.Available high full tag valid B D m r X :=
  MasterSupport.available_of_weighted_support high full tag valid X E T tags selected w
    (pow_nonneg hρ l) h.nonnegative hTags hRecord
    (fun U hU => sum_success_containing_le h U hρ hρ1 hp hU) hLower hNeed

end BPSW.MasterThinning
end

/- Adapted from BPSW.MasterFresh in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical
namespace BPSW.MasterFresh

open MasterThinning MasterStages MasterSupport
variable {α β γ Ω : Type*}

theorem availability_for_all (high full : α → Finset β) (tag : α → γ)
    (valid : α → Prop) (M : Finset β) (E : Finset Ω) (T : Finset γ)
    (selected : Ω → Finset β) (p : β → ℝ) (w : Ω → ℝ)
    {B D m r s l N k : ℕ} {ρ q : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hq : 0 ≤ q)
    (hp : ∀ i ∈ M, 0 ≤ p i ∧ p i ≤ ρ) (h : DominatedThinning M E selected p w)
    (hSupply : ∀ ω ∈ E, ∀ X : Finset β, X.card < r * s → (X ∩ selected ω).card ≤ k →
      ∃ U : Finset γ, U ⊆ T ∧ q ≤ (U.card : ℝ) ∧ ∀ t ∈ U, ∃ a : α,
        Eligible high full tag valid X D l t a ∧ high a ⊆ selected ω)
    (hLower : (T.card : ℝ) * ρ ^ l * ((N - 1 : ℕ) : ℝ) <
      ((∑ ω ∈ E, w ω) - ((r*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ)) * q)
    (hNeed : B ^ r * m ≤ (B - D) ^ r * N) :
    ∀ X : Finset β, X.card < r * s → Available high full tag valid B D m r X := by
  intro X hX
  let bad (ω : Ω) := k < (X ∩ selected ω).card
  let tags (ω : Ω) := T.filter fun t => ∃ a : α,
    Eligible high full tag valid X D l t a ∧ high a ⊆ selected ω
  have hcount (ω : Ω) (hω : ω ∈ E) (hgood : ¬bad ω) : q ≤ ((tags ω).card : ℝ) := by
    obtain ⟨U, hU, hqU, hrec⟩ := hSupply ω hω X hX (le_of_not_gt hgood)
    have hsub : U ⊆ tags ω := fun t ht => Finset.mem_filter.mpr ⟨hU ht, hrec t ht⟩
    exact hqU.trans (by exact_mod_cast Finset.card_le_card hsub)
  have hloss : (∑ ω ∈ E.filter bad, w ω) ≤
      ((r*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ) := by
    refine le_trans (sum_success_card_inter_gt_le h X k hρ hρ1 hp) ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hX.le) hρ) (Nat.cast_nonneg _)
  have hgood : (∑ ω ∈ E, w ω) - ((r*s : ℕ) : ℝ) * ρ / ((k + 1 : ℕ) : ℝ) ≤
      ∑ ω ∈ E.filter (fun ω => ¬ bad ω), w ω := by
    apply sub_le_iff_le_add.mpr
    rw [add_comm, ← Finset.sum_filter_add_sum_filter_not E bad w]
    exact add_le_add_left hloss _
  refine available_of_thinning high full tag valid X M E T tags selected p w
    hρ hρ1 hp h (fun _ _ => Finset.filter_subset _ _)
    (fun _ _ _ ht => (Finset.mem_filter.mp ht).2) (hLower.trans_le ?_) hNeed
  calc
    _ ≤ (∑ ω ∈ E.filter (fun ω => ¬bad ω), w ω) * q :=
      mul_le_mul_of_nonneg_right hgood hq
    _ ≤ ∑ ω ∈ E.filter (fun ω => ¬bad ω), w ω * ((tags ω).card : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun ω hω => ?_
      obtain ⟨he, hn⟩ := Finset.mem_filter.mp hω
      exact mul_le_mul_of_nonneg_left (hcount ω he hn) (h.nonnegative ω he)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun ω hω _ => mul_nonneg (h.nonnegative ω hω) (Nat.cast_nonneg _)

end BPSW.MasterFresh
end

/- Adapted from BPSW.MasterPivot in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators Classical

namespace BPSW.MasterPivot

variable {G : Type*} [CommGroup G] {n d : ℕ}

noncomputable def word (χ : Fin n → G) (e : Fin n → Fin d) : G :=
  ∏ i, χ i ^ (e i).val

theorem word_injective {K : Fin n → Type*} [∀ i, CommGroup (K i)]
    (χ : Fin n → G) (π : ∀ i, G →* K i)
    (hord : ∀ i, d ≤ orderOf (π i (χ i)))
    (htri : ∀ i j, i < j → π i (χ j) = 1) :
    Function.Injective (word (d := d) χ) := by
  intro e f heq
  by_contra hne
  let S := Finset.univ.filter fun i => e i ≠ f i
  have hs : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i := S.min' hs
  have hi : e i ≠ f i := (Finset.mem_filter.mp (S.min'_mem hs)).2
  have hother (j : Fin n) (hji : j ≠ i) :
      π i (χ j) ^ (e j).val = π i (χ j) ^ (f j).val := by
    rcases lt_or_gt_of_ne hji with hj | hj
    · have hsame : e j = f j := by
        by_contra hn
        exact (not_le_of_gt hj) (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
      rw [hsame]
    · rw [htri i j hj, one_pow, one_pow]
  have h : (∏ j, π i (χ j) ^ (e j).val) = ∏ j, π i (χ j) ^ (f j).val := by
    simpa only [word, map_prod, map_pow] using congrArg (π i) heq
  have he : (∏ j ∈ Finset.univ.erase i, π i (χ j) ^ (e j).val) =
      ∏ j ∈ Finset.univ.erase i, π i (χ j) ^ (f j).val :=
    Finset.prod_congr rfl fun j hj => hother j (Finset.mem_erase.mp hj).1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => π i (χ j) ^ (f j).val) (Finset.mem_univ i),
    he] at h
  apply hi
  apply Fin.ext
  exact pow_injOn_Iio_orderOf (lt_of_lt_of_le (e i).isLt (hord i))
    (lt_of_lt_of_le (f i).isLt (hord i)) (mul_right_cancel h)

theorem card_of_pivot_differences {K : Fin n → Type*} [∀ i, CommGroup (K i)]
    (χ : Fin n → G) (π : ∀ i, G →* K i)
    (hord : ∀ i, d ≤ orderOf (π i (χ i)))
    (htri : ∀ i j, i < j → π i (χ j) = 1)
    {H : Type*} [Fintype H] (discard : (Fin n → Fin d) → H)
    (good : Finset G)
    (hgood : ∀ e f, discard e = discard f → word χ e / word χ f ∈ good) :
    d ^ n ≤ Fintype.card H * good.card := by
  let E := Fin n → Fin d
  let image : Set H := Set.range discard
  have hex (y : ↥image) : ∃ e : E, discard e = y.val := y.property
  let value (e : E) : ↥image := ⟨discard e, e, rfl⟩
  let rep (e : E) : E := Classical.choose (hex (value e))
  have heq (e f : E) (h : discard e = discard f) : rep e = rep f :=
    congrArg (fun y : ↥image => Classical.choose (hex y))
      (show value e = value f from Subtype.ext h)
  let code (e : E) : H × ↥good :=
    (discard e, ⟨word χ e / word χ (rep e), hgood _ _ (Classical.choose_spec (hex (value e))).symm⟩)
  have hinj : Function.Injective code := by
    intro e f hef
    have h₁ : discard e = discard f := congrArg Prod.fst hef
    have h₂ : word χ e / word χ (rep e) = word χ f / word χ (rep f) :=
      congrArg (fun x : H × ↥good => x.2.val) hef
    rw [heq e f h₁] at h₂
    exact word_injective χ π hord htri (div_left_inj.mp h₂)
  simpa only [E, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_coe] using Fintype.card_le_of_injective code hinj

end BPSW.MasterPivot
end

