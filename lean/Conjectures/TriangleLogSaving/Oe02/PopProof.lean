import Conjectures.TriangleLogSaving.Oe02.Pop

namespace OE
open Finset
private def stripes : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + 256 * stripes n

private lemma stripe_step (x k : ℕ) :
    (x &&& stripes (k+1)) = x % 2 + 256*((x >>> 8) &&& stripes k) := by
  have h := Nat.mod_add_div (x &&& stripes (k+1)) (2^8)
  rw [Nat.and_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib] at h
  have h1 : stripes (k+1) % (2^8) = 1 := by rw [stripes]; omega
  have h2 : stripes (k+1) >>> 8 = stripes k := by
    rw [Nat.shiftRight_eq_div_pow, stripes]; omega
  rw [h1,h2,Nat.and_one_is_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^8)] at h
  exact h.symm

private def countK (x n : ℕ) := ∑ i ∈ range n, if x.testBit i then 1 else 0
private def words (x k : ℕ) := ∑ i ∈ range 8, ((x >>> i) &&& stripes k)
private lemma step (x i k : ℕ) :
    ((x >>> i) &&& stripes (k+1)) = (if x.testBit i then 1 else 0) +
      256 * (((x >>> 8) >>> i) &&& stripes k) := by
  rw [stripe_step, ← Nat.shiftRight_add, Nat.add_comm i 8, Nat.shiftRight_add]
  have h : (x >>> i) % 2 = 1 ↔ x.testBit i = true := by
    rw [Nat.mod_two_eq_one_iff_testBit_zero, Nat.testBit_shiftRight, Nat.add_zero]
  split
  · rw [h.mpr (by assumption)]
  · have hn : (x >>> i) % 2 ≠ 1 := mt h.mp (by assumption)
    rw [show (x >>> i) % 2 = 0 by omega]

private lemma residue (x k : ℕ) :
    words x k ≡ countK x (8*k) [MOD 255] := by
  induction k generalizing x with
  | zero => simp [words, stripes, countK, Nat.ModEq]
  | succ k ih =>
    have hw : words x (k+1) = countK x 8 + 256 * words (x >>> 8) k := by
      unfold words countK
      simp_rw [step]
      rw [sum_add_distrib, mul_sum]
    have hc : countK x (8*(k+1)) = countK x 8 + countK (x >>> 8) (8*k) := by
      unfold countK
      rw [show 8*(k+1) = 8+8*k by omega, sum_range_add]
      simp_rw [Nat.testBit_shiftRight]
    rw [hw,hc]
    apply Nat.ModEq.add_left
    simpa using (show 256 ≡ 1 [MOD 255] by decide).mul (ih (x >>> 8))

private lemma words_22 (x : ℕ) : byteSum x = words x 22 := by
  unfold words
  simp only [sum_range_succ, sum_range_zero, Nat.shiftRight_zero, zero_add]
  rfl

theorem pop_eq (n : ℕ) : pop n = wt n := by
  have hw : countK (n % 2^171) (8*22) = wt n := by
    unfold countK wt D
    rw [show 8*22 = (171:ℕ)+5 by decide, sum_range_add]
    have hz : (∑ i ∈ range 5, if (n % 2^171).testBit (171+i) then 1 else 0) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [Nat.testBit_mod_two_pow]
      simp
    rw [hz, add_zero, ← sum_filter]
    simp only [sum_const, smul_eq_mul, mul_one]
    congr 1
    exact filter_congr fun i hi => by rw [Nat.testBit_mod_two_pow]; simp [mem_range.mp hi]
  have hb : wt n < 255 := by
    have hc := card_filter_le D (fun i => n.testBit i)
    unfold wt D at *
    rw [card_range] at hc
    omega
  rw [pop,words_22]
  exact Eq.trans (residue (n % 2^171) 22) (by rw [hw, Nat.mod_eq_of_lt hb])
end OE
