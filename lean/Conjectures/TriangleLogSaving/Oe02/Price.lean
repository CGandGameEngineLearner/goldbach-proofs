import Conjectures.TriangleLogSaving.Oe02.PriceReorder

namespace OE
open Finset JG13KPrime

namespace Price

private def bytes : ℕ → ℕ
  | 0 => 0
  | k+1 => 1 + 256 * bytes k

private lemma split_byte (x n : ℕ) :
    (x &&& bytes (n+1)) = (if x.testBit 0 then 1 else 0) +
      256 * ((x >>> 8) &&& bytes n) := by
  have h := Nat.mod_add_div (x &&& bytes (n+1)) (2^8)
  rw [Nat.and_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib] at h
  have hl : bytes (n+1) % (2^8) = 1 := by rw [bytes]; omega
  have hh : bytes (n+1) >>> 8 = bytes n := by
    rw [Nat.shiftRight_eq_div_pow,bytes]
    omega
  rw [hl,hh,Nat.and_one_is_mod,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^8)] at h
  rw [← h]
  have hbit := @Nat.mod_two_eq_one_iff_testBit_zero x
  split
  · rw [hbit.mpr (by assumption)]
    rfl
  · have hx : x % 2 ≠ 1 := mt hbit.mp (by assumption)
    rw [show x % 2 = 0 by omega]
    rfl

private lemma byte_congr (x n : ℕ) :
    (x &&& bytes n) ≡ ∑ j ∈ range n, (if x.testBit (8*j) then 1 else 0) [MOD 255] := by
  induction n generalizing x with
  | zero => simp [bytes, Nat.ModEq]
  | succ n ih =>
    rw [split_byte,sum_range_succ',Nat.mul_zero,Nat.add_comm _ (if x.testBit 0 then 1 else 0)]
    apply Nat.ModEq.add_left
    have h := (show 256 ≡ 1 [MOD 255] by decide).mul (ih (x >>> 8))
    simpa only [Nat.testBit_shiftRight,one_mul,Nat.mul_add,Nat.mul_one,
      Nat.add_comm 8 (8*_)] using h

private lemma byte_count (w i : ℕ) :
    priceCount w i = ((range 26).filter fun j => w.testBit (i+8*j)).card := by
  have h := byte_congr (w >>> i) 26
  simp only [Nat.testBit_shiftRight,←sum_filter,sum_const,smul_eq_mul,mul_one] at h
  have hb : ((range 26).filter fun j => w.testBit (i+8*j)).card < 255 :=
    (card_filter_le _ _).trans_lt (by rw [card_range]; decide)
  exact Eq.trans h (Nat.mod_eq_of_lt hb)

lemma part_weight (l : List ℕ) (hb : ∀ k ∈ l, k < 175) {i : ℕ} (hi : i < 8) :
    priceCount (fold price l) i = wt (fold G l &&& F i) :=
  (byte_count _ _).trans (bit_card l hb hi)


private lemma weight_none (z a f : ℕ) (h : a &&& f = 0) :
    wt ((z ^^^ a) &&& f) = wt (z &&& f) := by
  congr 1
  apply Nat.eq_of_testBit_eq
  intro x
  have e := congrArg (fun y : ℕ => y.testBit x) h
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at e ⊢
  revert e
  cases z.testBit x <;> cases a.testBit x <;> cases f.testBit x <;> decide

private lemma weight_full (z a f : ℕ) (h : a &&& f = f) :
    wt ((z ^^^ a) &&& f) + wt (z &&& f) = wt f := by
  simp only [wt,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have e := congrArg (fun y : ℕ => y.testBit x) h
  simp only [Nat.testBit_and,Nat.testBit_xor] at e ⊢
  revert e
  cases z.testBit x <;> cases a.testBit x <;> cases f.testBit x <;> decide

private lemma change_translation (z : ℕ) {c i : ℕ} (hc : c < 8) (hi : i < 8)
    (hw : wt ((z ^^^ C c) &&& F i) = wt (T 1 &&& F i)) :
    wt (z &&& F i) = wt ((T 1 ^^^ C c) &&& F i) := by
  have hh : rangeAll 8 (fun d => rangeAll 8 fun j =>
      decide (C d &&& F j = 0 ∨ C d &&& F j = F j)) = true := by decide +kernel
  rcases of_decide_eq_true ((rangeAll_eq_true_iff _ _).mp
    ((rangeAll_eq_true_iff _ _).mp hh c hc) i hi) with h|h
  · rw [weight_none _ _ _ h] at hw ⊢
    exact hw
  · have h1 := weight_full z _ _ h
    have h2 := weight_full (T 1) _ _ h
    omega

lemma translated_ok (z w : ℕ) (hcw : ∀ i < 8, priceCount w i = wt (z &&& F i))
    (c : ℕ) (hc : c < 8)
    (hw : ∀ i < 8, wt ((z ^^^ C c) &&& F i) = wt (T 1 &&& F i)) :
    priceOK w = true := by
  have eh (i : ℕ) (hi : i < 8) :
      priceCount w i = pop ((T 1 ^^^ C c) &&& F i) := by
    rw [hcw i hi,pop_eq]
    exact change_translation z hc hi (hw i hi)
  have hh : rangeAll 8 (fun d =>
      priceTest (fun i => pop ((T 1 ^^^ C d) &&& F i))) = true := by decide +kernel
  unfold priceOK priceTest
  rw [eh 0 (by decide),eh 1 (by decide),eh 2 (by decide),eh 3 (by decide),
    eh 4 (by decide),eh 5 (by decide),eh 6 (by decide),eh 7 (by decide)]
  exact (rangeAll_eq_true_iff _ _).mp hh c hc

end Price

theorem price_needed (l : List ℕ) (_hn : l.Nodup) (hb : ∀ i ∈ l, i < 175)
    (c : ℕ) (hc : c < 8)
    (hw : ∀ i < 8, wt ((fold G l ^^^ C c) &&& F i) = wt (T 1 &&& F i)) :
    priceOK (fold price l) = true :=
  Price.translated_ok (fold G l) _ (fun _ hi => Price.part_weight l hb hi) c hc hw

end OE
