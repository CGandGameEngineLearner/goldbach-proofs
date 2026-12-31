import Conjectures.TriangleLogSaving.Gv01.ReviewSound
import Conjectures.TriangleLogSaving.Gv01.VNeeded
import Conjectures.TriangleLogSaving.Gv01.VSpread
import Conjectures.TriangleLogSaving.Gv01.Normalized
import Conjectures.TriangleLogSaving.Gv01.VCalc

namespace GV01
open Finset

private def headX : ℕ := 84375140864029983690634404920563713
private def headY : ℕ := 667210473139104648013930925198934529
private def tailX : ℕ := 288582357579990018
private def tailY : ℕ := 290527342112014338

set_option maxRecDepth 4000 in
private lemma small_words :
    xBits % 2^124 = headX ∧ yBits % 2^124 = headY ∧
    xBits >>> 1999925 = tailX ∧ yBits >>> 1999925 = tailY := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma reviews_left : ∀ i : Fin 52, review (10+i.val) 62
    (packWord 62 (headX >>> (10+i.val))) (packWord 62 (headY >>> (10+i.val))) = true := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma reviews_right : ∀ i : Fin 61, review 62 (61-i.val)
    (packWord (61-i.val) (tailX >>> i.val)) (packWord (61-i.val) (tailY >>> i.val)) = true := by
  decide +kernel

private lemma head_eq {W H : ℕ} {x : ℕ → ℕ}
    (hW : ∀ i < 1999986, W.testBit i = true ↔ x i = 1)
    (he : W % 2^124 = H) : ∀ i < 124, H.testBit i = true ↔ x i = 1 := by
  intro i hi
  rw [← he, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  exact hW i (by omega)

private lemma head_short {H N : ℕ} {x : ℕ → ℕ}
    (hW : ∀ i < 124, H.testBit i = true ↔ x i = 1)
    (he : H % 2^62 = N) : ∀ i < 62, N.testBit i = true ↔ x i = 1 := by
  intro i hi
  rw [← he, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  exact hW i (by omega)

private lemma pack_left {H d : ℕ} {x : ℕ → ℕ} (hx : ∀ i, x i ≤ 1)
    (hW : ∀ i < 124, H.testBit i = true ↔ x i = 1) (hd : d < 62) :
    packWord 62 (H >>> d) = packOf 62 (fun i => x (d+i)) := by
  apply packWord_eq le_rfl hx
  intro i hi
  rw [Nat.testBit_shiftRight]
  exact hW _ (by omega)

private lemma pack_right {W H d : ℕ} {x : ℕ → ℕ} (hx : ∀ i, x i ≤ 1)
    (hW : ∀ i < 1999986, W.testBit i = true ↔ x i = 1)
    (he : W >>> 1999925 = H) (hd : 1999925 ≤ d) :
    packWord (1999986-d) (H >>> (d-1999925)) =
      packOf (1999986-d) (fun i => x (d+i)) := by
  apply packWord_eq (by omega) hx
  intro i hi
  rw [← he, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    show 1999925 + (d-1999925+i) = d+i by omega]
  exact hW _ (by omega)

private lemma pack_mid {W d : ℕ} {x : ℕ → ℕ} (hx : ∀ i, x i ≤ 1)
    (hW : ∀ i < 1999986, W.testBit i = true ↔ x i = 1) (hd : d+61 < 1999986) :
    packWord 62 (Nat.shiftRight W d) = packOf 62 (fun i => x (d+i)) := by
  apply packWord_eq le_rfl hx
  intro i hi
  change (W >>> d).testBit i = true ↔ _
  rw [Nat.testBit_shiftRight]
  exact hW _ (by omega)

theorem positive (h : ∀ d, (central xBits yBits).testBit d = true →
    inspectOne xBits yBits d = true) : rigid 3999972 := by
  apply normalized
  intro x y a b hx hy ha hb hX hY hpre hc
  obtain ⟨hXL,hYL,hXR,hYR⟩ := small_words
  have hxL := head_eq hX hXL
  have hyL := head_eq hY hYL
  have hx0 := head_short (N := 347893405697) hxL (by rfl)
  have hy0 := head_short (N := 587754944350650881) hyL (by rfl)
  intro d hd
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases ht : d < 10
    · exact hpre d ht
    have hp : ∀ i < d, a i = x i ∧ b i = y i := fun i hi => ih i hi (hi.trans hd)
    by_contra hn
    have hdiff : a d ≠ x d ∨ b d ≠ y d := not_and_or.mp hn
    by_cases hl : d < 62
    · refine review_sound hx hy ha hb hx0 hy0 hp hdiff hc (by omega) hd
        (by omega : 62 = min 62 (1999986-d)) (pack_left hx hxL hl) (pack_left hy hyL hl) ?_
      have hr := reviews_left ⟨d-10,by omega⟩
      change review (10+(d-10)) 62 (packWord 62 (headX >>> (10+(d-10))))
        (packWord 62 (headY >>> (10+(d-10)))) = true at hr
      rw [show 10+(d-10) = d by omega] at hr
      exact hr
    by_cases hm : d+61 < 1999986
    · refine review_sound hx hy ha hb hx0 hy0 hp hdiff hc (by omega) hd
        (by omega : 62 = min 62 (1999986-d)) (pack_mid hx hX hm) (pack_mid hy hY hm) ?_
      rw [review_large (by omega) le_rfl]
      exact h d (central_needed hx hy ha hb hx0 hy0 hp hdiff hc (by omega) hm hX hY)
    have ht' : 1999925 ≤ d := by omega
    refine review_sound hx hy ha hb hx0 hy0 hp hdiff hc (by omega) hd
      (by omega : 1999986-d = min 62 (1999986-d))
      (pack_right hx hX hXR ht') (pack_right hy hY hYR ht') ?_
    rw [review_large (by omega) (by omega)]
    have hr := reviews_right ⟨d-1999925,by omega⟩
    change review 62 (61-(d-1999925))
      (packWord (61-(d-1999925)) (tailX >>> (d-1999925)))
      (packWord (61-(d-1999925)) (tailY >>> (d-1999925))) = true at hr
    rw [show 61-(d-1999925) = 1999986-d by omega] at hr
    exact hr

end GV01
