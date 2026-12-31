import Mathlib
import Conjectures.TriangleLogSaving.Gw05.Rough
import Conjectures.TriangleLogSaving.Gw05.Peel

namespace GW5
open Finset

def repeatStep (h : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, A, B => (A, B)
  | k+1, A, B =>
    let z := step h A B
    repeatStep h k z.1 z.2

def clear (off h k len : ℕ) : Bool :=
  let lo := 8000000 + off
  let hi := 15999068 - off
  let mask : ℕ := (1 <<< (min h (hi - lo) + 1)) - 1
  let A := (lowAllowed >>> off) &&& mask
  let B := (highAllowed >>> off) &&& mask
  let z := repeatStep h k A B
  decide ((z.1 &&& z.2 &&& ((1 <<< len) - 1)) = 0)

private theorem repeat_covers {W : Finset ℕ} {lo hi h A B : ℕ} (hp : Pairs W)
    (hs : lo + hi = 23999068) (hb : W ⊆ Icc lo hi)
    (hc : Covers W lo hi h A B) (k : ℕ) :
    Covers W lo hi h (repeatStep h k A B).1 (repeatStep h k A B).2 := by
  induction k generalizing A B with
  | zero => exact hc
  | succ k ih =>
    rw [repeatStep]
    exact ih (step_covers hp hs hb hc)

private theorem block_bit {i len : ℕ} (hi : i < len) :
    (((1 : ℕ) <<< len) - 1).testBit i = true := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private theorem block_start {W : Finset ℕ} {lo hi off h : ℕ}
    (hs : W ⊆ U) (hb : W ⊆ Icc lo hi)
    (hl : lo = 8000000 + off) (hu : hi = 15999068 - off) :
    Covers W lo hi h
      ((lowAllowed >>> off) &&& ((1 <<< (min h (hi - lo) + 1)) - 1))
      ((highAllowed >>> off) &&& ((1 <<< (min h (hi - lo) + 1)) - 1)) := by
  constructor
  · intro w hw ht
    have hw' := mem_Icc.mp (hb hw)
    have hh : w - lo < min h (hi - lo) + 1 :=
      Nat.lt_succ_of_le (le_min ht (by omega))
    have he : off + (w - lo) = w - 8000000 := by omega
    rw [Nat.testBit_and, Nat.testBit_shiftRight, he, low_bit (hs hw), block_bit hh] <;> rfl
  · intro w hw ht
    have hw' := mem_Icc.mp (hb hw)
    have hh : hi - w < min h (hi - lo) + 1 :=
      Nat.lt_succ_of_le (le_min ht (by omega))
    have he : off + (hi - w) = 15999068 - w := by omega
    have hu' : w ≤ 15999068 := by omega
    rw [Nat.testBit_and, Nat.testBit_shiftRight, he, high_bit (hs hw) hu', block_bit hh] <;> rfl

private theorem block_absent {A B i len : ℕ}
    (hc : (A &&& B &&& ((1 <<< len) - 1)) = 0)
    (ha : A.testBit i = true) (hb : B.testBit i = true) (hi : i < len) : False := by
  have hz : (A &&& B &&& ((1 <<< len) - 1)).testBit i = true := by
    rw [Nat.testBit_and, Nat.testBit_and, ha, hb, block_bit hi] <;> rfl
  rw [hc, Nat.zero_testBit] at hz
  contradiction

theorem clear_block {W : Finset ℕ} (hp : Pairs W) (hs : W ⊆ U) (hne : W.Nonempty)
    (he : W.min' hne + W.max' hne = 23999068) (off h k len : ℕ)
    (hoff : off ≤ 3999534) (hlen : len ≤ h + 1) (hc : clear off h k len = true)
    (hl : 8000000 + off ≤ W.min' hne) : 8000000 + off + len ≤ W.min' hne := by
  let lo := 8000000 + off
  let hi := 15999068 - off
  have hsum : lo + hi = 23999068 := by unfold lo hi; omega
  have hb : W ⊆ Icc lo hi := by
    intro w hw
    have hmin := Finset.min'_le W w hw
    have hmax := Finset.le_max' W w hw
    apply mem_Icc.mpr
    unfold lo hi
    omega
  let mask : ℕ := (1 <<< (min h (hi - lo) + 1)) - 1
  let A := (lowAllowed >>> off) &&& mask
  let B := (highAllowed >>> off) &&& mask
  let z := repeatStep h k A B
  have hinit : Covers W lo hi h A B :=
    block_start (off := off) hs hb rfl rfl
  have hz : Covers W lo hi h z.1 z.2 := repeat_covers hp hsum hb hinit k
  have hclear : (z.1 &&& z.2 &&& ((1 <<< len) - 1)) = 0 := by
    apply of_decide_eq_true
    exact hc
  by_contra! hsmall
  have hlen' : W.min' hne - lo < len := by unfold lo; omega
  have heq : hi - W.max' hne = W.min' hne - lo := by omega
  have ha := hz.1 _ (Finset.min'_mem W hne) (by omega)
  have hh := hz.2 _ (Finset.max'_mem W hne) (by omega)
  rw [heq] at hh
  exact block_absent hclear ha hh hlen'

end GW5
