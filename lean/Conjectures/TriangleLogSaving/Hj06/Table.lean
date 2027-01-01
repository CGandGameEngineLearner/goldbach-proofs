import Conjectures.TriangleLogSaving.Hj06.Rank
import Conjectures.TriangleLogSaving.Hj05.CodeTable
import Conjectures.TriangleLogSaving.Hj05.DataQ
namespace H6

def read (z x : Nat) : Nat :=
  let off := Nat.land (Nat.shiftRight z (Nat.mul 10 x)) 1023
  Nat.land cut (Nat.shiftRight z (Nat.add 40960 (Nat.shiftLeft off 7)))

def branch (mid : Nat) (left right : Nat → Nat) (k : Nat) : Nat :=
  bif Nat.ble mid k then right k else left k

def bitAt (v x : Nat) := Nat.land 1 (Nat.shiftRight v x)

def checkQR (base x r : Nat) : Nat → Bool
  | 0 => true
  | i+1 =>
    let word := Nat.land (Nat.shiftRight (H5.fastCol i) base) (H5.ones 512)
    Nat.beq (bitAt word x) (bitAt r i) && checkQR base x r i

def checkTable (base offset z : Nat) : Nat → Bool
  | 0 => true
  | x+1 =>
    let qm := Nat.land (Nat.shiftRight H5.dataQ base) (H5.ones 512)
    (bif Nat.beq (bitAt qm x) 1 then
      checkQR base x (read z (Nat.add offset x)) 127 else true) &&
        checkTable base offset z x

def agree (k r : ℕ) : Prop :=
  ∀ i < 127, r.testBit i = (H5.fastCol i).testBit k

def piece (i z a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x < b → H5.dataQ.testBit (4096*i+x) = true →
    agree (4096*i+x) (read z x)

def covers (a b : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → piece i (f i) 0 4096

def fetch (f : ℕ → ℕ) (k : ℕ) := read (f (Nat.shiftRight k 12)) (Nat.land k 4095)

theorem bitAt_true (v x : ℕ) : bitAt v x = 1 ↔ v.testBit x = true := by
  change 1 &&& (v >>> x) = 1 ↔ _
  rw [Nat.one_and_eq_mod_two, Nat.mod_two_eq_one_iff_testBit_zero,
    Nat.testBit_shiftRight, Nat.add_zero]

private theorem local_bit (base v x : ℕ) (hx : x < 512) :
    bitAt (Nat.land (Nat.shiftRight v base) (H5.ones 512)) x = 1 ↔
      v.testBit (base+x) = true := by
  rw [bitAt_true]
  change ((v >>> base) &&& H5.ones 512).testBit x = true ↔ _
  rw [H5.ones, Nat.shiftLeft_eq, Nat.one_mul]
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hx, Bool.and_true]

private theorem qr_ok (base x r : ℕ) (hx : x < 512) (n : ℕ)
    (h : checkQR base x r n = true) :
    ∀ i < n, r.testBit i = (H5.fastCol i).testBit (base+x) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [checkQR, Bool.and_eq_true, Nat.beq_eq] at h
    intro i hi
    by_cases he : i = n
    · subst i
      rw [Bool.eq_iff_iff, ← bitAt_true, ← local_bit _ _ _ hx, h.1]
    · exact ih h.2 i (by omega)

private theorem table_ok (base off z n : ℕ) (hn : n ≤ 512)
    (h : checkTable base off z n = true) :
    ∀ x < n, H5.dataQ.testBit (base+x) = true →
      agree (base+x) (read z (off+x)) := by
  induction n with
  | zero => intro x hx; omega
  | succ n ih =>
    rw [checkTable, Bool.and_eq_true] at h
    intro x hx hq
    by_cases he : x = n
    · subst x
      have ha := h.1
      have hb := (local_bit _ _ _ (by omega : n < 512)).mpr hq
      rw [show Nat.beq (bitAt (Nat.land (Nat.shiftRight H5.dataQ base)
        (H5.ones 512)) n) 1 = true from (Nat.beq_eq).mpr hb] at ha
      exact qr_ok base _ _ (by omega : n < 512) 127 ha
    · exact ih (by omega) h.2 _ (by omega) hq

theorem segment (i z a : ℕ)
    (h : checkTable (4096*i+a) a z 512 = true) : piece i z a (a+512) := by
  intro x hx h' hq
  have he : 4096*i+a+(x-a) = 4096*i+x := by omega
  have hall := table_ok _ _ _ _ (by decide : 512 ≤ 512) h (x-a) (by omega)
  rw [he, show a+(x-a)=x by omega] at hall
  exact hall hq

theorem joinPiece {i z a b c : ℕ} (h : piece i z a b) (h' : piece i z b c) :
    piece i z a c := by
  intro x hx hxc
  by_cases hs : x < b
  · exact h x hx hs
  · exact h' x (by omega) hxc

theorem leaf {i z : ℕ} (h : piece i z 0 4096) : covers i (i+1) (fun _ => z) := by
  intro j hj hj'
  have : j = i := by omega
  subst j
  exact h

theorem glue {a m b : ℕ} {f g : ℕ → ℕ} (h : covers a m f)
    (h' : covers m b g) : covers a b (branch m f g) := by
  intro i hi hi'
  by_cases hm : m ≤ i
  · have hb : Nat.ble m i = true := Nat.ble_eq.mpr hm
    rw [branch,hb]
    exact h' i hm hi'
  · have hb : Nat.ble m i = false := by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; exact hm
    rw [branch,hb]
    exact h i hi (by omega)

theorem table_fetch {f : ℕ → ℕ} (h : covers 0 192 f) (k : ℕ) (hk : k < 786432)
    (hq : H5.dataQ.testBit k = true) : agree k (fetch f k) := by
  have hm := Nat.and_two_pow_sub_one_eq_mod k 12
  have ht := Nat.shiftRight_eq_div_pow k 12
  rw [show 2^12 = (4096:ℕ) by decide, show (4096:ℕ)-1=4095 by decide] at hm
  rw [show 2^12 = (4096:ℕ) by decide] at ht
  change Nat.shiftRight k 12 = k / 4096 at ht
  change Nat.land k 4095 = k % 4096 at hm
  rw [fetch, ht, hm]
  have ha := h (k / 4096) (by omega) (by omega) (k % 4096) (by omega) (by omega)
  rw [Nat.div_add_mod] at ha
  exact ha hq

end H6
