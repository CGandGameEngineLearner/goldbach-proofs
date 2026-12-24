import Conjectures.TriangleLogSaving.Kb02.Frame
import Conjectures.TriangleLogSaving.Kb02.Wedge
/- SPDX-License-Identifier: Apache-2.0
   The angular tests below use a five-dimensional variant of the
   four-dimensional method in Je01 (SHA256 2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365).
   The fifth column tracks the additional redundancy of the new design. -/
namespace Extra

open Finset
def vec (i : ℕ) (l : Fin 5) := adj (171 + l.val) i
def lanes (l : Fin 5) : ℤ :=
  (List.range 176).foldr (fun r t => vec r l + 2^160*t) 0
def steps : ℕ := (2^(160*176)-1)/(2^160-1)
def heads : ℕ := steps * 2^159
def bias : ℤ := ↑(heads + steps)
def pos (r : ℕ) := 160*r+159
def width (r : ℕ) : ℤ := 2^(160*r)
def high (r : ℕ) : ℤ := 2^(pos r)
def upper (r : ℕ) (l : Fin 5) : ℤ := (lanes l + high r)/(2*high r)
def tailD (r : ℕ) (l : Fin 5) : ℤ :=
  lanes l - 2*high r * upper r l - width r * vec r l

def digitOK (r : ℕ) : Prop :=
  heads.testBit (pos r) = true ∧
  high r + width r ≤ bias % (2*high r) ∧
  bias % (2*high r) ≤ high r + 2*width r ∧
  ∀ l : Fin 5, |tailD r l| * 2^125 ≤ width r
instance (r : ℕ) : Decidable (digitOK r) := by unfold digitOK;infer_instance

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma digit_valid : ∀ r : Fin 176, digitOK r := by decide +kernel

def small (a : GVec) : Prop := ∀ i, |a i| ≤ 2^116
instance (a : GVec) : Decidable (small a) := by unfold small;infer_instance

def both (a : GVec) : ℕ :=
  (bias + 2*bil a lanes).toNat &&& (bias - 2*bil a lanes).toNat &&& heads
def signedOK (a : GVec) : Prop :=
  small a ∧ 0 ≤ bias + 2*bil a lanes ∧ 0 ≤ bias - 2*bil a lanes
instance (a : GVec) : Decidable (signedOK a) := by unfold signedOK;infer_instance


lemma upper_bit {p : ℕ} {t h y : ℤ} (ht : 0 ≤ t)
    (he : t = y + 2*(2:ℤ)^p*h) (hl : 2^p ≤ y) (hu : y < 2*2^p) :
    t.toNat.testBit p = true := by
  have hmod : ((t.toNat % 2^(p+1) : ℕ) : ℤ) = y := by
    rw [Int.natCast_emod,Int.toNat_of_nonneg ht,Int.natCast_pow,show ((2:ℕ):ℤ)=2 by rfl,pow_succ',
      he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (le_trans (by positivity) hl) hu]
  have lo : 1*2^p ≤ t.toNat % 2^(p+1) := by
    rw [one_mul]
    exact_mod_cast hl.trans_eq hmod.symm
  have hi : t.toNat % 2^(p+1) < (1+1)*2^p := by
    rw [show 1+1=2 by rfl,← pow_succ']
    exact Nat.mod_lt _ (by positivity)
  have hb := Nat.testBit_mod_two_pow t.toNat (p+1) p
  simpa [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt_le lo hi] using hb.symm

lemma high_eq (r : ℕ) : high r = 2^159*width r := by
  rw [high,pos,pow_add,mul_comm,width]

lemma no_carry {r : ℕ} (h : digitOK r) {a : GVec} (ha : small a) :
    |2*bil a (tailD r)| ≤ width r := by
  have he (i) : |a i * tailD r i| * 16 ≤ width r := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_right (ha i) (abs_nonneg (tailD r i))
    linarith [h.2.2.2 i,abs_nonneg (tailD r i)]
  have hb (i) := abs_le.mp (show |a i*tailD r i| ≤ width r / 16 from
    (Int.le_ediv_iff_mul_le (by decide : (0:ℤ)<16)).mpr (he i))
  unfold bil
  rw [abs_le]
  constructor <;> linarith [hb 0,hb 1,hb 2,hb 3,hb 4,Int.emod_nonneg (width r) (by decide : (16:ℤ) ≠ 0),
    Int.emod_add_mul_ediv (width r) 16]


-- The two packed integers use the same positive bias. If the dot
-- product in lane r vanishes, the signed lower digits can move the
-- residue by at most one unit of that lane, so both high bits are set.
-- Only this implication is required for a certificate of independence.
lemma zero_bit {r : ℕ} (hr : r ∈ I) {a : GVec} (ha : signedOK a)
    (hz : bil a (vec r) = 0) : (both a).testBit (pos r) = true := by
  have h : digitOK r := digit_valid ⟨_,mem_range.mp hr⟩
  have eq : bil a lanes = bil a (tailD r) + 2*high r*bil a (upper r) := by
    calc
      _ = bil a (tailD r) + 2*high r*bil a (upper r) + width r*bil a (vec r) := by
        unfold bil tailD; ring
      _ = _ := by rw [hz,mul_zero,add_zero]
  have hq := Int.emod_add_mul_ediv bias (2*high r)
  have hd := abs_le.mp (no_carry h ha.1)
  have hh : 3*width r < high r := by
    rw [high_eq]
    exact mul_lt_mul_of_pos_right (by decide) (by unfold width; positivity)
  have hp : high r = 2^(pos r) := rfl
  have L : (bias + 2*bil a lanes).toNat.testBit (pos r) = true := by
    apply upper_bit (y:=bias % (2*high r) + 2*bil a (tailD r))
      (h:=bias/(2*high r)+2*bil a (upper r)) ha.2.1
    · rw [← hp,eq];linear_combination -hq
    · rw [← hp];linarith [h.2.1]
    · rw [← hp];linarith [h.2.2.1]
  have M : (bias - 2*bil a lanes).toNat.testBit (pos r) = true := by
    apply upper_bit (y:=bias % (2*high r) - 2*bil a (tailD r))
      (h:=bias/(2*high r)-2*bil a (upper r)) ha.2.2
    · rw [← hp,eq];linear_combination -hq
    · rw [← hp];linarith [h.2.1]
    · rw [← hp];linarith [h.2.2.1]
  rw [both,Nat.testBit_and,Nat.testBit_and,L,M,h.1]
  rfl


end Extra
