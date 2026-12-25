import Mathlib.Tactic.Positivity
import Conjectures.TriangleLogSaving.Jg13.LaneBase
import Conjectures.TriangleLogSaving.Jg13.LaneExt0

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13K
abbrev GVec := Fin 5 → ℤ
def mkV (a b c d e : ℤ) : GVec :=
  fun i => match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e
def bil (a b : GVec) := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4
def minor (a b c : GVec) (i j k : Fin 5) : ℤ :=
  a i * (b j * c k - b k * c j) - a j * (b i * c k - b k * c i) + a k * (b i * c j - b j * c i)
def cofac (a b c d : GVec) (i j k l : Fin 5) : ℤ :=
  a i * minor b c d j k l - a j * minor b c d i k l +
  a k * minor b c d i j l - a l * minor b c d i j k
def normal (a b c d : GVec) : GVec :=
  mkV (cofac a b c d 1 2 3 4) (-cofac a b c d 0 2 3 4) (cofac a b c d 0 1 3 4) (-cofac a b c d 0 1 2 4) (cofac a b c d 0 1 2 3)

open Finset
def nFlags : ℕ := 3
def extraList : List ℕ := [171, 0, 65]
def extra (o : Fin nFlags) : ℕ := extraList.getD o.val 171
def vecAt (o : Fin nFlags) (i : ℕ) : GVec :=
  mkV ((vec i).1) ((vec i).2.1) ((vec i).2.2.1) ((vec i).2.2.2.1) (adj (extra o) i)
def extraLanes : List ℤ := extLanes0
def lanes (o : Fin nFlags) : GVec :=
  mkV lane0 lane1 lane2 lane3 (extraLanes.getD o.val 0)
def laneBits : ℕ := 160
def smallBits : ℕ := 116
def tailExp : ℕ := 125
def steps : ℕ := (2 ^ (160 * 175) - 1) / (2 ^ 160 - 1)
def heads : ℕ := steps * 2 ^ 159
def bias : ℤ := ↑(heads + steps)
def pos (r : ℕ) := 160 * r + 159
def width (r : ℕ) : ℤ := 2 ^ (160 * r)
def high (r : ℕ) : ℤ := 2 ^ (pos r)
def upper (o : Fin nFlags) (r : ℕ) (l : Fin 5) : ℤ := (lanes o l + high r) / (2 * high r)
def tailD (o : Fin nFlags) (r : ℕ) (l : Fin 5) : ℤ :=
  lanes o l - 2 * high r * upper o r l - width r * vecAt o r l

def digitOK (o : Fin nFlags) (r : ℕ) : Prop :=
  heads.testBit (pos r) = true ∧
  high r + width r ≤ bias % (2 * high r) ∧
  bias % (2 * high r) ≤ high r + 2 * width r ∧
  ∀ l : Fin 5, |tailD o r l| * 2 ^ tailExp ≤ width r
instance (o : Fin nFlags) (r : ℕ) : Decidable (digitOK o r) := by unfold digitOK; infer_instance

set_option maxHeartbeats 380000000 in
set_option maxRecDepth 8192 in
private lemma digit_valid_0 : ∀ r : Fin 175, digitOK ⟨0, by unfold nFlags; decide⟩ r := by decide +kernel

set_option maxHeartbeats 380000000 in
set_option maxRecDepth 8192 in
private lemma digit_valid_1 : ∀ r : Fin 175, digitOK ⟨1, by unfold nFlags; decide⟩ r := by decide +kernel

set_option maxHeartbeats 380000000 in
set_option maxRecDepth 8192 in
private lemma digit_valid_2 : ∀ r : Fin 175, digitOK ⟨2, by unfold nFlags; decide⟩ r := by decide +kernel

lemma digit_valid : ∀ o : Fin nFlags, ∀ r : Fin 175, digitOK o r := by
  intro o r
  rcases o with ⟨ov, ho⟩
  unfold nFlags at ho
  by_cases h0 : ov = 0
  · subst h0; exact digit_valid_0 r
  by_cases h1 : ov = 1
  · subst h1; exact digit_valid_1 r
  by_cases h2 : ov = 2
  · subst h2; exact digit_valid_2 r
  omega

def small (a : GVec) : Prop := ∀ i, |a i| ≤ 2 ^ smallBits
instance (a : GVec) : Decidable (small a) := by unfold small; infer_instance

def both (o : Fin nFlags) (a : GVec) : ℕ :=
  (bias + 2 * bil a (lanes o)).toNat &&& (bias - 2 * bil a (lanes o)).toNat &&& heads
def signedOK (o : Fin nFlags) (a : GVec) : Prop :=
  small a ∧ 0 ≤ bias + 2 * bil a (lanes o) ∧ 0 ≤ bias - 2 * bil a (lanes o)
instance (o : Fin nFlags) (a : GVec) : Decidable (signedOK o a) := by unfold signedOK; infer_instance

lemma upper_bit {p : ℕ} {t h y : ℤ} (ht : 0 ≤ t)
    (he : t = y + 2 * (2 : ℤ) ^ p * h) (hl : 2 ^ p ≤ y) (hu : y < 2 * 2 ^ p) :
    t.toNat.testBit p = true := by
  have hmod : ((t.toNat % 2 ^ (p + 1) : ℕ) : ℤ) = y := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg ht, Int.natCast_pow, show ((2 : ℕ) : ℤ) = 2 by rfl, pow_succ',
      he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (le_trans (by positivity) hl) hu]
  have lo : 1 * 2 ^ p ≤ t.toNat % 2 ^ (p + 1) := by
    rw [one_mul]
    exact_mod_cast hl.trans_eq hmod.symm
  have hi : t.toNat % 2 ^ (p + 1) < (1 + 1) * 2 ^ p := by
    rw [show 1 + 1 = 2 by rfl, ← pow_succ']
    exact Nat.mod_lt _ (by positivity)
  have hb := Nat.testBit_mod_two_pow t.toNat (p + 1) p
  simpa [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt_le lo hi] using hb.symm

lemma high_eq (r : ℕ) : high r = 2 ^ 159 * width r := by
  rw [high, pos, pow_add, mul_comm, width]

lemma no_carry {o : Fin nFlags} {r : ℕ} (h : digitOK o r) {a : GVec} (ha : small a) :
    |2 * bil a (tailD o r)| ≤ width r := by
  have hpow : (2 : ℤ) ^ smallBits * 16 ≤ (2 : ℤ) ^ tailExp := by
    unfold smallBits tailExp; norm_num
  have he (i) : |a i * tailD o r i| * 16 ≤ width r := by
    rw [abs_mul]
    have h1 : |a i| * |tailD o r i| * 16 ≤ ((2 : ℤ) ^ smallBits * 16) * |tailD o r i| := by
      have hh := mul_le_mul_of_nonneg_right (ha i) (abs_nonneg (tailD o r i))
      linarith
    have h2 : ((2 : ℤ) ^ smallBits * 16) * |tailD o r i| ≤ (2 : ℤ) ^ tailExp * |tailD o r i| :=
      mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
    linarith [h.2.2.2 i]
  have hb (i) := abs_le.mp (show |a i * tailD o r i| ≤ width r / 16 from
    (Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 16)).mpr (he i))
  unfold bil
  rw [abs_le]
  constructor <;> linarith [hb 0, hb 1, hb 2, hb 3, hb 4,
    Int.emod_nonneg (width r) (by decide : (16 : ℤ) ≠ 0),
    Int.emod_add_mul_ediv (width r) 16]

lemma zero_bit {o : Fin nFlags} {r : ℕ} (hr : r ∈ I) {a : GVec} (ha : signedOK o a)
    (hz : bil a (vecAt o r) = 0) : (both o a).testBit (pos r) = true := by
  have h : digitOK o r := digit_valid o ⟨_, mem_range.mp hr⟩
  have eq : bil a (lanes o) = bil a (tailD o r) + 2 * high r * bil a (upper o r) := by
    calc
      _ = bil a (tailD o r) + 2 * high r * bil a (upper o r) + width r * bil a (vecAt o r) := by
        unfold bil tailD; ring
      _ = _ := by rw [hz, mul_zero, add_zero]
  have hq := Int.emod_add_mul_ediv bias (2 * high r)
  have hd := abs_le.mp (no_carry h ha.1)
  have hh : 3 * width r < high r := by
    rw [high_eq]
    exact mul_lt_mul_of_pos_right (by decide) (by unfold width; positivity)
  have hp : high r = 2 ^ (pos r) := rfl
  have L : (bias + 2 * bil a (lanes o)).toNat.testBit (pos r) = true := by
    apply upper_bit (y := bias % (2 * high r) + 2 * bil a (tailD o r))
      (h := bias / (2 * high r) + 2 * bil a (upper o r)) ha.2.1
    · rw [← hp, eq]; linear_combination -hq
    · rw [← hp]; linarith [h.2.1]
    · rw [← hp]; linarith [h.2.2.1]
  have M : (bias - 2 * bil a (lanes o)).toNat.testBit (pos r) = true := by
    apply upper_bit (y := bias % (2 * high r) - 2 * bil a (tailD o r))
      (h := bias / (2 * high r) - 2 * bil a (upper o r)) ha.2.2
    · rw [← hp, eq]; linear_combination -hq
    · rw [← hp]; linarith [h.2.1]
    · rw [← hp]; linarith [h.2.2.1]
  rw [both, Nat.testBit_and, Nat.testBit_and, L, M, h.1]
  rfl

end JG13K
