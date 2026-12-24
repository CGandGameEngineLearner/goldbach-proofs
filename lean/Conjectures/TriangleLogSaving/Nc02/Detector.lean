import Mathlib
import Conjectures.TriangleLogSaving.Ks03
import Conjectures.TriangleLogSaving.Nc01

/- SPDX-License-Identifier: Apache-2.0
Extend the Ks03 packed rank proof with the nine functionals from Nc01.
The key fact is universal over all 178 admissible four-row supports,
including erasures outside their union. -/
namespace MenuRank
open Finset Extra
open ProjectionRows (Probe probes nine)
def index (q : Fin 9) : ℕ := [2,3,4,22,23,24,44,45,46].getD q.val 0
def pick (q : Fin 9) := probes.getD (index q) ⟨0,0,0,0,0⟩

lemma pick_mem (q : Fin 9) : pick q ∈ probes := by
  have hi : index q < probes.length := (by decide +kernel : ∀ x, index x < probes.length) q
  rw [pick,List.getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem _

lemma cover : ∀ y ∈ nine, ∃ q : Fin 9, (pick q).x = y := by decide +kernel

def column5 (q : Fin 9) (i : ℕ) : GVec :=
  ![vec i 0,vec i 1,vec i 2,vec i 3,(pick q).val i]

def packedFor (q : Fin 9) : GVec := fun p =>
  (List.range 176).foldr (fun i z => column5 q i p + 2^160*z) 0

def pack5 (q : Fin 9) : GVec :=
  if q = 0 then packedFor 0 else
  if q = 1 then packedFor 1 else
  if q = 2 then packedFor 2 else
  if q = 3 then packedFor 3 else
  if q = 4 then packedFor 4 else
  if q = 5 then packedFor 5 else
  if q = 6 then packedFor 6 else
  if q = 7 then packedFor 7 else
  packedFor 8

def above (q : Fin 9) (r : ℕ) : GVec := fun p => (pack5 q p + high r) / (2*high r)
def residue (q : Fin 9) (r : ℕ) : GVec := fun p =>
  pack5 q p - 2*high r * above q r p - width r * column5 q r p

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
lemma bounds : ∀ q : Fin 9, ∀ r : Fin 175, ∀ p : Fin 5,
    |residue q r p| * 2^125 ≤ width r := by decide +kernel

lemma error {a : GVec} (h : Extra.small a) (q : Fin 9) {r : ℕ} (hr : r < 175) :
    |2 * bil a (residue q r)| ≤ width r := by
  have t (p) : 16 * |a p * residue q r p| ≤ width r := by
    rw [abs_mul]
    have v := mul_le_mul_of_nonneg_right (h p) (abs_nonneg (residue q r p))
    have u : |residue q r p| * 2^125 ≤ width r := bounds q ⟨r,hr⟩ p
    linarith only [v,u,abs_nonneg (residue q r p)]
  have w (p) := (abs_le.mp (le_refl |a p * residue q r p|))
  unfold bil
  rw [abs_le]
  constructor <;> linarith only [t 0,t 1,t 2,t 3,t 4,w 0,w 1,w 2,w 3,w 4,
    show 0 ≤ width r by unfold width; positivity]

def testBitPair (q : Fin 9) (a : GVec) :=
  (bias + 2*bil a (pack5 q)).toNat &&& (bias - 2*bil a (pack5 q)).toNat &&& heads

set_option maxHeartbeats 2400000 in
lemma bit_pair {q : Fin 9} {a : GVec} (h : Extra.small a)
    (hp : 0 ≤ bias + 2*bil a (pack5 q)) (hn : 0 ≤ bias - 2*bil a (pack5 q))
    {r : ℕ} (hr : r < 175) (z : bil a (column5 q r) = 0) :
    (testBitPair q a).testBit (pos r) = true := by
  have d : digitOK r := digit_valid ⟨r,by omega⟩
  have eq : bil a (pack5 q) = bil a (residue q r) + 2*high r * bil a (above q r) := by
    calc
      _ = bil a (residue q r) + 2*high r * bil a (above q r) +
          width r * bil a (column5 q r) := by unfold bil residue; ring
      _ = _ := by rw [z,mul_zero,add_zero]
  have lift (s : ℤ) (sign : s = 1 ∨ s = -1)
      (lo : 0 ≤ bias + s * (2*bil a (pack5 q))) :
      (bias + s * (2*bil a (pack5 q))).toNat.testBit (pos r) = true := by
    have step : high r = 2^pos r := rfl
    have bd : 3 * width r < high r := by
      rw [high_eq]
      exact mul_lt_mul_of_pos_right (by decide) (by unfold width;positivity)
    have cap := abs_le.mp (error h q hr)
    apply upper_bit (y:=bias % (2*high r) + s * (2*bil a (residue q r)))
      (h:=bias / (2*high r) + s * (2*bil a (above q r))) lo
    · rw [← step,eq]
      linear_combination -(Int.emod_add_mul_ediv bias (2*high r))
    · rw [← step]
      rcases sign with rfl|rfl <;> linarith only [d.2.1,cap]
    rw [← step]
    rcases sign with rfl|rfl <;> linarith only [d.2.2.1,cap,bd]
  have p := lift 1 (.inl rfl) (by rwa [one_mul])
  have n := lift (-1) (.inr rfl) (by rwa [neg_one_mul,← sub_eq_add_neg])
  rw [one_mul] at p
  rw [neg_one_mul,← sub_eq_add_neg] at n
  rw [testBitPair,Nat.testBit_and,Nat.testBit_and,p,n,d.1]
  rfl



def safe (q : Fin 9) (a : GVec) (s : ℕ) : Bool :=
  decide (Extra.small a ∧ 0 ≤ bias + 2*bil a (pack5 q) ∧ 0 ≤ bias - 2*bil a (pack5 q)) &&
    (testBitPair q a ||| s == s)


lemma rule {q : Fin 9} {a : GVec} {s r : ℕ}
    (h : safe q a s = true) (hr : r < 175) (hn : ¬ s.testBit (pos r) = true) :
    bil a (column5 q r) ≠ 0 := by
  obtain ⟨hc,eq⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨sm,hp,hn'⟩ := of_decide_eq_true hc
  intro e
  have b := bit_pair sm hp hn' hr e
  apply hn
  have hh := congrArg (fun z : ℕ => z.testBit (pos r)) (beq_iff_eq.mp eq)
  simpa only [Nat.testBit_or,b,Bool.true_or] using hh.symm


def check (i j k l : ℕ) (q : Fin 9) :=
  safe q (normal (column5 q i) (column5 q j) (column5 q k) (column5 q l))
    (2^pos i ||| 2^pos j ||| 2^pos k ||| 2^pos l ||| 2^pos 175)

def cell (n : ℕ) : Prop := ∀ q : Fin 9,
  check (n / 16777216) (n / 65536 % 256) (n / 256 % 256) (n % 256) q = true
instance (n) : Decidable (cell n) := by unfold cell;infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem cells : ∀ a ∈ Balance.table, cell a.1 := by decide +kernel

set_option maxRecDepth 8192 in
theorem verified {i j k l : ℕ} (hi : i < 175) (hj : j < 175) (hk : k < 175) (hl : l < 175)
    (valid : 0 < (Balance.ticket i j k l).1) (q : Fin 9) :
    check i j k l q = true := by
  let n := ((i*256+j)*256+k)*256+l
  have vis : ∃ a ∈ Balance.table, a.1 = n := by
    by_contra! bad
    have h : Balance.table.lookup n = none := List.lookup_eq_none_iff.mpr
      fun a ha => bne_iff_ne.mpr (bad a ha).symm
    change 0 < ((Balance.table.lookup n).getD (0,[])).1 at valid
    rw [h] at valid
    exact (Nat.lt_irrefl 0) valid
  obtain ⟨a,ha,eq⟩ := vis
  have ok := cells a ha q
  rw [eq,show n / 16777216 = i by unfold n; omega,
    show n / 65536 % 256 = j by unfold n; omega,
    show n / 256 % 256 = k by unfold n; omega,
    show n % 256 = l by unfold n; omega] at ok
  exact ok
end MenuRank
