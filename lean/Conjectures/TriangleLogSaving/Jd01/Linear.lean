import Mathlib
import Conjectures.TriangleLogSaving.Jg07
import Conjectures.TriangleLogSaving.Jd01.Dual
import Conjectures.TriangleLogSaving.Jd01.Screened
import Conjectures.TriangleLogSaving.Jd01.Collected

/- Relate both elimination tables to sums over the original rows. The packed weight and the admissible supports are derived, not assumed. -/

namespace JD
open JG11 Finset

lemma eq_wt (v : ℕ) (F : Finset ℕ) (hs : F ⊆ range 56)
    (h : ∀ j, dig v j = if j ∈ F then 1 else 0) : wt v = F.card := by
  have e : ((List.range 56).filter v.testBit).toFinset = F := by
    ext j
    rw [List.mem_toFinset,List.mem_filter,List.mem_range]
    have he := h j
    by_cases hj : j ∈ F
    · have bit : v.testBit j = true := by
        cases hv : v.testBit j <;> simp [dig,hv,hj] at he ⊢
      exact ⟨fun _ => hj,fun _ => ⟨mem_range.mp (hs hj),bit⟩⟩
    · have bit : v.testBit j = false := by
        cases hv : v.testBit j <;> simp [dig,hv,hj] at he ⊢
      simp [bit,hj]
  have m := congrArg Finset.card e
  rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)] at m
  exact m

def partsSum (m : ℕ) (F : Finset ℕ) (j : ℕ) := ∑ i ∈ F, dig (code m (i+28)) j

lemma avoid_sound (l : List ℕ) (m v : ℕ) (F : Finset ℕ) (hs : F ⊆ range 56)
    (hc : ∀ i ∈ F, i ∈ l ∨ code m (i+28) = 1 <<< i)
    (hv : ∀ j, dig v j = partsSum m F j) :
    avoidWt l m F.card v = false := by
  induction l generalizing F v with
  | nil =>
    have hw : wt v = F.card := by
      apply eq_wt _ _ hs
      intro j
      rw [hv,partsSum]
      have h : ∀ i ∈ F, dig (code m (i+28)) j = if i = j then 1 else 0 := by
        intro i hi
        rw [(hc i hi).resolve_left (by simp)]
        exact digit_unit i j
      rw [sum_congr rfl h,sum_ite_eq']
    simp [avoidWt,hw]
  | cons i l ih =>
    rw [avoidWt]
    by_cases hi : i ∈ F
    · have hpos := card_pos.mpr ⟨i,hi⟩
      have sub := (erase_subset i F).trans hs
      have hrest : ∀ a ∈ F.erase i, a ∈ l ∨ code m (a+28) = 1 <<< a := by
        intro a ha
        obtain ⟨hn,ha⟩ := mem_erase.mp ha
        simpa only [List.mem_cons,hn,false_or] using hc a ha
      have hv' : ∀ j, dig (v ^^^ code m (i+28)) j = partsSum m (F.erase i) j := by
        intro j
        rw [digit_xor,hv,partsSum,partsSum]
        rw [← sum_erase_add _ _ hi,add_assoc,CharTwo.add_self_eq_zero,add_zero]
      have h := ih _ _ sub hrest hv'
      rw [card_erase_of_mem hi] at h
      simp [h,hpos.ne']
    · have hrest : ∀ a ∈ F, a ∈ l ∨ code m (a+28) = 1 <<< a := by
        intro a ha
        have hn : a ≠ i := by rintro rfl; contradiction
        simpa only [List.mem_cons,hn,false_or] using hc a ha
      simp [ih v F hs hrest hv]
end JD

open Finset
namespace JD
open JRSeven JG11
noncomputable section
open scoped Classical
def pos (x : ℕ) := (range 6).filter fun j => incid x j ≠ 0

set_option maxHeartbeats 5000000 in
lemma dataOK : ∀ x ∈ JRSeven.D, ∀ j ∈ pos x, incid x j ≤ 175 ∧
    ∀ k ∈ pos x, incid x j = incid x k → j = k := by decide +kernel

lemma incid_at (x j : ℕ) : incid x j = entry x j := by
  rw [incid,Nat.shiftRight_eq_div_pow];rfl

lemma pos_image {x : ℕ} (hx : x ∈ JRSeven.D) :
    (pos x).image (fun j => incid x j-1) = I.filter (fun i => x ∈ JRSeven.row i) := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hj' := (mem_filter.mp hj).2
    have hb := (dataOK x hx j hj).1
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),mem_filter.mpr
      ⟨hx,j,(mem_filter.mp hj).1,by rw [← incid_at]; omega⟩⟩
  · intro hi
    obtain ⟨j,hj,e⟩ := (mem_filter.mp (mem_filter.mp hi).2).2
    rw [← incid_at] at e
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,by omega⟩,by omega⟩

lemma fold_dig (w : ℕ → ℕ) (s j : ℕ) (l : List ℕ) (hl : l.Nodup) :
    dig (l.foldr (fun i v => w i ^^^ v) s) j =
      (∑ i ∈ l.toFinset, dig (w i) j) + dig s j := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp hl
    rw [List.foldr_cons,digit_xor,ih hb,List.toFinset_cons,
      sum_insert (by simpa using ha),add_assoc]

lemma expand_read (m j x : ℕ) (hx : x ∈ JRSeven.D) :
    dig (readAt m x) j =
      (∑ i ∈ I, if x ∈ JRSeven.row i then dig (code m i) j else 0) + dig (code m 175) j := by
  let w := fun a => if incid x a == 0 then 0 else code m (incid x a-1)
  change dig ((List.range 6).foldr (fun a v => w a ^^^ v) (code m 175)) j = _
  have hi : Set.InjOn (fun a => incid x a - 1) (↑(pos x) : Set ℕ) := by
    intro a ha b hb h
    have hu := (mem_filter.mp ha).2
    have hv := (mem_filter.mp hb).2
    exact (dataOK x hx a ha).2 b hb (by dsimp at h; omega)
  rw [fold_dig w _ _ _ List.nodup_range,List.toFinset_range, ← sum_filter,
      ← pos_image hx,sum_image hi,pos,sum_filter]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  by_cases he : incid x a = 0 <;> simp [w,he,digit_zero]
end
end JD

namespace JD
open Finset JRSeven JG11
noncomputable section
open scoped Classical

def totalY (Y : ℕ → K) (i : ℕ) := ∑ x ∈ JRSeven.row i, Y x
lemma rhs_equal (c : Candidate) (m : ℕ) (hv : validateOn c m = true)
    (Y : ℕ → K) (ht : ∑ x ∈ JRSeven.D, Y x = 0)
    (hy : ∀ x ∈ JRSeven.D, exterior c x → Y x = 1) (j : ℕ) :
    dig (rhs m) j = ∑ i ∈ I, dig (code m i) j * totalY Y i := by
  rw [rhs,fold_dig (readAt m) 0 j _ List.nodup_range,List.toFinset_range,digit_zero,add_zero]
  have nz (x : ℕ) (hx : x ∈ JRSeven.D) :
      dig (readAt m x) j = dig (readAt m x) j * Y x := by
    have her := List.all_eq_true.mp hv x (List.mem_range.mpr (mem_range.mp hx))
    rcases (Bool.or_eq_true _ _).mp her with e|e
    · rw [hy x hx e,mul_one]
    · simp [eq_of_beq e,digit_zero]
  change (∑ x ∈ JRSeven.D, dig (readAt m x) j) = _
  rw [sum_congr rfl nz]
  rw [sum_congr rfl (fun x hx => congrArg (· * Y x) (expand_read m j x hx))]
  simp only [add_mul,sum_mul,ite_mul,zero_mul]
  rw [sum_add_distrib,← mul_sum,ht,mul_zero,add_zero,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,← mul_sum]
  have he : JRSeven.D.filter (fun x => x ∈ JRSeven.row i) = JRSeven.row i := by
    ext y
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  rw [he,totalY]
end
end JD

namespace JD
open Finset JG11
noncomputable section

def markedRows (c : Candidate) := (List.range 56).filter fun i => c.bits.testBit i
def markSet (c : Candidate) :=
  (markedRows c).foldr (fun i v => ((flags >>> (171*i)) % 2^171) ||| v) 0
def allowedY (c : Candidate) :=
  (List.range 56).filter fun i => (flags >>> (171*i)) &&& markSet c == 0

lemma guard (c : Candidate) (m : ℕ) (free : List ℕ) (ha : accept c m free = true)
    (S : Finset ℕ) (hs : ∀ i ∈ S, i ∈ allowedY c)
    (hn : S.card = 9-c.k)
    (he : ∀ j, dig (rhs m) j = partsSum m S j) : False := by
  have hd : S ⊆ range 56 := by
    intro i hi
    exact mem_range.mpr (List.mem_range.mp (List.mem_filter.mp (hs i hi)).1)
  unfold accept at ha
  dsimp only at ha
  have hh := ((Bool.and_eq_true _ _).mp ha).2
  split at hh
  · rename_i ht
    have hz : partsSum m S 56 = 0 := by
      unfold partsSum
      refine sum_eq_zero fun i hi => ?_
      have hc := eq_of_beq (List.all_eq_true.mp hh i (hs i hi))
      rw [hc,digit_zero]
    have h := (he 56).trans hz
    simp [dig,ht] at h
  · obtain ⟨ok,hw⟩ := (Bool.and_eq_true _ _).mp hh
    have hf : ∀ i ∈ S, i ∈ free ∨ code m (i+28) = 1 <<< i := by
      intro i hi
      simpa only [Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] using
        List.all_eq_true.mp ok i (hs i hi)
    rw [← hn,avoid_sound _ _ _ _ hd hf he] at hw
    contradiction

lemma use_zero (c : Candidate) (m : ℕ) (free : List ℕ) (ha : accept c m free = true)
    (i : ℕ) (hi : i ∈ markedRows c) : code m (i+28) = 0 := by
  exact eq_of_beq (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).1).2 i hi)

lemma check_valid (c : Candidate) (m : ℕ) (free : List ℕ) (ha : accept c m free = true) :
    validateOn c m = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ha).1).1

end
end JD

namespace JD
open Finset JG11 JRSeven
noncomputable section
open scoped Classical
theorem noLift (c : Candidate) (hc : c ∈ hits) (Y : ℕ → K)
    (ht : ∑ x ∈ JRSeven.D, Y x = 0)
    (hy : ∀ x ∈ JRSeven.D, exterior c x → Y x = 1)
    (S : Finset ℕ) (hs : ∀ i ∈ S, i ∈ allowedY c)
    (hn : S.card = 9-c.k)
    (hrow : ∀ i ∈ I, (i < 28 ∨ i-28 ∉ markedRows c) →
      totalY Y i = if i ∈ S.image (·+28) then 1 else 0)
    : False := by
  obtain ⟨m,free,h⟩ := all_candidates c hc
  apply guard c m free h S hs hn
  intro j
  rw [rhs_equal c m (check_valid c m free h) Y ht hy]
  have hterm : ∀ i ∈ I, dig (code m i) j * totalY Y i =
      if i ∈ S.image (·+28) then dig (code m i) j else 0 := by
    intro i hi
    by_cases hx : i < 28 ∨ i-28 ∉ markedRows c
    · rw [hrow i hi hx]
      split <;> simp
    · push Not at hx
      have he := use_zero c m free h (i-28) hx.2
      rw [Nat.sub_add_cancel hx.1] at he
      simp [he,digit_zero]
  have hi : S.image (·+28) ⊆ I := by
    intro i h'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h'
    have hlt := List.mem_range.mp (List.mem_filter.mp (hs a ha)).1
    exact mem_range.mpr (by omega)
  have he : I.filter (· ∈ S.image (·+28)) = S.image (·+28) := by
    ext a
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hi h,h⟩⟩
  rw [sum_congr rfl hterm,← sum_filter,he,sum_image]
  · rfl
  · intro a _ b _ h'
    exact Nat.add_right_cancel h'
end
end JD

namespace JD
open Finset
def Pack (n a : ℕ) : Prop := ∀ i : ℕ, a.testBit i = true → i % 8 = 0 ∧ i < 8 * n

lemma Pack.xor {n a b : ℕ} (ha : Pack n a) (hb : Pack n b) : Pack n (a ^^^ b) := by
  intro i h
  rw [Nat.testBit_xor] at h
  cases he : a.testBit i
  · simp [he] at h
    exact hb i h
  · exact ha i he

lemma Pack.low {n a : ℕ} (ha : Pack n a) :
    a % 256 = if a.testBit 0 then 1 else 0 := by
  change a % 2^8 = _
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases h : i = 0
  · subst i
    cases a.testBit 0 <;> simp
  have one : (1:ℕ).testBit i = false :=
    Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
  have h0 : (decide (i < 8) && a.testBit i) = false := by
    by_cases hi : i < 8
    · have hne : a.testBit i ≠ true := by
        intro ht
        have := (ha i ht).1
        omega
      simp [hne]
    · simp [hi]
  rw [h0]
  split <;> simp [one]

lemma Pack.count {n a : ℕ} (ha : Pack n a) (hn : n < 255) :
    a % 255 = ((range n).filter fun i => a.testBit (8*i)).card := by
  induction n generalizing a with
  | zero =>
    have h : a = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have h : a.testBit i ≠ true := fun hi => by have := (ha i hi).2; omega
      simp [h]
    simp [h]
  | succ n ih =>
    have ht : Pack n (a >>> 8) := by
      intro i h
      rw [Nat.testBit_shiftRight] at h
      have := ha (8+i) h
      constructor <;> omega
    have low := ha.low
    have eq := ih ht (by omega)
    have lim := card_filter_le (range n) (fun i => (a >>> 8).testBit (8*i) = true)
    rw [card_range] at lim
    have e : a = a % 256 + 256 * (a >>> 8) := by
      rw [Nat.shiftRight_eq_div_pow]
      exact (Nat.mod_add_div _ _).symm
    have u : a % 255 = ((a >>> 8) % 255) + (if a.testBit 0 then 1 else 0) := by
      let b := a >>> 8
      let l := if a.testBit 0 then 1 else 0
      have small : l ≤ 1 := by unfold l; split <;> omega
      have eq' : a = b % 255 + l + 255*(b/255+b) := by
        change a % 256 = l at low
        change a = a % 256 + 256*b at e
        omega
      have sm : b % 255 + l < 255 := by unfold b; omega
      exact (congrArg (·% 255) eq').trans (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt sm])
    rw [u,eq,card_filter,card_filter,sum_range_succ']
    simp only [Nat.testBit_shiftRight,Nat.mul_succ,mul_zero,add_comm 8]
end JD

namespace JD
open Finset JRSeven JG11
noncomputable section
open scoped Classical

lemma expand_dual (t : List ℕ) (j x : ℕ) (hx : x ∈ JRSeven.D) :
    dig (readDual t x) j =
      (∑ i ∈ I, if x ∈ JRSeven.row i then dig (t.getD i 0) j else 0) + dig (t.getD 175 0) j := by
  let w := fun a => if incid x a == 0 then 0 else t.getD (incid x a-1) 0
  change dig ((List.range 6).foldr (fun a v => w a ^^^ v) (t.getD 175 0)) j = _
  have hi : Set.InjOn (fun a => incid x a - 1) (↑(pos x) : Set ℕ) := by
    intro a ha b hb h
    have hu := (mem_filter.mp ha).2
    have hv := (mem_filter.mp hb).2
    exact (dataOK x hx a ha).2 b hb (by dsimp at h; omega)
  rw [fold_dig w _ _ _ List.nodup_range,List.toFinset_range, ← sum_filter,
      ← pos_image hx,sum_image hi,pos,sum_filter]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  by_cases he : incid x a = 0 <;> simp [w,he,digit_zero]

lemma dual_total (t : List ℕ) (X : ℕ → K) (ht : ∑ x ∈ JRSeven.D, X x = 0) (j : ℕ) :
    ∑ x ∈ JRSeven.D, dig (readDual t x) j * X x = ∑ i ∈ I, dig (t.getD i 0) j * totalY X i := by
  rw [sum_congr rfl (fun x hx => congrArg (· * X x) (expand_dual t j x hx))]
  simp only [add_mul,sum_mul,ite_mul,zero_mul]
  rw [sum_add_distrib,← mul_sum,ht,mul_zero,add_zero,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,← mul_sum]
  have he : JRSeven.D.filter (fun x => x ∈ JRSeven.row i) = JRSeven.row i := by
    ext y
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  rw [he,totalY]

lemma read_valid {x : ℕ} (hx : x ∈ JRSeven.D) :
    readDual A x = (1 <<< (8*x)) ^^^ (if x == 170 then flip else 0) ∧ readDual H x = 0 := by
  simpa only [Bool.and_eq_true,beq_iff_eq] using List.all_eq_true.mp check_dual x
    (List.mem_range.mpr (mem_range.mp hx))

def tile (i : ℕ) := base.getD i ⟨0,0,0,0,0⟩
set_option maxHeartbeats 2000000 in
theorem tiles : ∀ i ∈ range 56, tile i ∈ base ∧ (tile i).lo = 2^i ∧
    (tile i).name = 2^i ∧ (tile i).key = H.getD (i+28) 0 ∧ (tile i).word = A.getD (i+28) 0 ∧
    (tile i).uses = JRSeven.c (i+28) ∧ (tile i).uses = (flags >>> (171*i)) % 2^171 := by
  decide +kernel

lemma collect_sum (l : List ℕ) (hn : l.Nodup) (hl : ∀ i ∈ l, i < 56) (j : ℕ) :
    dig (collect (l.map tile)).key j = ∑ i ∈ l.toFinset, dig (H.getD (i+28) 0) j ∧
    dig (collect (l.map tile)).word j = ∑ i ∈ l.toFinset, dig (A.getD (i+28) 0) j := by
  induction l with
  | nil => simp [collect,digit_zero]
  | cons i l ih =>
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp hn
    obtain ⟨hu,hv⟩ := ih hb (fun i hi => hl i (List.mem_cons_of_mem _ hi))
    obtain ⟨_,_,_,hk,hw,_⟩ := tiles i (mem_range.mpr (hl i (by simp)))
    simp only [List.map_cons,collect,merge,digit_xor,List.toFinset_cons,
      sum_insert (show i ∉ l.toFinset by simpa using ha),hu,hv,hk,hw,and_self]
end
end JD

namespace JD
open Finset JRSeven JG11
noncomputable section
open scoped Classical
lemma bit_cases (a : K) : a = 0 ∨ a = 1 := by
  exact (show ∀ b : K, b = 0 ∨ b = 1 by decide) a

variable {X : ℕ → K} {l : List ℕ}
def supportList (X : ℕ → K) (l : List ℕ) :=
  l.Nodup ∧ (∀ i ∈ l, i < 56) ∧ ∀ i ∈ I,
    totalY X i = if i ∈ l.toFinset.image (·+28) then 1 else 0

lemma sparseSum (hl : supportList X l) (ht : ∑ x ∈ JRSeven.D, X x = 0)
    (t : List ℕ) (j : ℕ) :
    ∑ i ∈ l.toFinset, dig (t.getD (i+28) 0) j =
      ∑ x ∈ JRSeven.D, dig (readDual t x) j * X x := by
  rw [dual_total t X ht]
  have hi : l.toFinset.image (·+28) ⊆ I := by
    intro i h'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h'
    have hlt := hl.2.1 a (List.mem_toFinset.mp ha)
    exact mem_range.mpr (by omega)
  have he : I.filter (· ∈ l.toFinset.image (·+28)) = l.toFinset.image (·+28) := by
    ext a
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hi h,h⟩⟩
  rw [sum_congr rfl fun i hi' => congrArg (dig (t.getD i 0) j * ·) (hl.2.2 i hi')]
  simp only [mul_ite,mul_zero,mul_one]
  rw [← sum_filter,he,sum_image]
  intro a _ b _ h'
  exact Nat.add_right_cancel h'

lemma key_zero (hl : supportList X l) (ht : ∑ x ∈ JRSeven.D, X x = 0) :
    (collect (l.map tile)).key = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  have h := (collect_sum l hl.1 hl.2.1 j).1.trans (sparseSum hl ht H j)
  have z : dig (collect (l.map tile)).key j = 0 :=
    h.trans (sum_eq_zero fun x hx => by rw [(read_valid hx).2,digit_zero,zero_mul])
  cases e : (collect (l.map tile)).key.testBit j <;> simp [dig,e] at z ⊢

def mapped (X : ℕ → K) (l : List ℕ) :=
  (collect (l.map tile)).word ^^^ (if X 170 = 1 then flip else 0)

lemma word_dig (hl : supportList X l) (ht : ∑ x ∈ JRSeven.D, X x = 0) (j : ℕ) :
    dig (mapped X l) j =
      ∑ x ∈ JRSeven.D, (if 8*x=j then (1 : K) else 0) * X x := by
  have he (x : ℕ) (hx : x ∈ JRSeven.D) :
      dig (readDual A x) j * X x =
        (if 8*x=j then (1:K) else 0) * X x + (if x = 170 then dig flip j * X x else 0) := by
    rw [(read_valid hx).1,digit_xor,add_mul]
    have eu : dig (1 <<< (8*x)) j = if 8*x=j then 1 else 0 := digit_unit _ _
    rw [eu]
    by_cases h : x = 170 <;> simp [h,digit_zero]
  have h170 : 170 ∈ JRSeven.D := mem_range.mpr (by decide)
  have eq : dig (if X 170 = 1 then flip else 0) j = dig flip j * X 170 := by
    rcases bit_cases (X 170) with h|h <;> simp [h,digit_zero]
  rw [mapped,digit_xor,eq,(collect_sum l hl.1 hl.2.1 j).2,
    sparseSum hl ht A j,sum_congr rfl he,sum_add_distrib,sum_ite_eq',ite_eq_left h170]
  rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]

lemma word_pack (hl : supportList X l) (ht : ∑ x ∈ JRSeven.D, X x = 0) :
    Pack 171 (mapped X l) := by
  intro j hj
  by_contra h
  have h0 := word_dig hl ht j
  have hz : dig (mapped X l) j = 0 := h0.trans (sum_eq_zero fun x hx => by
    have := mem_range.mp hx
    have he : 8*x ≠ j := by omega
    simp [he])
  simp [dig,hj] at hz

lemma recover (hl : supportList X l) (ht : ∑ x ∈ JRSeven.D, X x = 0)
    (x : ℕ) (hx : x ∈ JRSeven.D) : dig (mapped X l) (8*x) = X x := by
  rw [word_dig hl ht,sum_eq_single_of_mem x hx]
  · simp
  · intro b _ h
    simp [h]

def weight (X : ℕ → K) := (JRSeven.D.filter fun i => X i = 1).card

lemma weight_mapped (hl : supportList X l) (ht : ∑ x ∈ JRSeven.D, X x = 0) :
    mapped X l % 255 = weight X := by
  rw [Pack.count (word_pack hl ht) (by decide),weight]
  apply congrArg Finset.card
  apply filter_congr
  intro x hx
  rw [← recover hl ht x hx]
  cases e : (mapped X l).testBit (8*x) <;> simp [dig,e]
end
end JD

namespace JD
open Finset JRSeven JG11
noncomputable section
open scoped Classical
lemma multiple_tail (l : List ℕ) (n : ℕ) (hl : ∀ i ∈ l, n ≤ i ∧ i < 56) :
    2^n ∣ (collect (l.map tile)).name := by
  induction l with
  | nil => simp [collect]
  | cons i t ih =>
    obtain ⟨hlo,hhi⟩ := hl i (by simp)
    rw [List.map_cons,collect,merge,(tiles i (mem_range.mpr hhi)).2.2.1]
    exact dvd_add (pow_dvd_pow _ hlo) (ih fun b hb => hl b (by simp [hb]))

lemma namebit (l : List ℕ) (hl : ∀ i ∈ l, i < 56)
    (ho : l.Pairwise (· < ·)) (j : ℕ) :
    (collect (l.map tile)).name.testBit j = true ↔ j ∈ l := by
  induction l with
  | nil => simp [collect]
  | cons i t ih =>
    obtain ⟨hi,ht⟩ := List.pairwise_cons.mp ho
    have ht' : ∀ b ∈ t, b < 56 := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    obtain ⟨m,hm⟩ := multiple_tail t (i+1) fun b hb => ⟨hi b hb,ht' b hb⟩
    have he : (collect (t.map tile)).name = m <<< (i+1) := by
      rw [hm,Nat.shiftLeft_eq_mul_pow,Nat.mul_comm]
    have hlt : 2^i < (2:ℕ)^(i+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [List.map_cons,collect,merge,(tiles i (mem_range.mpr (hl i (by simp)))).2.2.1,
      Nat.add_comm,he,Nat.shiftLeft_add_eq_or_of_lt hlt,← he,Nat.testBit_or,
      Bool.or_eq_true,ih ht' ht,Nat.testBit_two_pow,decide_eq_true_eq,List.mem_cons]
    exact or_comm.trans (or_congr eq_comm Iff.rfl)

lemma mask_bound : ∀ i ∈ range 56, JRSeven.c (i+28) < 2^171 := by decide +kernel

lemma mask_disjoint (i j : ℕ) (hi : i < 56)
    (h : Disjoint (affected (i+28)) (affected (j+28))) :
    JRSeven.c (i+28) &&& JRSeven.c (j+28) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_cases hk : k < 171
  · have hn : ¬ ((JRSeven.c (i+28)).testBit k && (JRSeven.c (j+28)).testBit k) = true := by
      intro he
      obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp he
      exact disjoint_left.mp h (mem_filter.mpr ⟨mem_range.mpr hk,ha⟩)
          (mem_filter.mpr ⟨mem_range.mpr hk,hb⟩)
    exact Bool.eq_false_iff.mpr hn
  · have hl := (mask_bound i (mem_range.mpr hi)).trans_le
        (Nat.pow_le_pow_right (by decide) (le_of_not_gt hk))
    rw [Nat.testBit_lt_two_pow hl,Bool.false_and]

lemma proper (l : List ℕ) (hl : ∀ i ∈ l, i < 56) (ho : l.Pairwise (· < ·))
    (hd : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (affected (i+28)) (affected (j+28))) :
    neat (l.map tile) := by
  constructor
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    exact (tiles i (mem_range.mpr (hl i hi))).1
  rw [List.pairwise_map]
  apply ho.imp_of_mem
  intro i j hi hj hij
  obtain ⟨_,_,hi',_,_,hci,_⟩ := tiles i (mem_range.mpr (hl i hi))
  obtain ⟨_,hj',_,_,_,hcj,_⟩ := tiles j (mem_range.mpr (hl j hj))
  rw [near,hi',hj',hci,hcj]
  exact ⟨by rw [← Nat.mul_two,← pow_succ]; exact Nat.pow_le_pow_right (by decide) hij,
    mask_disjoint i j (hl i hi) (hd i hi j hj (ne_of_lt hij))⟩
end
end JD

namespace JD
open Finset JRSeven JG11
noncomputable section
open scoped Classical

lemma or_disjoint (n : ℕ) (w : ℕ → ℕ) (l : List ℕ)
    (h : ∀ i ∈ l, n &&& w i = 0) :
    n &&& (l.foldr (fun i v => w i ||| v) 0) = 0 := by
  induction l with
  | nil => simp
  | cons i t ih =>
    rw [List.foldr_cons, Nat.and_or_distrib_left,h i (by simp),Nat.zero_or]
    exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi))

lemma unmark (i j : ℕ) (hi : i < 56) (hj : j < 56)
    (hd : Disjoint (affected (i+28)) (affected (j+28))) :
    (flags >>> (171*i)) &&& ((flags >>> (171*j)) % 2^171) = 0 := by
  obtain ⟨_,_,_,_,_,hci,hfi⟩ := tiles i (mem_range.mpr hi)
  obtain ⟨_,_,_,_,_,hcj,hfj⟩ := tiles j (mem_range.mpr hj)
  rw [← hfj,hcj]
  have he := mask_disjoint i j hi hd
  rw [← hci,hfi] at he
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_cases hk : k < 171
  · have he' := congrArg (fun v : ℕ => v.testBit k) he
    simpa only [Nat.testBit_and,Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and,
      Nat.zero_testBit] using he'
  · have hl := (mask_bound j (mem_range.mpr hj)).trans_le
        (Nat.pow_le_pow_right (by decide) (le_of_not_gt hk))
    rw [Nat.testBit_lt_two_pow hl,Bool.and_false]

def sel (X : ℕ → K) (l : List ℕ) : Candidate :=
  ⟨(l.map tile).length,(collect (l.map tile)).name,mapped X l⟩

lemma mem_sel (X : ℕ → K) {l : List ℕ} (hl : ∀ i ∈ l, i < 56)
    (ho : l.Pairwise (· < ·)) (j : ℕ) :
    j ∈ markedRows (sel X l) ↔ j ∈ l := by
  rw [markedRows,List.mem_filter,List.mem_range,sel,namebit l hl ho]
  exact ⟨And.right,fun h => ⟨hl j h,h⟩⟩

lemma pass (X Y : ℕ → K) (l : List ℕ)
    (hl : supportList X l) (ho : l.Pairwise (· < ·))
    (hd : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (affected (i+28)) (affected (j+28)))
    (ht : ∑ x ∈ JRSeven.D, X x = 0) (ht' : ∑ x ∈ JRSeven.D, Y x = 0)
    (hw : weight X = 86 ∨ (l.length ≠ 6 ∧ weight X = 80))
    (hb : 0 < l.length) (hu : l.length ≤ 6)
    (hy : ∀ x ∈ JRSeven.D, x ∉ F → X x = 0 → Y x = 1)
    (S : Finset ℕ) (hs : ∀ i ∈ S, i < 56 ∧ ∀ j ∈ l,
      Disjoint (affected (i+28)) (affected (j+28)))
    (hn : S.card = 9-l.length)
    (hrow : ∀ i ∈ I, i ∉ l.toFinset.image (·+28) →
      totalY Y i = if i ∈ S.image (·+28) then 1 else 0) : False := by
  have he : sel X l ∈ hits := by
    apply survives (l.map tile) (proper l hl.2.1 ho hd)
      (by simpa) (by simpa) (key_zero hl ht) full_screen
    · unfold mapped
      split <;> simp
    · rw [List.length_map,weight_mapped hl ht]
      exact hw
  apply noLift (sel X l) he Y ht' _ S _ _ _
  · intro x hx hext
    apply hy x hx
    · intro ha
      have hbit : memF.testBit x = true := (mem_filter.mp ha).2
      simp [exterior,hbit] at hext
    · have hb' : (mapped X l).testBit (8*x) = false := by
        simp only [exterior,Bool.and_eq_true,Bool.not_eq_true'] at hext
        exact hext.2
      rw [← recover hl ht x hx]
      simp [dig,hb']
  · intro i hi
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (hs i hi).1,beq_iff_eq.mpr ?_⟩
    unfold markSet
    apply or_disjoint
    intro j hj
    have hj' := (mem_sel X hl.2.1 ho j).mp hj
    exact unmark i j (hs i hi).1 (hl.2.1 j hj') ((hs i hi).2 j hj')
  · simpa only [sel,List.length_map] using hn
  · intro i hi hh
    apply hrow i hi
    intro hn'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn'
    rcases hh with hh|hh
    · omega
    · rw [Nat.add_sub_cancel,mem_sel X hl.2.1 ho] at hh
      exact hh (List.mem_toFinset.mp ha)
end
end JD
