import Mathlib
import Conjectures.TriangleLogSaving.Os04.Mark
import Conjectures.TriangleLogSaving.Os04.Probe
import Conjectures.TriangleLogSaving.Os04.Witness

/- SRowLow -/

namespace F.Entry
open Finset
def keys : List ℕ := [0,10,17,21,22,23,25,26]
def alt (k : ℕ) : ℕ := if k = 0 then 9 else if k = 10 then 24 else k
def core : ℕ := 1673466
def rest : ℕ := 1964542
def side : ℕ := 132253185
def color (j : ℕ) : ℕ :=
  let t := (gMask j &&& side).log2
  if t = 9 then 0 else if t = 24 then 10 else t

def tops : List ℕ := [1964272, 127454, 1864014, 1933726, 31086, 1837358, 100670, 1284, 512, 1, 16777216]
def ends : List ℕ := [30, 43, 44, 440, 442, 443, 630, 631, 632, 664, 665]
def marks (j : ℕ) := decide (
    (gMask j &&& core) ≠ core ∧
    ((gMask j &&& side) ≠ 0 →
      (gMask j &&& core) = 0 ∧ ∀ k ∈ keys,
        (((gMask j).testBit k = true ∨ (gMask j).testBit (alt k) = true) → color j = k) ∧
        ((gMask j).testBit k = true → (gMask j).testBit (alt k) = true →
          alive j = false ∧ (gMask j &&& rest) = 0)) ∧
    (alive j = true →
      (∃ v ∈ tops, (gMask j &&& v) = gMask j) ∧
      (∀ v ∈ tops, ((gMask j ||| v) &&& rest) = rest → j ∈ ends)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem marks_ok : (List.range 4777).all marks = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem pairs_ok : ∀ a ∈ ends, ∀ b ∈ ends,
    ((gMask a ||| gMask b) &&& rest) = rest → ({a,b} : Finset ℕ) ∈ choices := by
  decide +kernel
end F.Entry

/- SMaxLow -/

namespace F
open Finset
namespace Entry

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem blocked {v a i : ℕ} (h : (v &&& a) = 0)
    (bi : a.testBit i = true) (bv : v.testBit i = true) : False := by
  have z := congrArg (fun n : ℕ => n.testBit i) h
  simp [Nat.testBit_and, bi, bv] at z

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem covers {v a : ℕ}
    (h : ∀ i, a.testBit i = true → v.testBit i = true) :
    (v &&& a) = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases e : a.testBit i with
  | false => simp [Nat.testBit_and, e]
  | true => simp [Nat.testBit_and, e, h i e]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem force_end {a b : ℕ} (ba : a < 4777) (bb : b < 4777)
    (la : alive a = true) (lb : alive b = true)
    (h : (gMask a ||| gMask b) &&& rest = rest) : a ∈ ends := by
  have ka := List.all_eq_true.mp marks_ok a (List.mem_range.mpr ba)
  have kb := List.all_eq_true.mp marks_ok b (List.mem_range.mpr bb)
  unfold marks at ka kb
  have ha := of_decide_eq_true ka
  have hb := of_decide_eq_true kb
  obtain ⟨v,hv,hb'⟩ := (hb.2.2 lb).1
  apply (ha.2.2 la).2 v hv
  apply covers
  intro i hi
  have h1 := congrArg (fun n : ℕ => n.testBit i) h
  have h2 := congrArg (fun n : ℕ => n.testBit i) hb'
  simp only [Nat.testBit_and, Nat.testBit_or, hi, Bool.and_true] at h1 h2 ⊢
  simp only [Bool.or_eq_true] at h1 ⊢
  rcases h1 with e|e
  · exact Or.inl e
  right
  simpa [e] using h2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem within {m i : ℕ} (h : m < 2^needSize) (e : m.testBit i = true) :
    i < needSize := by
  by_contra! hh
  have hs := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) hh))
  simp [e] at hs

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem packed {J : Finset ℕ} (h : J.card = 10) (b : ∀ j ∈ J, j < 4777)
    (cover : ∀ i < needSize, ∃ j ∈ J, (gMask j).testBit i = true) :
    ∃ Y ⊆ J, Y.card = 2 ∧
      (∀ j ∈ J, alive j = true → j ∈ Y) ∧
      (∀ i, rest.testBit i = true → ∃ j ∈ Y, (gMask j).testBit i = true) := by
  let X := J.filter fun j => (gMask j &&& side) ≠ 0
  have xs : X ⊆ J := filter_subset _ _
  have hv (j : ℕ) (hj : j ∈ J) := List.all_eq_true.mp marks_ok j (List.mem_range.mpr (b j hj))
  unfold marks at hv
  have row (j : ℕ) (hj : j ∈ J) := of_decide_eq_true (hv j hj)
  have edge (j : ℕ) (hj : j ∈ X) := (row j (xs hj)).2.1 (mem_filter.mp hj).2
  have far (i : ℕ) (hi : core.testBit i = true) :
      ∃ j ∈ J \ X, (gMask j).testBit i = true := by
    obtain ⟨j,hj,hb⟩ := cover i (within (by decide) hi)
    exact ⟨j, mem_sdiff.mpr ⟨hj, fun hm => blocked (edge j hm).1 hi hb⟩, hb⟩
  have many : 2 ≤ (J \ X).card := by
    by_contra! he
    have he' := card_le_one.mp (show (J \ X).card ≤ 1 by omega)
    obtain ⟨j,hj,_⟩ := far 1 (by decide)
    apply (row j (mem_sdiff.mp hj).1).1
    apply covers
    intro i hi
    obtain ⟨t,ht,ht'⟩ := far i hi
    rwa [he' j hj t ht]
  have get (k : ℕ) (hk : k ∈ keys) :
      (∃ j ∈ X, color j = k ∧ (gMask j).testBit k = true) ∧
      (∃ j ∈ X, color j = k ∧ (gMask j).testBit (alt k) = true) := by
    have hs : ∀ t ∈ keys, side.testBit t = true ∧ side.testBit (alt t) = true := by decide
    obtain ⟨a,ha,pa⟩ := cover k (within (by decide) (hs k hk).1)
    obtain ⟨d,hd,pd⟩ := cover (alt k) (within (by decide) (hs k hk).2)
    have ax : a ∈ X := mem_filter.mpr ⟨ha, fun he => blocked he (hs k hk).1 pa⟩
    have dx : d ∈ X := mem_filter.mpr ⟨hd, fun he => blocked he (hs k hk).2 pd⟩
    exact ⟨⟨a,ax,((edge a ax).2 k hk).1 (Or.inl pa),pa⟩,
      ⟨d,dx,((edge d dx).2 k hk).1 (Or.inr pd),pd⟩⟩
  have sub : keys.toFinset ⊆ X.image color := by
    intro k hk
    obtain ⟨a,ha,pa,_⟩ := (get k (List.mem_toFinset.mp hk)).1
    exact mem_image.mpr ⟨a,ha,pa⟩
  have hh := card_sdiff_of_subset xs
  have hk : keys.toFinset.card = 8 := by decide
  have low := card_le_card sub
  have high : (X.image color).card ≤ X.card := card_image_le
  have eq := eq_of_subset_of_card_le sub (by omega)
  have inj : Set.InjOn color ↑X := card_image_iff.mp (by omega)
  have inert (j : ℕ) (hj : j ∈ X) : alive j = false ∧ (gMask j &&& rest) = 0 := by
    have key : color j ∈ keys := List.mem_toFinset.mp (eq.symm ▸ mem_image_of_mem color hj)
    obtain ⟨⟨a,ha,ea,pa⟩,⟨d,hd,ed,pd⟩⟩ := get _ key
    have aeq : a = j := inj ha hj ea
    have deq : d = j := inj hd hj ed
    subst a
    subst d
    exact ((edge j hj).2 _ key).2 pa pd
  refine ⟨J \ X, sdiff_subset, by omega, ?_, ?_⟩
  · intro j hj he
    exact mem_sdiff.mpr ⟨hj, fun hx => Bool.noConfusion (he.symm.trans (inert j hx).1)⟩
  intro i hi
  obtain ⟨j,hj,hb⟩ := cover i (within (by decide) hi)
  exact ⟨j,mem_sdiff.mpr ⟨hj,fun hx => blocked (inert j hx).2 hi hb⟩,hb⟩

end Entry
open Entry

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
theorem max_live {J : Finset ℕ} (h : J.card = 10) (b : ∀ j ∈ J, j < 4777)
    (cover : ∀ i < needSize, ∃ j ∈ J, (gMask j).testBit i = true) :
    (J.filter fun i => alive i = true).card ≤ 2 ∧
    ((J.filter fun i => alive i = true).card = 2 → (J.filter fun i => alive i = true) ∈ choices) := by
  obtain ⟨Y,ys,yc,ya,yh⟩ := Entry.packed h b cover
  have ys' : (J.filter fun i => alive i = true) ⊆ Y := by
    intro j hj
    exact ya j (mem_filter.mp hj).1 (mem_filter.mp hj).2
  refine ⟨(card_le_card ys').trans yc.le, ?_⟩
  intro he
  have eq := eq_of_subset_of_card_le ys' (yc.le.trans he.ge)
  obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp yc
  have hu : u ∈ J.filter fun i => alive i = true := by rw [eq]; simp
  have hv : v ∈ J.filter fun i => alive i = true := by rw [eq]; simp
  obtain ⟨ju,lu⟩ := mem_filter.mp hu
  obtain ⟨jv,lv⟩ := mem_filter.mp hv
  have ht : (gMask u ||| gMask v) &&& rest = rest := by
    apply covers
    intro i hi
    obtain ⟨j,hj,hh⟩ := yh i hi
    rw [Nat.testBit_or,Bool.or_eq_true]
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact Or.inl hh
    · exact Or.inr hh
  have eu := force_end (b u ju) (b v jv) lu lv ht
  rw [Nat.or_comm] at ht
  have ev := force_end (b v jv) (b u ju) lv lu ht
  rw [eq]
  apply pairs_ok u eu v ev
  rwa [Nat.or_comm] at ht
end F
