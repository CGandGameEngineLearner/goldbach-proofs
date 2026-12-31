import Conjectures.TriangleLogSaving.Hj06.Slots
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace H6
open Finset
open scoped Classical

noncomputable def bit (q l : ℕ) :=
  if ∃ x : ℕ, x < q ∧ (x*x) % q = l % q then (0 : ℕ) else 1

def tile (A B : Finset ℕ) : Prop :=
  A.card = 64 ∧ B.card = 64 ∧
    ∀ r ∈ range 4096, ((A ×ˢ B).filter fun z => (z.1+z.2) % 4096 = r).card = 1

def test (n p : ℕ) (U : Finset ℕ) : Prop :=
  Even (∑ i ∈ U, bit (n-p) (Nat.nth Nat.Prime i))

def ps (n : ℕ) := (Icc 5 524288).filter fun p => Nat.Prime p ∧ Nat.Prime (n-p)

def lift (n : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ x ∈ S, f x ∈ ps n ∧ f x / 2 % 4096 = x

def full (n : ℕ) (S : Finset ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ V ∈ (range 127).powerset, V.Nonempty → ∃ x ∈ S, ¬test n (g x) V

def answer (n : ℕ) : Prop :=
  ∃ A B : Finset ℕ, tile A B ∧
    (let S := A ∪ B
     ∃ U ∈ (range 127).powerset, U.Nonempty ∧ U.card ≤ 3 ∧
       ∃ f g : ℕ → ℕ, lift n S f ∧ lift n S g ∧
         (∀ x ∈ S, test n (f x) U) ∧ full n S g ∧
         (S.filter fun x => f x ≠ g x).card = 1)

def short (J : ℕ) (U : Finset ℕ) : Prop :=
  ∀ k < 786432, (H5.qAt k).Prime → J.testBit k = false →
    Even (∑ i ∈ U, bit (H5.qAt k) (Nat.nth Nat.Prime i))

structure Facts : Prop where
  small : ∀ j < 262144, H5.dataP.testBit j = true → 5 ≤ 2*j+1 ∧ (2*j+1).Prime
  large : ∀ k < 786432, H5.dataQ.testBit k = true → (H5.qAt k).Prime
  column : ∀ i < 127, ∀ k < 786432, (H5.qAt k).Prime →
    ((H5.fastCol i).testBit k = true ↔ bit (H5.qAt k) (Nat.nth Nat.Prime i) = 1)
  relation : ∀ a b c, H5.trio a b c →
    ∃ U ∈ (range 127).powerset, U.Nonempty ∧ U.card ≤ 3 ∧
      short (H5.joint H5.fastCol a b c) U
  tiling : ∀ s m, m < 4096 → H5.bits 12 m = 6 → H5.run 12 m s = true →
    H5.run 12 (4095-m) s = true →
    ∃ A B : Finset ℕ, tile A B ∧ ∀ x ∈ A ∪ B, x < 4096 ∧ s.testBit x = true

theorem union_large {A B : Finset ℕ} (h : tile A B) : 127 ≤ (A ∪ B).card := by
  obtain ⟨ha,hb,hab⟩ := h
  have hi : (A ∩ B).card ≤ 1 := by
    apply card_le_one.mpr
    intro a h1 b h2
    obtain ⟨a1,a2⟩ := mem_inter.mp h1
    obtain ⟨b1,b2⟩ := mem_inter.mp h2
    have he := hab ((a+b) % 4096) (mem_range.mpr (Nat.mod_lt _ (by decide)))
    have hpair : (a,b) = (b,a) := by
      apply card_le_one.mp (le_of_eq he)
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨a1,b2⟩,rfl⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨b1,a2⟩,by dsimp; rw [Nat.add_comm b a]⟩
    exact congrArg Prod.fst hpair
  have := card_union_add_card_inter A B
  omega

def index (n j : ℕ) := 1048576 - n/2 + j

def eligible (n x j : ℕ) : Prop :=
  j < 262144 ∧ j % 4096 = x ∧ H5.dataP.testBit j = true ∧ H5.dataQ.testBit (index n j) = true

def endpt (j : ℕ) := 2*j+1

theorem index_spec {n j : ℕ} (hn : 1048576 ≤ n) (hn' : n < 2097152)
    (he : Even n) (hj : j < 262144) :
    index n j < 786432 ∧ H5.qAt (index n j) = n-endpt j := by
  obtain ⟨k,hk⟩ := he
  unfold index endpt H5.qAt
  omega

theorem eligible_lift (facts : Facts) {n x j : ℕ} (hn : 1048576 ≤ n) (hn' : n < 2097152)
    (he : Even n) (h : eligible n x j) :
    endpt j ∈ ps n ∧ endpt j / 2 % 4096 = x := by
  obtain ⟨hj,hl,hp,hq⟩ := h
  obtain ⟨hk,eq⟩ := index_spec hn hn' he hj
  obtain ⟨h5,hpr⟩ := facts.small j hj hp
  have hqr := facts.large _ hk hq
  rw [eq] at hqr
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h5,by unfold endpt; omega⟩,hpr,hqr⟩,
    by unfold endpt; omega⟩

theorem masked {n u x J : ℕ} {U : Finset ℕ} (facts : Facts)
    (hn : 1048576 ≤ n) (hn' : n < 2097152) (he : Even n) (hx : x < 4096)
    (hj : short J U)
    (h : (H5.parityMask H5.dataP H5.dataQ J n).testBit (slot u x) = true) :
    eligible n x (slot u x) ∧ test n (endpt (slot u x)) U := by
  obtain ⟨hl,hm⟩ := slot_bounds u x hx
  obtain ⟨hk,eq⟩ := index_spec hn hn' he hl
  rw [H5.parityMask, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight,
    Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor] at h
  obtain ⟨hp,hq,hv⟩ := h
  have hq' : H5.dataQ.testBit (index n (slot u x)) = true := hq
  have hw : (H5.ones 1048576).testBit (index n (slot u x)) = true := by
    rw [H5.ones, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq]
    omega
  change (J.testBit (index n (slot u x)) ^^ (H5.ones 1048576).testBit (index n (slot u x))) = true at hv
  rw [hw] at hv
  have hz : J.testBit (index n (slot u x)) = false := by
    cases hb : J.testBit (index n (slot u x))
    · rfl
    · rw [hb] at hv
      contradiction
  have ht := hj _ hk (facts.large _ hk hq') hz
  rw [eq] at ht
  exact ⟨⟨hl,hm,hp,hq'⟩,ht⟩

theorem killed_of_test (facts : Facts) {f : ℕ → ℕ} (hc : covers 0 192 f)
    {n x j : ℕ} (hn : 1048576 ≤ n) (hn' : n < 2097152)
    (he : Even n) (h : eligible n x j) {V : Finset ℕ} (hv : V ⊆ range 127)
    (ht : test n (endpt j) V) : killed V (fetch f (index n j)).testBit := by
  obtain ⟨hj,_,_,hq⟩ := h
  obtain ⟨hk,eq⟩ := index_spec hn hn' he hj
  have ha := table_fetch hc _ hk hq
  have hq' := facts.large _ hk hq
  unfold killed
  unfold test at ht
  have hs : (∑ i ∈ V, ((fetch f (index n j)).testBit i).toNat) =
      ∑ i ∈ V, bit (n-endpt j) (Nat.nth Nat.Prime i) := by
    refine sum_congr rfl ?_
    intro i hi
    have hlt := mem_range.mp (hv hi)
    rw [ha i hlt, ← eq]
    have hc' := facts.column i hlt _ hk hq'
    have hb (q l : ℕ) : bit q l ≤ 1 := by unfold bit; split <;> decide
    have h01 := hb (H5.qAt (index n j)) (Nat.nth Nat.Prime i)
    cases hv' : (H5.fastCol i).testBit (index n j)
    · have hne : bit (H5.qAt (index n j)) (Nat.nth Nat.Prime i) ≠ 1 := by
        intro h1
        rw [hc'.mpr h1] at hv'
        contradiction
      rw [Bool.toNat_false]
      omega
    · exact (hc'.mp hv').symm
  rwa [hs]

end H6
