import Conjectures.TriangleLogSaving.Ox03.SafeQuads
import Conjectures.TriangleLogSaving.Ox03.Extra

namespace OX3
open Finset F
open scoped Classical

namespace LargeQuads
open F.Family
open F.FourCert (unequal)

def witnesses (k t : ℕ) :=
  (0x90788040904880073004e0011001000090073728864000000000000000000000000000000000000000000009805640510050c0588046d04090405047372986d88648c038803470310030e030a0309037372886484478c3698050c0598038c0347030e030c030a03986d84478c3600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000784e78116d0c980511050c054e0011000c00986d8c03470311030e030a038c004e0011000a0084478c36000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (16 * (11*k + t))) % 65536

def fstRow (k t : ℕ) := witnesses k t % 256
def sndRow (k t : ℕ) := witnesses k t >>> 8
def first (k t : ℕ) := F.code (fstRow k t)
def second (k t : ℕ) := F.code (sndRow k t)
def edge (k t : ℕ) : Finset (Finset ℕ) :=
  {paint (word k 0),paint (word k 1),paint (first k t),paint (second k t)}

def valid (k t : ℕ) : Bool :=
  let a := word k 0
  let b := word k 1
  let c := first k t
  let d := second k t
  decide (fstRow k t ∈ I \ L) && decide (sndRow k t ∈ I \ L) &&
    different a b && different a c && different a d &&
    different b c && different b d && different c d && can a b c d

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem realizes {k t : ℕ} (h : valid k t = true) : edge k t ∈ quads (B ∪ couple k) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hi,hj⟩,hab⟩,hac⟩,had⟩,hbc⟩,hbd⟩,hcd⟩,ok⟩ := h
  have ha : paint (word k 0) ∈ B ∪ couple k :=
    mem_union_right _ (mem_image_of_mem (showrow k) (mem_range.mpr (by decide : 0 < 2)))
  have hb : paint (word k 1) ∈ B ∪ couple k :=
    mem_union_right _ (mem_image_of_mem (showrow k) (mem_range.mpr (by decide : 1 < 2)))
  have hc : paint (first k t) ∈ B ∪ couple k := mem_union_left _ (mem_image_of_mem r hi)
  have hd : paint (second k t) ∈ B ∪ couple k := mem_union_left _ (mem_image_of_mem r hj)
  obtain ⟨m,hp,ea,eb,ec,ed⟩ := together ok
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,m,hp,?_⟩
  · unfold edge
    rw [insert_subset_iff,insert_subset_iff,insert_subset_iff,singleton_subset_iff]
    exact ⟨ha,hb,hc,hd⟩
  · simp [edge,unequal hab,unequal hac,unequal had,unequal hbc,unequal hbd,unequal hcd]
  · simp [edge,ea,eb,ec,ed]



def width (k : ℕ) := if k = 4 then 10 else 11
def exhibited (k : ℕ) := (range (width k)).image (edge k)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 160000000 in
private lemma checked : ∀ k ∈ stages, ¬ (k = 2 ∨ k = 5) →
    (∀ t ∈ range (width k), valid k t = true) ∧
    (exhibited k).card = width k ∧
    fstRow k 0 ∈ sharedIx ∧ sndRow k 0 ∈ sharedIx ∧
    block k (fstRow k 0) (sndRow k 0) = edge k 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
lemma known : exhibited 4 = edges.image (fun t => block 4 t.1 t.2) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
lemma found {k : ℕ} (hk : k ∈ stages) (hne : ¬ (k = 2 ∨ k = 5)) (q : State) :
    exhibited k ⊆ quads (board k q) ∧ (exhibited k).card = width k ∧
    ∃ i ∈ sharedIx, ∃ j ∈ sharedIx, block k i j ∈ quads (board k q) := by
  obtain ⟨ok,c,ha,hb,e⟩ := checked k hk hne
  have sub : exhibited k ⊆ quads (board k q) := by
    intro T ht
    obtain ⟨t,ht',rfl⟩ := mem_image.mp ht
    have s : B ∪ couple k ⊆ board k q :=
      union_subset_union (Subset.refl B) (subset_union_left)
    exact quads_mono s (realizes (ok t ht'))
  refine ⟨sub,c,_,ha,_,hb,?_⟩
  rw [e]
  exact sub (mem_image_of_mem (edge k) (mem_range.mpr (by unfold width; split <;> decide)))
end LargeQuads
open LargeQuads
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
lemma ten_eq {q : State} (hq : q ∈ stocks) (hs : tenShape q) :
    quads (board 4 q) = edges.image (fun t => block 4 t.1 t.2) := by
  refine Subset.antisymm (SafeQuads.subset4 hq hs) ?_
  rw [← known]
  exact (found (k := 4) (by decide) (by decide) q).1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
lemma larger {k q} (hk : k ∈ stages) (hq : q ∈ stocks) (hne : ¬ (k = 2 ∨ k = 5)) :
    (10 ≤ (quads (board k q)).card) ∧
    ((quads (board k q)).card = 10 ↔ k = 4 ∧ tenShape q) ∧
    ∃ i ∈ sharedIx, ∃ j ∈ sharedIx, block k i j ∈ quads (board k q) := by
  obtain ⟨sub,c,p⟩ := found hk hne q
  have lb := card_le_card sub
  rw [c] at lb
  refine ⟨le_trans (show 10 ≤ width k by unfold width; split <;> decide) lb,?_,p⟩
  constructor
  · intro he
    have eq : k = 4 := by
      by_contra hh
      rw [width,if_neg hh,he] at lb
      exact (by decide : ¬ 11 ≤ (10 : ℕ)) lb
    subst k
    refine ⟨rfl,?_⟩
    by_contra hn
    obtain ⟨T,ht,hout⟩ := extra4 hq hn
    have same' := eq_of_subset_of_card_le sub (by rw [he,c] <;> decide)
    rw [← same',known] at ht
    exact hout ht
  · rintro ⟨rfl,hs⟩
    rw [ten_eq hq hs,← known]
    exact c
end OX3
