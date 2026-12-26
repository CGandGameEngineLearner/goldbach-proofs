import Conjectures.TriangleLogSaving.Oy01.SafeQuads
import Conjectures.TriangleLogSaving.Oy01.Tiny

namespace OY1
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




set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma witness : ∀ k ∈ stages, ¬ (k = 2 ∨ k = 5) →
    valid k 0 = true ∧
    fstRow k 0 ∈ I \ L ∧ sndRow k 0 ∈ I \ L ∧
    (∀ p ∈ allIds, wt p (fstRow k 0) = wt p (sndRow k 0)) ∧
    block k (fstRow k 0) (sndRow k 0) = edge k 0 := by decide +kernel
end LargeQuads
open LargeQuads
noncomputable section
set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma enough {k : ℕ} {q : State} {i j : ℕ}
    (hk : k ∈ stages) (hq : q ∈ stocks) (hi : i ∈ I \ L) (hj : j ∈ I \ L)
    (ht : block k i j ∈ quads (board k q)) (eq : ∀ p ∈ ids q, wt p i = wt p j) :
    block k i j ∈ modes (board k q) 4 := by
  have ij : i ≠ j := by
    intro e
    subst j
    have c := (mem_powersetCard.mp (mem_filter.mp ht).1).2
    rw [block,pair_eq_singleton,union_singleton] at c
    have a := (sample_checked k (List.mem_range.mpr (stage_lt hk))).2.1
    have b := card_insert_le (r i) (couple k)
    omega
  apply realize hk hq hi hj ij ht 1 (-1) (by norm_num) (by norm_num)
  intro d hd U hu
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  apply (response ij (ids_sub hq hp) hd).mpr
  rw [eq p hp]
  ring


set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
lemma emptyIff {k : ℕ} {q : State} (hk : k ∈ stages) (hq : q ∈ stocks) :
    modes (board k q) 4 = ∅ ↔ k = 2 ∨ k = 5 := by
  constructor
  · intro he
    by_contra hn
    obtain ⟨hv,hi,hj,hzero,eq⟩ := LargeQuads.witness k hk hn
    have sub : B ∪ couple k ⊆ board k q :=
      union_subset_union (Subset.refl B) subset_union_left
    have hb : block k (fstRow k 0) (sndRow k 0) ∈ quads (board k q) := by
      rw [eq]
      exact quads_mono sub (LargeQuads.realizes hv)
    have hm := enough hk hq hi hj hb fun p hp => hzero p (ids_sub hq hp)
    rw [he] at hm
    exact notMem_empty _ hm
  · intro h
    exact Finset.not_nonempty_iff_eq_empty.mp (impossibleSmall hk hq (tiny h hq))
end
end OY1
