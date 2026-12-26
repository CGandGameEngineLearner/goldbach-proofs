import Conjectures.TriangleLogSaving.Ox02.Base

namespace OX2
open Finset F
open scoped Classical

namespace Cases
open F.Family
open F.FourCert (unequal)

def witnesses (k t : ℕ) :=
  (0x73004e00110010000900000000000000000000000c0588046d0409040504470310030e030a0309038c0347030e030c030a03000000000000000000000000927f7f0b92020b0211050c054e0011000c000a038c004e0011000a000000927f7f0b92020b020000000000000000000000000000000000000000 >>> (16 * (5*k + t))) % 65536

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


def width (k : ℕ) := if k = 2 ∨ k = 5 then 4 else 5

def expected (A : Finset (Finset ℕ)) : Finset (Finset (Finset ℕ)) :=
  {A ∪ {r 2,r 11}, A ∪ {r 2,r 146}, A ∪ {r 127,r 11}, A ∪ {r 127,r 146}}

def exhibited (k : ℕ) := (range (width k)).image (edge k)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
private lemma checked : ∀ k ∈ range 12, Probe.keep k = true →
    (∀ t ∈ range (width k), valid k t = true) ∧
    (exhibited k).card = width k ∧
    (width k ≤ 4 → exhibited k = expected (couple k)) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem showCases {H : Finset (Finset ℕ)} (hh : H ∈ best) :
    (∃ k, (k = 2 ∨ k = 5) ∧ couple k = act H) ∧ quads (B ∪ H) = expected (act H) := by
  obtain ⟨hs,hc⟩ := mem_filter.mp hh
  obtain ⟨ht,hf⟩ := (mem_filter.mp hs).2
  have v : detects := by
    intro C i h
    exact live_axis h
  have f := full_active hf
  have u := upper_rows v H ht
  obtain ⟨k,hk,hke⟩ := mem_image.mp (u.2 (le_antisymm u.1 (live_min f)))
  have sub : couple k ⊆ H := hke.symm ▸ (show act H ⊆ H from filter_subset _ _)
  rw [← hke] at f
  obtain ⟨ok,n,shape⟩ := checked k hk ((Probe.rank_sample k hk).mp f)
  have subq : exhibited k ⊆ quads (B ∪ H) := by
    intro V hv
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hv
    exact quads_mono (union_subset_union (Subset.refl B) sub) (realizes (ok t ht'))
  have bound : width k ≤ 4 := by
    have h := card_le_card subq
    rw [n,hc] at h
    exact h
  have keep : k = 2 ∨ k = 5 := by
    by_contra hn
    rw [width,if_neg hn] at bound
    exact (by decide : ¬ 5 ≤ (4 : ℕ)) bound
  refine ⟨⟨k,keep,hke⟩,?_⟩
  have rev : (quads (B ∪ H)).card ≤ (exhibited k).card := by
    apply le_of_eq
    rw [hc,n,width,if_pos keep]
  rw [← hke,← shape bound]
  exact (eq_of_subset_of_card_le subq rev).symm
end Cases

lemma activeIndex {H : Finset (Finset ℕ)} (hh : H ∈ best) :
    ∃ k, (k = 2 ∨ k = 5) ∧ couple k = act H := (Cases.showCases hh).1

lemma classified {H : Finset (Finset ℕ)} (hh : H ∈ best) :
    quads (B ∪ H) =
      {act H ∪ {r 2,r 11},act H ∪ {r 2,r 146},act H ∪ {r 127,r 11},act H ∪ {r 127,r 146}} :=
  (Cases.showCases hh).2

end OX2
