import Mathlib
import Conjectures.TriangleLogSaving.Os04.Dimension
import Conjectures.TriangleLogSaving.Os04.Family
import Conjectures.TriangleLogSaving.Os04.Witness

/- SMinimum -/

namespace F
open Finset Probe
open scoped Classical

theorem full_active {H : Finset (Finset ℕ)} (h : fullRank (B ∪ H)) :
    fullRank (B ∪ act H) := by
  intro d hd
  have base : ∀ U ∈ B, lin U d = 0 := fun U hu => hd U (mem_union_left _ hu)
  apply h d
  intro U hu
  rcases mem_union.mp hu with hu | hu
  · exact base U hu
  by_contra hn
  have hl : live U := ⟨d,base,hn⟩
  exact hn (hd U (mem_union_right _ (show U ∈ act H from mem_filter.mpr ⟨hu,hl⟩)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem live_min {A : Finset (Finset ℕ)} (h : fullRank (B ∪ A)) : 2 ≤ A.card := by
  by_contra! he
  have one := card_le_one.mp (show A.card ≤ 1 by omega)
  have all : ∀ U ∈ B ∪ A, lin U (dir u) = 0 := by
    intro U hu
    rcases mem_union.mp hu with hu | hu
    · exact orth ucheck U hu
    let d := fun x => lin U (dir v) * dir u x - lin U (dir u) * dir v x
    have hz : ∀ W ∈ B ∪ A, lin W d = 0 := by
      intro W hw
      have eq : lin W d = lin U (dir v) * lin W (dir u) - lin U (dir u) * lin W (dir v) := by
        unfold lin
        rw [mul_sum,mul_sum,← sum_sub_distrib]
        refine sum_congr rfl ?_
        intro x _
        unfold d lin
        split <;> ring
      rw [eq]
      rcases mem_union.mp hw with hw | hw
      · rw [orth ucheck W hw,orth vcheck W hw]
        ring
      rw [one W hw U hu]
      ring
    have vanish := h d hz 170 (by decide)
    simp only [d,coord.2.2.1,coord.2.2.2] at vanish
    linarith
  have impossible := h (dir u) all 169 (by decide)
  rw [coord.1] at impossible
  norm_num at impossible

end F

/- SFourReady -/

namespace F
open Finset
open scoped Classical

namespace FourCert
open Family

def witnesses (k t : ℕ) :=
  (0x4e00110010000900000000000000000088046d040904050410030e030a03090347030e030c030a030000000000000000927f7f0b92020b020c054e0011000c008c004e0011000a00927f7f0b92020b0200000000000000000000000000000000
    >>> (16 * (4*k + t))) % 65536

def fstRow (k t : ℕ) := witnesses k t % 256
def sndRow (k t : ℕ) := witnesses k t >>> 8
def first (k t : ℕ) := code (fstRow k t)
def second (k t : ℕ) := code (sndRow k t)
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

def outside (v k u : ℕ) : Bool :=
  different v (word k 0) && different v (word k 1) &&
    different v (first k u) && different v (second k u)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem tested : ∀ k ∈ range 12, Probe.keep k = true → ∀ t ∈ range 4,
    valid k t = true ∧ ∀ u ∈ range 4, t ≠ u →
      outside (first k t) k u = true ∨ outside (second k t) k u = true := by
  decide +kernel

theorem unequal {a b : ℕ} (h : different a b = true) : paint a ≠ paint b :=
  different_ok h false false

theorem avoids {v k u : ℕ} (h : outside v k u = true) : paint v ∉ edge k u := by
  simp only [outside,Bool.and_eq_true] at h
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := h
  simp [edge,unequal ha,unequal hb,unequal hc,unequal hd]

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

end FourCert

open FourCert in
theorem four_needed (k : ℕ) (hk : k ∈ range 12)
    (h : fullRank (B ∪ couple k)) : 4 ≤ (quads (B ∪ couple k)).card := by
  have check := tested k hk ((Probe.rank_sample k hk).mp h)
  have subset : (range 4).image (edge k) ⊆ quads (B ∪ couple k) := by
    intro C hC
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hC
    exact realizes (check t ht).1
  have inj : Set.InjOn (edge k) (↑(range 4) : Set ℕ) := by
    intro t ht u hu he
    by_contra ne
    rcases (check t ht).2 u hu ne with hx | hx
    · apply avoids hx
      rw [← he]
      simp [edge]
    · apply avoids hx
      rw [← he]
      simp [edge]
  simpa only [card_image_of_injOn inj,card_range] using card_le_card subset

end F
