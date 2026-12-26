import Conjectures.TriangleLogSaving.Ox01.Quads
import Conjectures.TriangleLogSaving.Ox01.Base

namespace OX1
open F Finset
open scoped Classical
namespace Loss
open F.Family
open F.FourCert (unequal)
def boss (i : ℕ) := if i ∈ p23 then 2 else 11
def altEdge (k i : ℕ) : Cuts :=
  {paint (word k 0),paint (word k 1),r (boss i),tile i}

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
private lemma numericLoss : ∀ k ∈ ({2,5} : Finset ℕ), ∀ i ∈ forbidden k,
    boss i ∈ I \ L ∧ (altEdge k i).card = 4 ∧
    altEdge k i ∉ Cases.exhibited k ∧ can (word k 0) (word k 1) (F.code (boss i)) (smallCode i) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private lemma extra {q : State} {k i : ℕ} (hk : k ∈ ({2,5} : Finset ℕ))
    (hi : i ∈ forbidden k) (hx : i ∈ ids q) :
    altEdge k i ∈ quads (B ∪ (couple k ∪ dry q)) ∧ altEdge k i ∉ Cases.exhibited k := by
  obtain ⟨ho,hc,hn,hv⟩ := numericLoss k hk i hi
  refine ⟨?_,hn⟩
  obtain ⟨m,hp,ea,eb,ec,ed⟩ := together hv
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,hc⟩,m,hp,?_⟩
  · unfold altEdge
    rw [insert_subset_iff,insert_subset_iff,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_union_right _ (mem_union_left _ (mem_image_of_mem (showrow k) (by decide : 0 ∈ range 2))),
      mem_union_right _ (mem_union_left _ (mem_image_of_mem (showrow k) (by decide : 1 ∈ range 2))),
      mem_union_left _ (mem_image_of_mem r ho),mem_union_right _ (mem_union_right _ (mem_image_of_mem tile hx))⟩
  · intro U hu
    simp only [altEdge,mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ea
    · exact eb
    · exact ec
    · exact ed

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma necess {k : ℕ} {q : State} (hk : k ∈ stages) (h : (couple k ∪ dry q) ∈ best) :
    allowed k q := by
  have keep : ∀ t ∈ stages, t ∈ range 12 ∧ Probe.keep t = true := by decide +kernel
  obtain ⟨hr,hp⟩ := keep k hk
  obtain ⟨ok,n,_⟩ := Cases.checked k hr hp
  have subq : Cases.exhibited k ⊆ quads (B ∪ (couple k ∪ dry q)) := by
    intro V hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    exact quads_mono (union_subset_union (Subset.refl B) (show couple k ⊆ couple k ∪ dry q from subset_union_left))
      (Cases.realizes (ok t ht))
  have hc : (quads (B ∪ (couple k ∪ dry q))).card = 4 := (mem_filter.mp h).2
  have bound := card_le_card subq
  rw [n,hc] at bound
  have good : k = 2 ∨ k = 5 := by
    by_contra hn
    rw [Cases.width,if_neg hn] at bound
    exact (by decide : ¬ 5 ≤ (4 : ℕ)) bound
  have eq := eq_of_subset_of_card_le subq (le_of_eq (by rw [hc,n,Cases.width,if_pos good]))
  have avoid (i : ℕ) (hi : i ∈ ids q) : i ∉ forbidden k := by
    intro hg
    obtain ⟨hu,hn⟩ := extra (by simp only [mem_insert,mem_singleton]; exact good) hg hi
    exact hn (by rw [eq]; exact hu)
  exact ⟨good.symm,avoid _ (by simp [ids]),avoid _ (by simp [ids])⟩
end Loss
end OX1
