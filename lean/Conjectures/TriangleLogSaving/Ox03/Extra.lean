import Conjectures.TriangleLogSaving.Ox03.Config
namespace OX3
open F Finset
open scoped Classical
namespace Loss
open F.Family
open F.FourCert (unequal)
def badIx : Finset ℕ := {1856,3419,4219,4221,4223,4225}
def boss (i : ℕ) := if i = 1856 ∨ i = 3419 then 0 else 12
def altEdge (i : ℕ) : Cuts := {paint (word 4 0),paint (word 4 1),r (boss i),tile i}
def standard := edges.image (fun t => block 4 t.1 t.2)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
private lemma numericLoss : ∀ i ∈ badIx,
    boss i ∈ I \ L ∧ (altEdge i).card = 4 ∧
    altEdge i ∉ standard ∧ can (word 4 0) (word 4 1) (F.code (boss i)) (smallCode i) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma extra {q : State} {i : ℕ} (hi : i ∈ badIx) (hx : i ∈ ids q) :
    altEdge i ∈ quads (board 4 q) ∧ altEdge i ∉ standard := by
  obtain ⟨ho,hc,hn,hv⟩ := numericLoss i hi
  refine ⟨?_,hn⟩
  obtain ⟨m,hp,ea,eb,ec,ed⟩ := together hv
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,hc⟩,m,hp,?_⟩
  · unfold altEdge
    rw [insert_subset_iff,insert_subset_iff,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_union_right _ (mem_union_left _ (mem_image_of_mem (showrow 4) (by decide : 0 ∈ range 2))),
      mem_union_right _ (mem_union_left _ (mem_image_of_mem (showrow 4) (by decide : 1 ∈ range 2))),
      mem_union_left _ (mem_image_of_mem r ho),mem_union_right _ (mem_union_right _ (mem_image_of_mem tile hx))⟩
  · intro U hu
    simp only [altEdge,mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ea
    · exact eb
    · exact ec
    · exact ed

end Loss

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
lemma extra4 {q : State} (hq : q ∈ stocks) (hs : ¬ tenShape q) :
    ∃ T ∈ quads (board 4 q), T ∉ edges.image (fun t => block 4 t.1 t.2) := by
  have pick : ∃ i ∈ Loss.badIx, i ∈ ids q := by
    by_contra! h
    have no (i : ℕ) (hi : i ∈ ids q) : i ∉ Loss.badIx := fun e => h i e hi
    have p := mem_product.mp hq
    have ha : q.1.1 ∈ p17 := (mem_product.mp (mem_filter.mp p.1).1).1
    have hc : q.2.2 ∈ p25 := (mem_product.mp p.2).2
    have a : ∀ i ∈ p17, i ∉ Loss.badIx → i = 1848 := by decide
    have c : ∀ i ∈ p25, i ∉ Loss.badIx → i ∈ ({4220,4222,4224,4226} : Finset ℕ) := by decide
    apply hs
    refine ⟨a _ ha (no _ (by simp [ids])),?_,c _ hc (no _ (by simp [ids]))⟩
    intro e
    exact no 3419 (by simp [ids,e]) (by decide)
  obtain ⟨i,hi,hx⟩ := pick
  exact ⟨Loss.altEdge i,Loss.extra hi hx⟩
end OX3
