import Mathlib

/- Counts of close pairs in a union. A cross pair can be paid for by
an endpoint having sufficiently many neighbours of its own colour. -/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Spatial.Near

variable {α : Type*} [MetricSpace α] {X Y : Finset α} {x y : α} {v : ℝ}

def ball (X : Finset α) (v : ℝ) (x : α) := X.filter fun y => dist x y ≤ v

def pairs (X Y : Finset α) (v : ℝ) :=
  (X ×ˢ Y).filter fun p => dist p.1 p.2 ≤ v

theorem mem_pairs {p : α × α} :
    p ∈ pairs X Y v ↔ p.1 ∈ X ∧ p.2 ∈ Y ∧ dist p.1 p.2 ≤ v := by
  simp only [pairs,mem_filter,mem_product,and_assoc]

theorem close_sum (X Y : Finset α) (v : ℝ) :
    (pairs X Y v).card = ∑ x ∈ X, (ball Y v x).card := by
  simp only [pairs,ball,card_filter,sum_product]

theorem close_comm (X Y : Finset α) (v : ℝ) :
    (pairs X Y v).card = (pairs Y X v).card := by
  simp only [pairs,card_filter,sum_product]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [dist_comm]

theorem grow (Y : Finset α) (h : dist x y ≤ v) : ball Y v x ⊆ ball Y (2*v) y := by
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,by linarith [dist_triangle y x z,dist_comm y x]⟩

theorem assigned (X Y : Finset α) (v : ℝ) :
    (pairs X Y v).card ≤ (pairs X X (2*v)).card + (pairs Y Y (2*v)).card := by
  let f (x : α) := (ball Y v x).card ≤ (ball X (2*v) x).card
  let A := X.filter f
  let B := X.filter fun x => ¬f x
  have hA : (pairs A Y v).card ≤ (pairs X X (2*v)).card := by
    rw [close_sum,close_sum]
    exact (sum_le_sum (s:=A) (f := fun x => (ball Y v x).card)
      (g := fun x => (ball X (2*v) x).card) (fun x hx => (mem_filter.mp hx).2)).trans
      (sum_le_sum_of_subset (filter_subset ..))
  have hB : (pairs B Y v).card ≤ (pairs Y Y (2*v)).card := by
    rw [close_comm,close_sum,close_sum]
    refine sum_le_sum fun y _ => ?_
    rcases (ball B v y).eq_empty_or_nonempty with e|⟨x,hx⟩
    · simp [e]
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have hw : ball B v y ⊆ ball X (2*v) x :=
      (filter_subset_filter _ (show B ⊆ X from filter_subset ..)).trans (grow X he)
    have hh := le_of_not_ge (show ¬f x from (mem_filter.mp hx).2)
    exact (card_le_card hw).trans (hh.trans (card_le_card (grow Y (by rwa [dist_comm]))))
  have ht : pairs X Y v ⊆ pairs A Y v ∪ pairs B Y v := by
    intro p hp
    obtain ⟨hx,hy,hv⟩ := mem_pairs.mp hp
    by_cases h : f p.1
    · exact mem_union_left _ (mem_pairs.mpr ⟨mem_filter.mpr ⟨hx,h⟩,hy,hv⟩)
    · exact mem_union_right _ (mem_pairs.mpr ⟨mem_filter.mpr ⟨hx,h⟩,hy,hv⟩)
  exact (card_le_card ht).trans ((card_union_le ..).trans (Nat.add_le_add hA hB))

theorem rows (X Y A : Finset α) (v : ℝ) :
    (pairs (X ∪ Y) A v).card ≤ (pairs X A v).card + (pairs Y A v).card := by
  have h : pairs (X ∪ Y) A v ⊆ pairs X A v ∪ pairs Y A v := by
    intro p hp
    simpa only [mem_pairs,mem_union,or_and_right] using (mem_pairs.mp hp)
  exact (card_le_card h).trans (card_union_le ..)

theorem union_cost (X Y : Finset α) (hv : 0 ≤ v) :
    (pairs (X ∪ Y) (X ∪ Y) v).card ≤
      3*((pairs X X (2*v)).card + (pairs Y Y (2*v)).card) := by
  have sub (D : Finset α) : (pairs D D v).card ≤ (pairs D D (2*v)).card := by
    apply card_le_card
    intro p hp
    obtain ⟨hx,hy,h⟩ := mem_pairs.mp hp
    exact mem_pairs.mpr ⟨hx,hy,by linarith⟩
  apply (rows X Y _ v).trans
  rw [close_comm X (X ∪ Y),close_comm Y (X ∪ Y)]
  have h := rows X Y X v
  have ht := rows X Y Y v
  have hh := assigned X Y v
  rw [close_comm Y X] at h
  have hX := sub X
  have hY := sub Y
  omega

theorem diagonal (X : Finset α) (v : ℝ) :
    (pairs X X v).card ≤ X.card + (X.offDiag.filter fun p => dist p.1 p.2 ≤ v).card := by
  have h : pairs X X v ⊆ X.diag ∪ (X.offDiag.filter fun p => dist p.1 p.2 ≤ v) := by
    intro p hp
    obtain ⟨hx,hy,hv⟩ := mem_pairs.mp hp
    by_cases he : p.1 = p.2
    · exact mem_union_left _ (mem_diag.mpr ⟨hx,he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,he⟩,hv⟩)
  simpa using (card_le_card h).trans (card_union_le ..)

end Erdos89.Spatial.Near
end
