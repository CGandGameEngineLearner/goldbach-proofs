import Conjectures.TriangleLogSaving.Ou02.Sparse
import Conjectures.TriangleLogSaving.Ou02.Tops

namespace OU02.Deduce
open Finset
open scoped Classical

def laws4 : List ℕ := [
  0x7f3ca1858e11aef079d144e25c322289f211d6d9ac5,
  0x248ae1f7791e0085574257aeeb83bfc3b22aae1360a,
  0x583f94123a12ce1a9e139cd08d4df349c2c61f4a6d0,
  0x5343217e09826640c5a628ccd5e61f4eafe2d5d5860]

private lemma masked {X : Finset ℕ} (hx : X ⊆ D) (w : ℕ) :
    oddPart (mark X &&& w) = false ↔ Even (X ∩ OL.Law.view w).card := by
  have h : mark X &&& w = mark (X ∩ OL.Law.view w) := by
    apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and, Bool.and_eq_true, mem_mark, mem_mark, mem_inter]
    exact and_congr_right fun h => OL.Law.view_eq w j (hx h)
  rw [h, odd_spec (inter_subset_left.trans hx)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private lemma tests : ∀ w ∈ laws4,
    OL.Law.dot OL.Law.full w = false ∧
    ∀ i ∈ I \ L, oddPart (K.code false i &&& w) = false := by
  decide +kernel

theorem odd_false {X : Finset ℕ} (hx : X ⊆ D) (okx : ok X) (w : ℕ) (hw : w ∈ laws4) :
    oddPart (mark X &&& w) = false := by
  rw [masked hx]
  apply okx
  have sub : OL.Law.view w ⊆ OL.D := filter_subset _ _
  obtain ⟨he,hr⟩ := tests w hw
  rw [OL.Law.dot_spec sub OL.Law.full_eq (OL.Law.view_eq w), inter_eq_right.mpr sub] at he
  refine mem_filter.mpr ⟨mem_powerset.mpr sub, he, ?_⟩
  intro C hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  have hs : r i ⊆ D := by rw [row_eq hi]; exact filter_subset _ _
  rw [← masked hs, mark_row hi]
  exact hr i hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private lemma check_tops : ∀ m ∈ tops,
    ((List.range 171).filter m.testBit).length ≤ 85 := by
  decide +kernel

theorem tops_small {X : Finset ℕ} (hx : X ⊆ D) (h : mark X ∈ tops) : X.card ≤ 85 := by
  have sub : X ⊆ ((List.range 171).filter (mark X).testBit).toFinset := by
    intro j hj
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr (mem_range.mp (hx hj)), (mem_mark X j).mpr hj⟩)
  exact (card_le_card sub).trans ((List.toFinset_card_le _).trans (check_tops _ h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma check_zeroes : ∀ i ∈ range 2, ((List.range 171).map (weight i)).sum = 0 := by
  decide +kernel

theorem zeroes (i : ℕ) (hi : i < 2) : ∑ x ∈ D, weight i x = 0 := by
  have h := check_zeroes i (mem_range.mpr hi)
  rw [← List.sum_toFinset (weight i) List.nodup_range, List.toFinset_range] at h
  exact h

end OU02.Deduce
