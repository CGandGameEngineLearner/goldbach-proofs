import Conjectures.TriangleLogSaving.Kb02.Family
import Conjectures.TriangleLogSaving.Kb02.Vacant
import Conjectures.TriangleLogSaving.Kb02.Passed
import Conjectures.TriangleLogSaving.Kb02.Safe
/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's Jr06 in goldbach-proofs. The design, supports
and group labelling here pertain to the modified supports of Kb02. -/
namespace Extra
open Finset
open JRSeven (D)

noncomputable section
open scoped Classical
variable {e p q : ℕ} {m d : ℕ → ℝ}
-- Two disjoint half-mass rows exhaust the positive support. Within
-- their parent union a vacant cut forces the total difference to vanish.
-- The light-support obstruction then leaves only the two-point case.
lemma recover_bucket (h : Scene e m d) (hp : p < 38) (hq : q < 38)
    (hs : live m ⊆ R (block p) ∪ R (block q)) : ∀ x ∈ D,d x = 0 := by
  intro x hx
  by_contra hn
  have hz := total_zero h hp hq hs
  have hc := many h hz ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩
  have ha := light_size h hc
  have sub := h.incl.trans hs
  obtain ⟨i,hi,ie,j,hj,je,oi,oj,ds⟩ :=
    clash (A:=light m d) hp hq ((filter_subset ..).trans sub) ha e (expose_light h hz hs)
  have hd : diff d = light m d := by
    refine Subset.antisymm ?_ (filter_subset ..)
    intro y hy
    refine mem_filter.mpr ⟨hy,fun u => ?_⟩
    by_cases iy : y ∈ R i
    · apply no_bright h hz ha hj je oj hy u
      exact fun jy => disjoint_left.mp ds (mem_inter.mpr ⟨iy,sub hy⟩) (mem_inter.mpr ⟨jy,sub hy⟩)
    exact no_bright h hz ha hi ie oi hy u iy
  rw [← hd] at oi oj
  have hh := full h (inter_subset_left.trans (inside i)) (inter_subset_left.trans (inside j))
    (restrict_bal h hs (iso_bal h hz hi ie oi)) (restrict_bal h hs (iso_bal h hz hj je oj)) ds
  have le : diff d ⊆ (R i ∩ diff d) ∪ (R j ∩ diff d) := by
    intro z hz
    rcases mem_union.mp (hh (h.incl hz)) with hi|hj
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hi).1,hz⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hj).1,hz⟩)
  have le' := (hc.trans (card_le_card le)).trans (card_union_le _ _)
  omega


def Collider := ∀ ⦃e : ℕ⦄ ⦃m d : ℕ → ℝ⦄, e ∈ I → Scene e m d →
    (∀ i ∈ active e d, ∀ j ∈ active e d, touch i j) → ∀ x ∈ D, d x = 0

lemma recover (collide : Collider) (he : e ∈ I) (h : Scene e m d) :
    ∀ x ∈ D,d x = 0 := by
  by_cases hs : ∀ i ∈ active e d, ∀ j ∈ active e d, touch i j
  · exact collide he h hs
  push Not at hs
  obtain ⟨i,hi,j,hj,hno⟩ := hs
  have sub := full h (inside i) (inside j) (h.bal i hi) (h.bal j hj) (not_not.mp hno)
  have u := grouped (act_in e d hi)
  have v := grouped (act_in e d hj)
  exact recover_bucket h u.1 v.1 (sub.trans (union_subset_union u.2 v.2))
end
end Extra
