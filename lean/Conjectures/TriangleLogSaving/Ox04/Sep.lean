import Conjectures.TriangleLogSaving.Ox04.Member
import Conjectures.TriangleLogSaving.Os04.Gaps
namespace OX4
open Finset F F.Entry F.GapSolve
open scoped Classical

private def axisPair := (p17 ×ˢ p22).filter fun q =>
  ¬ (q.1 = 1856 ∧ (q.2 = 3085 ∨ q.2 = 3095))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private lemma regular : ∀ i ∈ range 784, i ≠ 547 →
    (∃ a ∈ keys, ∀ j ∈ pool a, checks (smallCode j) (bad i) = true) ∨
    (∀ k ∈ stages, ∃ j ∈ range 2, checks (word k j) (bad i) = true) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private lemma singular : ∀ p ∈ axisPair, checks (smallCode p.1) (bad 547) = true ∨
    checks (smallCode p.2) (bad 547) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private lemma twiceOX : ∀ k ∈ stages, ∃ j ∈ range 2,
    checks (word k j) (12,46,92,118) = true ∧ checks (smallCode 2672) (12,46,92,118) = true ∧
    ∃ x ∈ range 171, flag (word k j) x ≠ flag (smallCode 2672) x := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma separated {k q} (hk : k ∈ stages) (hq : q ∈ stocks)
    (hd : Disjoint B (couple k ∪ dry q)) : sep (B ∪ (couple k ∪ dry q)) := by
  have take {v : ℕ} {t : ℕ × ℕ × ℕ × ℕ} (hv : paint v ∈ couple k ∪ dry q)
      (h : checks v t = true) : paint v ∈ (couple k ∪ dry q).filter (fun V => hit V t) := by
    refine mem_filter.mpr ⟨hv,?_⟩
    obtain ⟨x,y,z,w⟩ := t
    simpa only [checks,decide_eq_true_eq,ne_eq,marked,hit] using h
  have leftM {j : ℕ} (hj : j ∈ range 2) : paint (word k j) ∈ couple k ∪ dry q :=
    mem_union_left _ (mem_image_of_mem (showrow k) hj)
  have rightM {j : ℕ} (hj : j ∈ ids q) : paint (smallCode j) ∈ couple k ∪ dry q :=
    mem_union_right _ (mem_image_of_mem tile hj)
  refine sep_of_gaps hd fun i hi => ?_
  split
  next h =>
    rw [h]
    obtain ⟨j,hj,a,b,x,_,e⟩ := twiceOX _ hk
    refine one_lt_card.mpr ⟨_,take (leftM hj) a,_,take (rightM (j := 2672) (by simp [ids])) b,?_⟩
    intro eq
    apply e
    exact Bool.eq_iff_iff.mpr (by rw [marked,marked,eq])
  next =>
    apply card_pos.mpr
    by_cases hs : i = 547
    · subst i
      have hx : q.1 ∈ axisPair := (mem_product.mp hq).1
      rcases singular _ hx with a | a
      · exact ⟨_,take (rightM (j := q.1.1) (by simp [ids])) a⟩
      · exact ⟨_,take (rightM (j := q.1.2) (by simp [ids])) a⟩
    rcases regular i hi hs with ⟨a,ha,hh⟩ | hh
    · have hm : pick q a ∈ ids q := by
        rw [ids_eq]
        exact mem_image_of_mem (pick q) (List.mem_toFinset.mpr ha)
      exact ⟨_,take (rightM hm) (hh _ (pickPool hq ha))⟩
    · obtain ⟨j,hj,h⟩ := hh k hk
      exact ⟨_,take (leftM hj) h⟩
end OX4
