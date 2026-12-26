import Conjectures.TriangleLogSaving.Oy02.AdmissibleFit

namespace F.OX
open Finset GapSolve
open scoped Classical

private def anchors (k i : ℕ) : List ℕ :=
  [word k 0, word k 1, ccode 4690, ccode 2672, ccode 849, ccode 4117, ccode i]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem gap_certificate : ∀ k ∈ [7,11], ∀ i ∈ group 17, ∀ t ∈ List.range 784,
    (∃ z ∈ anchors k i, checks z (bad t) = true) ∨
    (∀ j ∈ group 22, (i = 1848 ∨ (j ≠ 3085 ∧ j ≠ 3095)) → checks (ccode j) (bad t) = true) ∨
    (∀ u ∈ group 23, checks (ccode u) (bad t) = true) ∨
    (∀ v ∈ group 25, checks (ccode v) (bad t) = true) := by
  decide +kernel

private theorem double_certificate : ∀ k ∈ [7,11],
    checks (word k 1) (12,46,92,118) = true ∧
    checks (ccode 2672) (12,46,92,118) = true := by decide +kernel

private theorem inCouple (k n : ℕ) (hn : n < 2) : paint (word k n) ∈ couple k :=
  mem_image_of_mem (showrow k) (mem_range.mpr hn)

private theorem inPassive {k i j u v n : ℕ} (hn : n ∈ passive i j u v) :
    paint (ccode n) ∈ deck k i j u v := by
  rw [← cut_paint]
  exact mem_union_right _ (mem_image_of_mem cut hn)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem inAnchors {k i j u v z : ℕ} (hz : z ∈ anchors k i) :
    paint z ∈ deck k i j u v := by
  simp only [anchors,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h|h|h|h
  · rw [h]
    exact mem_union_left _ (inCouple k 0 (by decide))
  · rw [h]
    exact mem_union_left _ (inCouple k 1 (by decide))
  · rw [h]
    exact inPassive (n := 4690) (by simp [passive])
  · rw [h]
    exact inPassive (n := 2672) (by simp [passive])
  · rw [h]
    exact inPassive (n := 849) (by simp [passive])
  · rw [h]
    exact inPassive (n := 4117) (by simp [passive])
  · rw [h]
    exact inPassive (n := i) (by simp [passive])

private theorem present {H : Finset (Finset ℕ)} {z : ℕ} {t : ℕ × ℕ × ℕ × ℕ}
    (hm : paint z ∈ H) (hc : checks z t = true) : paint z ∈ H.filter (fun V => hit V t) := by
  refine mem_filter.mpr ⟨hm,?_⟩
  obtain ⟨x,y,a,b⟩ := t
  simpa only [checks,decide_eq_true_eq,ne_eq,marked,hit] using hc

theorem deck_sep {k i j u v : ℕ} (hk : k = 7 ∨ k = 11) (hp : Params i j u v) :
    sep (B ∪ deck k i j u v) := by
  have hd : Disjoint B (deck k i j u v) :=
    disjoint_left.mpr fun _ hc hC => (mem_filter.mp (deck_E hk hp hC)).2.1.2.1 hc
  have hkl : k ∈ [7,11] := by simpa using hk
  refine sep_of_gaps hd fun t ht => ?_
  split
  next h =>
    rw [h]
    obtain ⟨h1,h2⟩ := double_certificate k hkl
    have ha := inCouple k 1 (by decide)
    have hb : 2672 ∈ passive i j u v := by simp [passive]
    refine one_lt_card.mpr ⟨_,present (mem_union_left _ ha) h1,_,present (inPassive hb) h2,?_⟩
    intro e
    rw [← cut_paint] at e
    exact disjoint_left.mp (disjointCouple hk) ha
      (mem_image.mpr ⟨2672,passive_subset hp hb,e.symm⟩)
  next =>
    obtain ⟨hi,hj,hu,hv,hij⟩ := hp
    apply card_pos.mpr
    rcases gap_certificate k hkl i hi t (List.mem_range.mpr (mem_range.mp ht)) with
      ⟨z,hz,h⟩ | h | h | h
    · exact ⟨_,present (inAnchors hz) h⟩
    · exact ⟨_,present (inPassive (by simp [passive])) (h j hj hij)⟩
    · exact ⟨_,present (inPassive (by simp [passive])) (h u hu)⟩
    · exact ⟨_,present (inPassive (by simp [passive])) (h v hv)⟩

theorem converse {k i j u v : ℕ} (hk : k = 7 ∨ k = 11) (hp : Params i j u v) :
    ten (deck k i j u v) := ⟨deck_E hk hp, deck_card hk hp, deck_sep hk hp⟩

end F.OX
