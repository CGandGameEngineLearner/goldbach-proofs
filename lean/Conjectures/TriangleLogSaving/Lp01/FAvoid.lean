import Conjectures.TriangleLogSaving.Lp01.FStats
import Conjectures.TriangleLogSaving.Lp01.CubeSpec

namespace LP01.Families
open Finset

def family : Finset (Finset ℕ) := cube S T ∪ (univ.image CS ∪ univ.image CT)

lemma cube_in : cube S T ⊆ family := subset_union_left

lemma cs_in (i : Fin 4) : CS i ∈ family :=
  mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩))

lemma ct_in (i : Fin 4) : CT i ∈ family :=
  mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩))

lemma mem_family {Y : Finset ℕ} (h : Y ∈ family) :
    Y ∈ cube S T ∨ ∃ i, Y = CS i ∨ Y = CT i := by
  rcases mem_union.mp h with h|h
  · exact Or.inl h
  right
  rcases mem_union.mp h with h|h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨i, Or.inl rfl⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨i, Or.inr rfl⟩

/- If each of twelve disjoint blocks is hit, J has exactly one representative
   in each. A cross pair can then use the opposite half of each special block. -/
private lemma hit_all {J : Finset ℕ} (hj : J.card ≤ 12)
    (hit : ∀ i, ∃ j ∈ J, j ∈ S i ∪ T i) :
    ∃ q : Fin 4, CS q ∩ J = CT q ∩ J := by
  choose f hjf hgf using hit
  have hinj : Function.Injective f := by
    intro i j he
    have h1 := tagBoth (hgf i)
    have h2 := tagBoth (hgf j)
    rw [he] at h1
    exact Fin.ext (h1.symm.trans h2)
  have he : univ.image f = J := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      obtain ⟨i,-,rfl⟩ := mem_image.mp ht
      exact hjf i
    · rwa [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  let a := tag (f 1) % 2
  let d := tag (f 2) % 2
  have ha : a < 2 := Nat.mod_lt _ (by decide)
  have hd : d < 2 := Nat.mod_lt _ (by decide)
  let q : Fin 4 := ⟨2*(1-a)+(1-d), by omega⟩
  have qa : q.val / 2 ≠ tag (f 1) % 2 := by change (2*(1-a)+(1-d))/2 ≠ a; omega
  have qd : q.val % 2 ≠ tag (f 2) % 2 := by change (2*(1-a)+(1-d)) % 2 ≠ d; omega
  have exactly : Disjoint (CS q ∪ CT q) J := by
    apply disjoint_left.mpr
    intro t ht hjt
    rw [← he] at hjt
    obtain ⟨i,-,rfl⟩ := mem_image.mp hjt
    have hi := tagBoth (hgf i)
    rcases tagCross ht with h|⟨h,g⟩|⟨h,g⟩
    · omega
    · have : i = 1 := Fin.ext (hi.symm.trans h)
      subst i
      exact qa g.symm
    · have : i = 2 := Fin.ext (hi.symm.trans h)
      subst i
      exact qd g.symm
  obtain ⟨hs,ht⟩ := disjoint_union_left.mp exactly
  exact ⟨q, (disjoint_iff_inter_eq_empty.mp hs).trans
    (disjoint_iff_inter_eq_empty.mp ht).symm⟩

private lemma missed {J : Finset ℕ} (i : Fin 12)
    (h : ¬∃ j ∈ J, j ∈ S i ∪ T i) :
    side S T {i} ∩ J = side S T ∅ ∩ J := by
  ext j
  simp only [mem_inter]
  by_cases hj : j ∈ J
  · have hn : j ∉ S i ∪ T i := fun hh => h ⟨j, hj, hh⟩
    have hs : j ∉ S i := fun hh => hn (mem_union_left _ hh)
    have ht : j ∉ T i := fun hh => hn (mem_union_right _ hh)
    simp only [side,mem_biUnion,mem_singleton, notMem_empty, ite_false]
    have ha (a : Fin 12) : (j ∈ if a = i then S a else T a) ↔ j ∈ T a := by
      by_cases e : a = i
      · subst a
        simp [hs,ht]
      · rw [ite_eq_right e]
    simp only [ha]
  · simp [hj]

lemma avoidance
    (hrow : ∀ i, S i ⊆ A ∧ T i ⊆ A ∧ Disjoint (S i) (T i) ∧ same (S i) (T i) ∧
      G (S i) = G (T i)+1)
    (hc : ∀ i, CS i ⊆ A ∧ CT i ⊆ A ∧ same (CS i) (CT i) ∧ G (CS i) = G (CT i)+1)
    (J : Finset ℕ) (hj : J.card ≤ 12) :
    ∃ B ∈ family, ∃ Y ∈ family, same B Y ∧ B ∩ J = Y ∩ J ∧ G B ≠ G Y := by
  by_cases h : ∀ i, ∃ j ∈ J, j ∈ S i ∪ T i
  · obtain ⟨q,hq⟩ := hit_all hj h
    refine ⟨_,cs_in q,_,ct_in q,(hc q).2.2.1,hq,?_⟩
    rw [(hc q).2.2.2]
    omega
  · obtain ⟨i,hi⟩ := not_forall.mp h
    refine ⟨_,cube_in (side_in_cube S T {i}),_,cube_in (side_in_cube S T ∅),
      side_same hrow separate {i}, missed i hi, ?_⟩
    rw [side_G hrow separate,side_G hrow separate,card_singleton,card_empty]
    omega

end LP01.Families
