import Conjectures.TriangleLogSaving.Gv01.VEdges

namespace GV01
open Finset

private theorem flip_aux (S : Finset ℕ) (sub : S ⊆ I)
    (edge_mid : 11999953 ∈ S ∧ 11999991 ∉ S)
    (endpoints : 8000001 ∈ S ∧ 15999943 ∈ S)
    (nextPoint : 8000019 ∈ S)
    (edge_bounds : ∀ {x : ℕ}, x ∈ S →
      (x = 8000001 ∨ 8000019 ≤ x) ∧ (x = 15999943 ∨ x ≤ 15999921)) :
    ∃ C : Finset ℕ, C ⊆ I ∧ C.card = S.card ∧
      (∀ j ∈ Icc 3999973 n, R C j = R S j) ∧ ¬cong S C := by
  let commonCore := S.erase 11999953
  let flipped := insert 11999991 commonCore
  let hits (S : Finset ℕ) (j : ℕ) := S.filter fun x => x+j ∈ S

  have flipped_subset : flipped ⊆ I := by
    intro x h
    rcases mem_insert.mp h with hx|hx
    · subst x
      exact mem_I.mpr (by omega)
    · exact sub (mem_erase.mp hx).2

  have flipped_count : flipped.card = S.card := by
    have hn : 11999991 ∉ commonCore := fun h => edge_mid.2 (mem_erase.mp h).2
    unfold flipped
    rw [card_insert_of_notMem hn]
    exact card_erase_add_one edge_mid.1

  have old_hits {j : ℕ} (hj : 3999973 ≤ j) (x : ℕ) :
      x ∈ hits S j ↔ (x = 11999953 ∧ j = 3999990) ∨ x ∈ hits commonCore j := by
    simp only [hits, commonCore, mem_filter, mem_erase]
    constructor
    · rintro ⟨ha,hb⟩
      have := edge_bounds ha
      have := edge_bounds hb
      by_cases h : x = 11999953
      · left
        omega
      · exact .inr ⟨⟨h,ha⟩,by omega,hb⟩
    · rintro (⟨rfl,rfl⟩|⟨⟨_,ha⟩,_,hb⟩)
      · exact ⟨edge_mid.1,endpoints.2⟩
      · exact ⟨ha,hb⟩

  have new_hits {j : ℕ} (hj : 3999973 ≤ j) (x : ℕ) :
      x ∈ hits flipped j ↔ (x = 8000001 ∧ j = 3999990) ∨ x ∈ hits commonCore j := by
    simp only [hits, flipped, commonCore, mem_filter, mem_insert, mem_erase]
    constructor
    · rintro ⟨ha,hb⟩
      rcases ha with ha|⟨hn,ha⟩
      · rcases hb with hb|⟨_,hb⟩
        · omega
        · have := edge_bounds hb
          omega
      · rcases hb with hb|hb
        · have := edge_bounds ha
          left
          omega
        · exact .inr ⟨⟨hn,ha⟩,hb⟩
    · rintro (⟨rfl,rfl⟩|⟨ha,hb⟩)
      · exact ⟨.inr ⟨by omega,endpoints.1⟩,.inl rfl⟩
      · exact ⟨.inr ha,.inr hb⟩

  have flipped_hits (j : ℕ) (hj : j ∈ Icc 3999973 n) :
      R flipped j = R S j := by
    have h := (mem_Icc.mp hj).1
    change (hits flipped j).card = (hits S j).card
    by_cases he : j = 3999990
    · have ho : hits S j = insert 11999953 (hits commonCore j) := by
        ext x
        rw [old_hits h, mem_insert, and_iff_left he]
      have hc : hits flipped j = insert 8000001 (hits commonCore j) := by
        ext x
        rw [new_hits h, mem_insert, and_iff_left he]
      have ha : 11999953 ∉ hits commonCore j := by
        intro hx
        exact (mem_erase.mp (mem_filter.mp hx).1).1 rfl
      have hb : 8000001 ∉ hits commonCore j := by
        intro hx
        subst j
        exact edge_mid.2 (mem_erase.mp (mem_filter.mp hx).2).2
      rw [ho, hc, card_insert_of_notMem ha, card_insert_of_notMem hb]
    · apply congrArg Finset.card
      ext x
      rw [new_hits h, old_hits h]
      simp [he]

  have flipped_edges {x : ℕ} (hx : x ∈ flipped) :
      (x = 8000001 ∨ 8000019 ≤ x) ∧ (x = 15999943 ∨ x ≤ 15999921) := by
    rcases mem_insert.mp hx with h|h
    · omega
    · exact edge_bounds (mem_erase.mp h).2

  have flipped_not_cong : ¬cong S flipped := by
    rintro ⟨a,s,hs,h⟩
    have im (x : ℕ) (hx : x ∈ S) : ∃ z ∈ flipped, a+s*(x:ℤ) = (z:ℤ) :=
      (h _).mp ⟨x,hx,rfl⟩
    obtain ⟨l,hl,hel⟩ := im _ endpoints.1
    obtain ⟨r,hr,her⟩ := im _ endpoints.2
    have eh := flipped_edges hl
    have er := flipped_edges hr
    rcases hs with rfl|rfl
    · obtain ⟨z,hz,ez⟩ := im _ edge_mid.1
      simp only [one_mul] at hel her ez
      have ha : a = 0 := by omega
      have he : z = 11999953 := by omega
      rcases mem_insert.mp hz with e|e
      · omega
      · exact (mem_erase.mp e).1 he
    · obtain ⟨z,hz,ez⟩ := im 8000019 nextPoint
      simp only [neg_one_mul] at hel her ez
      have ha : a = 23999944 := by omega
      have := flipped_edges hz
      omega

  exact ⟨flipped, flipped_subset, flipped_count, flipped_hits, flipped_not_cong⟩

theorem negative : ¬rigid 3999973 := by
  obtain ⟨C,hs,hc,hr,hn⟩ := flip_aux B (fun _ hx => mem_I.mpr (mem_B.mp hx).1)
    edge_mid ⟨endpoints.1,endpoints.2.1⟩
    ((edge_left (by omega) (by omega)).mpr (.inr rfl)) edge_bounds
  exact fun h => hn (h C hs hc hr)

end GV01
