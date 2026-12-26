import Conjectures.TriangleLogSaving.Om01.Basic

namespace OM01
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

abbrev Cut := Finset ℕ
abbrev Family := Finset Cut

def lost := solutions true \ solutions false
def star (X : Cut) := lost.filter fun H => X ∈ H

lemma lost_iff {H : Family} :
    H ∈ lost ↔ H ∈ cutsS.powersetCard 2 ∧ works true H ∧ ¬ works false H := by
  simp only [lost, mem_sdiff, solutions, mem_filter]
  tauto

lemma large {H : Family} (h : H ∈ lost) : H.card = 2 :=
  (mem_powersetCard.mp (lost_iff.mp h).1).2

lemma mono : solutions false ⊆ solutions true := by
  intro H h
  obtain ⟨hH,h⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hH,?_⟩
  intro E he w v hw hv hs
  exact h E he w v (toGood (t := true) hw) (toGood (t := true) hv) hs

lemma cand_false {x : Edge} (hx : x ∈ candidates true) :
    x ∈ candidates false ↔ x ≠ a := by
  rw [in_list] at hx ⊢
  simp only [allow, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.false_eq_true,
    false_or, a] at hx ⊢
  tauto

lemma dropped_iff {x y : Edge} (hx : x ∈ candidates true) (hy : y ∈ candidates true) :
    dropped x y = true ↔ ({pairSet x,pairSet y} : Family) ∈ lost := by
  have cx := (one hx).1
  have cy := (one hy).1
  have hne : x ≠ y ↔ pairSet x ≠ pairSet y :=
    ⟨fun hn he => hn (edge_inj (basic hx) (basic hy) he), fun hn he => hn (he ▸ rfl)⟩
  rw [lost_iff]
  simp only [dropped, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hn,ht⟩,h⟩
    have hp := hne.mp hn
    refine ⟨mem_powersetCard.mpr ⟨insert_subset cx (singleton_subset_iff.mpr cy),card_pair hp⟩,sufficient hx hy hp ht,?_⟩
    intro hw
    have u := (one_iff (basic hx)).mpr (must_one cx cy hp hw)
    have v := (one_iff (basic hy)).mpr (must_one cy cx hp.symm (by rwa [pair_comm]))
    have hi := necessary u v hp hw
    rcases h with (h|h)|h
    · exact (cand_false hx).mp u h
    · exact (cand_false hy).mp v h
    · simp [hi] at h
  · rintro ⟨hm,hw,hg⟩
    have hp : pairSet x ≠ pairSet y := by
      intro he
      have := (mem_powersetCard.mp hm).2
      simp [he] at this
    refine ⟨⟨hne.mpr hp,necessary hx hy hp hw⟩,?_⟩
    by_cases u : x = a
    · exact .inl (.inl u)
    by_cases v : y = a
    · exact .inl (.inr v)
    right
    exact Bool.eq_false_iff.mpr fun ht => hg (sufficient ((cand_false hx).mpr u)
      ((cand_false hy).mpr v) hp ht)

lemma chooseOther {X : Cut} {H : Family} (h : H ∈ star X) :
    ∃ Y, X ≠ Y ∧ H = {X,Y} := by
  obtain ⟨hh,hx⟩ := mem_filter.mp h
  obtain ⟨U,V,hn,rfl⟩ := card_eq_two.mp (large hh)
  rcases mem_insert.mp hx with rfl | hh
  · exact ⟨V,hn,rfl⟩
  · rw [mem_singleton.mp hh]
    exact ⟨U,hn.symm,pair_comm _ _⟩

lemma star_card {x : Edge} (hx : x ∈ candidates true) :
    (star (pairSet x)).card = (fastList x).length := by
  rw [fastList_eq, ← List.toFinset_card_of_nodup
    (show (partnersLost x).Nodup from (candidates_nodup true).filter _)]
  symm
  apply card_bij (fun y _ => ({pairSet x,pairSet y} : Family))
  · intro y hy
    obtain ⟨h1,h2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hy)
    exact mem_filter.mpr ⟨(dropped_iff hx h1).mp h2, mem_insert_self _ _⟩
  · intro y hy z hz he
    obtain ⟨hy,ht⟩ := List.mem_filter.mp (List.mem_toFinset.mp hy)
    have hz := (List.mem_filter.mp (List.mem_toFinset.mp hz)).1
    have hn : pairSet y ≠ pairSet x := by
      intro h
      have := large ((dropped_iff hx hy).mp ht)
      simp [h] at this
    have hm : pairSet y ∈ ({pairSet x,pairSet z} : Family) := by rw [← he]; simp
    exact edge_inj (basic hy) (basic hz) (by simpa [hn] using hm)
  · intro H h
    obtain ⟨Y,hn,rfl⟩ := chooseOther h
    have hh := (mem_filter.mp h).1
    obtain ⟨hm,hw,_⟩ := lost_iff.mp hh
    have cy : Y ∈ cutsS := (mem_powersetCard.mp hm).1 (by simp)
    obtain ⟨y,hy,rfl⟩ := from_cut (must_one cy (one hx).1 hn.symm (by rwa [pair_comm]))
    exact ⟨y,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hy,(dropped_iff hx hy).mpr hh⟩),rfl⟩

end
end OM01
