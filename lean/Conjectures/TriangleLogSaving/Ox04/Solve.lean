import Conjectures.TriangleLogSaving.Ox04.Need
import Conjectures.TriangleLogSaving.Ox04.Old

namespace OX4
open F Finset F.Entry
open scoped Classical
noncomputable section

private def retained (q : State) := (I \ L).filter fun i => ∀ j ∈ ids q, i ∉ denied j

set_option maxRecDepth 32768 in
set_option maxHeartbeats 80000000 in
private lemma tables :
    sharedIx ⊆ I \ L ∧ sharedIx.card = 106 ∧ possibleIx.card = 116 ∧
    28 ∈ sharedIx ∧ 29 ∈ sharedIx ∧
    (∀ i ∈ sharedIx, ∀ j ∈ allIds, i ∉ denied j) ∧
    (∀ i ∈ I \ L, i ∉ possibleIx → ∃ k ∈ keys, ∀ j ∈ pool k, i ∈ denied j) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
private lemma counts :
    (∀ n ∈ Icc 106 116, ∃ t ∈ examples, t.1 = n) ∧
    (∀ t ∈ examples, t.2 ∈ stocks ∧ (retained t.2).card = t.1) := by
  simp only [stocks,mem_product,mem_filter]
  decide +kernel

private lemma imageN {X : Finset ℕ} (h : X ⊆ I \ L) :
    (X.image r).card = X.card :=
  card_image_of_injOn fun _ ha _ hb e =>
    Petal.inj_r (mem_sdiff.mp (h ha)).1 (mem_sdiff.mp (h hb)).1 e

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private lemma repr {H : Cuts} {q : State} (hh : H ∈ family)
    (eq : H \ act H = dry q) (hq : q ∈ stocks) : need H = (retained q).image r := by
  ext C
  constructor
  · intro hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp hc).1
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,(need_iff hh eq hq hi).mp hc⟩,rfl⟩
  · intro hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    exact (need_iff hh eq hq (mem_filter.mp hi).1).mpr (mem_filter.mp hi).2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private lemma exampleN {n : ℕ} (hn : n ∈ Icc 106 116) :
    ∃ H ∈ family, (need H).card = n := by
  obtain ⟨t,ht,h⟩ := counts.1 n hn
  obtain ⟨hq,card⟩ := counts.2 t ht
  obtain ⟨hh,_,eq⟩ := lower (k := 2) (by decide) hq
  refine ⟨_,hh,?_⟩
  rw [repr hh eq hq,imageN (show retained t.2 ⊆ I \ L from filter_subset _ _),card,h]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private lemma bounds {H : Cuts} (hh : H ∈ family) :
    sharedIx.image r ⊆ need H ∧ (need H).card ≤ 116 := by
  obtain ⟨_,_,q,hq,_,eq⟩ := upper hh
  obtain ⟨hs,_,hc,_,_,yes,no⟩ := tables
  rw [repr hh eq hq]
  constructor
  · apply image_mono
    intro i hi
    exact mem_filter.mpr ⟨hs hi,fun j hj => yes i hi j (ids_sub hq hj)⟩
  · rw [imageN (show retained q ⊆ I \ L from filter_subset _ _),← hc]
    apply card_le_card
    intro i hi
    obtain ⟨h,good⟩ := mem_filter.mp hi
    by_contra hn
    obtain ⟨k,hk,hdeny⟩ := no i h hn
    have hp : pick q k ∈ ids q := by
      rw [ids_eq]
      exact mem_image_of_mem _ (List.mem_toFinset.mpr hk)
    exact good _ hp (hdeny _ (pickPool hq hk))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
lemma result : shared.card = 106 ∧ (shared ∩ oldfrag).card = 102 ∧ r 28 ∈ shared ∧
    r 29 ∈ shared ∧ (family.image fun H => (need H).card) = Icc 106 116 := by
  obtain ⟨hi,sz,_,m28,m29,_,_⟩ := tables
  have main : (sharedIx.image r).card = 106 := (imageN hi).trans sz
  have sub : sharedIx.image r ⊆ shared := by
    intro U hu
    exact mem_filter.mpr ⟨image_mono r hi hu,fun H hh => (bounds hh).1 hu⟩
  have eq : shared = sharedIx.image r := by
    obtain ⟨H,hh,hc⟩ := exampleN (n := 106) (by decide)
    have s : shared ⊆ need H := fun _ h => (mem_filter.mp h).2 H hh
    exact (eq_of_subset_of_card_le sub ((card_le_card s).trans (hc.trans main.symm).le)).symm
  rw [eq]
  refine ⟨main,old_count,mem_image_of_mem _ m28,mem_image_of_mem _ m29,?_⟩
  ext n
  constructor
  · intro hn
    obtain ⟨H,hh,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨main.symm.le.trans (card_le_card (bounds hh).1),(bounds hh).2⟩
  · exact fun hn => mem_image.mpr (exampleN hn)

end
end OX4
