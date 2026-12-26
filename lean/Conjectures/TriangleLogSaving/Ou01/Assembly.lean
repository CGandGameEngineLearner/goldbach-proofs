import Conjectures.TriangleLogSaving.Ou01.Geometry
import Conjectures.TriangleLogSaving.Ou01.Support

namespace PairErasure
open Finset


def family := fam.image row

set_option maxRecDepth 8192 in
theorem family_in : family ⊆ M := image_mono row fam_sub

set_option maxRecDepth 8192 in
theorem count : family.card = 106 :=
  (card_image_of_injOn (show Set.InjOn row (fam : Set ℕ) from
    fun _ hi _ hj => inj (fam_sub hi) (fam_sub hj))).trans fam_count

set_option maxRecDepth 8192 in
theorem mem_family {i : ℕ} (hi : i ∈ I) : row i ∈ family ↔ i ∈ fam := by
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := mem_image.mp h
    exact inj (fam_sub hj) hi e ▸ hj
  · exact fun h => mem_image_of_mem _ h

set_option maxRecDepth 8192 in
theorem criterion {C E : Finset ℕ} (hc : C ∈ M) (he : E ∈ M) (hne : C ≠ E) :
    ¬ Full (M \ {C,E}) ↔ C ∈ family ∧ E ∈ family := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  have ne : i ≠ j := fun h => hne (congrArg row h)
  rw [mem_family hi,mem_family hj]
  constructor
  · intro h
    constructor
    · by_contra no
      exact h (good hi hj ne no)
    · by_contra no
      rw [pair_comm] at h
      exact h (good hj hi ne.symm no)
  · exact fun h => bad h.1 h.2 ne

open scoped Classical in
set_option maxRecDepth 8192 in
theorem flip_eq : M.filter Flip = family := by
  ext C
  rw [mem_filter]
  constructor
  · rintro ⟨hc,h⟩
    obtain ⟨E,he,hf⟩ := (flip_iff hc (single C hc)).mp h
    obtain ⟨ne,em⟩ := mem_erase.mp he
    exact ((criterion hc em ne.symm).mp hf).1
  · intro hc
    obtain ⟨E,he,ne⟩ := exists_mem_ne (show 1 < family.card by rw [count]; decide) C
    have cm := family_in hc
    have em := family_in he
    exact ⟨cm,(flip_iff cm (single C cm)).mpr
      ⟨E,mem_erase.mpr ⟨ne,em⟩,(criterion cm em ne.symm).mpr ⟨hc,he⟩⟩⟩

open scoped Classical in
set_option maxRecDepth 8192 in
theorem fail_eq : ((M.powersetCard 2).filter fun F => ¬Full (M \ F)) =
    family.powersetCard 2 := by
  ext F
  rw [mem_filter,mem_powersetCard,mem_powersetCard]
  constructor
  · rintro ⟨⟨hs,hc⟩,hf⟩
    refine ⟨?_,hc⟩
    obtain ⟨C,E,ne,rfl⟩ := card_eq_two.mp hc
    have h := (criterion (hs (mem_insert_self _ _)) (hs (mem_insert_of_mem
        (mem_singleton_self E))) ne).mp hf
    intro U hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact h.1
    · exact h.2
  · rintro ⟨hs,hc⟩
    refine ⟨⟨Subset.trans hs family_in,hc⟩,?_⟩
    obtain ⟨C,E,ne,rfl⟩ := card_eq_two.mp hc
    have c := hs (mem_insert_self _ _)
    have e := hs (mem_insert_of_mem (mem_singleton_self E))
    exact (criterion (family_in c) (family_in e) ne).mpr ⟨c,e⟩

end PairErasure
