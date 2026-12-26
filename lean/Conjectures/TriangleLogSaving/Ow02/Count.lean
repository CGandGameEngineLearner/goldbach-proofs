import Conjectures.TriangleLogSaving.Ow02.Marks

namespace OW02
open Finset OV03
open scoped Classical

lemma win_inj : Set.InjOn w (↑(range 42) : Set ℕ) := by
  apply card_image_iff.mp
  exact OU02.census.1.trans (card_range _).symm

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem tally :
    indices.card = 861 ∧
    (indices.filter fun p => ok p = true).card = 827 ∧
    (indices.filter fun p => ok p = true ∧ fails p = true).card = 3 ∧
    (indices.filter fun p => fails p = true).card = 13 := by
  decide +kernel

private lemma sols_size : sols.card = indices.card := by
  rw [sols,card_powersetCard,fix_eq,OU02.census.1,tally.1]
  decide

-- The sorted pairs of distinct winner indices exhaust all unordered repairs.
private lemma choice_image : sols = indices.image choice := by
  apply eq_of_subset_of_card_le _ (card_image_le.trans_eq sols_size.symm)
  intro H hH
  obtain ⟨hs,hn⟩ := mem_powersetCard.mp hH
  obtain ⟨C,E,ne,rfl⟩ := card_eq_two.mp hn
  rw [fix_eq] at hs
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (hs (mem_insert_self C {E}))
  obtain ⟨c,hc,rfl⟩ := mem_image.mp (hs (mem_insert_of_mem (mem_singleton_self E)))
  have hbc : b ≠ c := fun h => ne (congrArg _ h)
  rcases lt_or_gt_of_ne hbc with h|h
  · exact mem_image.mpr ⟨(b,c),mem_filter.mpr ⟨mem_product.mpr ⟨hb,hc⟩,h⟩,rfl⟩
  · refine mem_image.mpr ⟨(c,b),mem_filter.mpr ⟨mem_product.mpr ⟨hc,hb⟩,h⟩,?_⟩
    exact pair_comm _ _

private lemma choice_inj : Set.InjOn choice (↑indices : Set (ℕ × ℕ)) :=
  card_image_iff.mp ((congrArg Finset.card choice_image.symm).trans sols_size)

private lemma pass {P : Rows → Prop} [DecidablePred P]
    {Q : ℕ × ℕ → Prop} [DecidablePred Q]
    (h : ∀ p ∈ indices, P (choice p) ↔ Q p) :
    (sols.filter P).card = (indices.filter Q).card := by
  rw [choice_image,filter_image,card_image_of_injOn (choice_inj.mono
    (show (↑(indices.filter fun a => P (choice a)) : Set (ℕ × ℕ)) ⊆ ↑indices
      from fun _ ha => (mem_filter.mp ha).1))]
  exact congrArg Finset.card (filter_congr h)

theorem counts (hUnique : ∀ p ∈ indices, unique (choice p) ↔ ok p = true)
    (hSafe : ∀ p ∈ indices, ¬ safe (choice p) ↔ fails p = true) :
    both.card = 827 ∧ (both.filter fun H => ¬ safe H).card = 3 ∧
      (sols.filter fun H => ¬ safe H).card = 13 := by
  unfold both
  rw [filter_filter]
  exact ⟨(pass (P := unique) (Q := fun p => ok p = true) hUnique).trans tally.2.1,
    (pass (P := fun H => unique H ∧ ¬ safe H)
      (Q := fun p => ok p = true ∧ fails p = true)
      (fun p hp => and_congr (hUnique p hp) (hSafe p hp))).trans tally.2.2.1,
    (pass (P := fun H => ¬ safe H) (Q := fun p => fails p = true)
      hSafe).trans tally.2.2.2⟩

end OW02
