import Conjectures.Cuts.Refute8e28fb178936150f184b229a.Tape
import Conjectures.Cuts.Refute8e28fb178936150f184b229a.Common

namespace KAO
open Finset

set_option maxRecDepth 65536 in
set_option maxHeartbeats 70000000 in
lemma uniqueIndex : Set.InjOn r (↑I : Set ℕ) := by
  apply card_image_iff.mp
  have h : (I.image (fun i => ∑ x ∈ r i, (2 : ℕ)^x)).card = I.card := by decide +kernel
  have bound : (I.image (fun i => ∑ x ∈ r i, (2 : ℕ)^x)).card ≤ (I.image r).card := by
    let f := fun s : Finset ℕ => ∑ x ∈ s, (2 : ℕ)^x
    simpa only [image_image, f, Function.comp_def] using card_image_le (f:=f) (s:=I.image r)
  exact le_antisymm card_image_le (h ▸ bound)


def base := ((range 175) \ L).image row

lemma card_all : (I.image r).card = 175 := by
  rw [card_image_iff.mpr uniqueIndex]
  exact card_range 175

lemma orig (i : ℕ) (h : i ∈ (range 175) \ L) : i ∈ I ∧ row i = r i := by
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  have le : i < 175 := mem_range.mp u
  have ii : i ∈ I := mem_range.mpr (show i < 175 by omega)
  have ht := tapeOK i ii
  refine ⟨ii,Eq.trans ?_ ht⟩
  simp only [L,mem_insert,mem_singleton,not_or] at v
  unfold a
  split_ifs <;> first | rfl | omega

lemma unchanged : base ⊆ I.image r := by
  intro U hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  have z := orig i hi
  exact mem_image.mpr ⟨i,z.1,z.2.symm⟩

end KAO
