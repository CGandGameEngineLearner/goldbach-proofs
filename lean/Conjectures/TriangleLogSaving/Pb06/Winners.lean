import Conjectures.TriangleLogSaving.Pb06.Shape
import Conjectures.TriangleLogSaving.Pb06.Transfer
import Conjectures.TriangleLogSaving.Pb06.Legal
import Conjectures.TriangleLogSaving.Pb06.Unique
import Conjectures.TriangleLogSaving.Pb06.SafetyUnion
import Conjectures.TriangleLogSaving.Pb06.RankBlock
import Conjectures.TriangleLogSaving.Pb06.ClashBlock

namespace F.Cup.PB06
open Finset

open scoped Classical

set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem pool_inj : Set.InjOn normRow (↑(insert 1848 (insert 2639 masterIx)) : Set ℕ) := by
  apply card_image_iff.mp
  decide +kernel

private theorem in_pool {i : ℕ} (hi : i ∈ masterIx) :
    i ∈ insert 1848 (insert 2639 masterIx) :=
  mem_insert_of_mem (mem_insert_of_mem hi)

theorem norm_axis {i : ℕ} (hi : i ∈ insert 1848 (insert 2639 masterIx)) : Axis (normRow i) i := by
  have h : ∀ j ∈ insert 1848 (insert 2639 masterIx), j < 4777 := by decide +kernel
  refine ⟨h i hi,?_⟩
  unfold normRow
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem master_rows : masterIx.image normRow = inserted ∪ fixedThree := by
  apply eq_of_subset_of_card_le
  · intro C hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    exact masterMember i hi
  · have hm : masterIx.card = 15 := by decide +kernel
    have hj : Set.InjOn normRow (↑masterIx : Set ℕ) := pool_inj.mono fun _ h => in_pool h
    rw [card_image_of_injOn hj,hm,size15]

theorem normal_of_axis {C : Finset ℕ} {i : ℕ} (hc : C ∈ E) (hx : Axis C i) : C = normRow i := by
  have h : C.card ≤ 85 := (mem_filter.mp hc).2.1.2.2
  unfold normRow
  rcases hx.2 with rfl | rfl
  · rw [ite_eq_left h]
  have hs : paint (extra i) ⊆ D := filter_subset _ _
  have hc' : D.card = 171 := card_range _
  rw [card_sdiff_of_subset hs] at h
  rw [ite_eq_right (show ¬ (paint (extra i)).card ≤ 85 by omega)]

variable {H : Finset (Finset ℕ)} {z : Finset ℕ → ℕ}

theorem normalized (he : H ⊆ E) (hz : Encodes H z) :
    (H.image z).image normRow = H := by
  ext C
  constructor
  · intro hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hi
    rw [← normal_of_axis (he hu) (hz.2 U hu)]
    exact hu
  · intro hc
    exact mem_image.mpr ⟨z C,mem_image_of_mem _ hc,(normal_of_axis (he hc) (hz.2 C hc)).symm⟩

theorem difference_card (he : H ⊆ E) (hz : Encodes H z) :
    (masterIx \ H.image z).card = ((inserted ∪ fixedThree) \ H).card := by
  have inj : Set.InjOn normRow (↑(masterIx \ H.image z) : Set ℕ) :=
    pool_inj.mono fun _ h => in_pool (mem_sdiff.mp h).1
  rw [← card_image_of_injOn inj,← master_rows]
  apply congrArg Finset.card
  ext C
  constructor
  · intro hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ hm,fun hc => hn ?_⟩
    exact mem_image.mpr ⟨_,hc,axis_index hm (norm_axis (in_pool hm)) (hz.2 _ hc)⟩
  · intro hc
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    refine mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hi,fun h => hn ?_⟩,rfl⟩
    rw [← normalized he hz]
    exact mem_image_of_mem _ h

open scoped Classical

theorem free_dec {A G : Finset (Finset ℕ)} (hs : A ⊆ G) (hf : free G) : free A := by
  apply subset_empty.mp
  intro Q hQ
  obtain ⟨hp,hm⟩ := mem_filter.mp hQ
  obtain ⟨hu,hc⟩ := mem_powersetCard.mp hp
  have h : Q ∈ quads G := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Subset.trans hu hs,hc⟩,hm⟩
  rw [show quads G = ∅ from hf] at h
  exact h

theorem enc_pool {S : Finset ℕ} (hi : S ⊆ insert 1848 (insert 2639 masterIx)) :
    ∃ z, Encodes (S.image normRow) z ∧ (S.image normRow).image z = S :=
  encode_image (pool_inj.mono hi) (fun _ h => norm_axis (hi h))

theorem goodTrial {S : Finset ℕ} {k : ℕ} (hs : S.image normRow ∈ nearSet)
    (hm : misses S = {k}) (hi : S ⊆ insert 1848 (insert 2639 masterIx)) :
    gapsOf (B ∪ S.image normRow) = {probe k} := by
  obtain ⟨z,hz,he⟩ := enc_pool hi
  have h := (mem_powersetCard.mp (mem_filter.mp hs).1).1
  rw [gaps_eq_image h hz,he,hm,image_singleton]

theorem realize {S : Finset ℕ} {k : ℕ} (hi : S ⊆ insert 1848 (insert 2639 masterIx))
    (hs : S.card = 14) (hd : (masterIx \ S).card = 2)
    (hf : free (B ∪ S.image normRow) ∧ safe pos (B ∪ S.image normRow))
    (hm : misses S = {k}) : S.image normRow ∈ nearSet := by
  have he : S.image normRow ⊆ E := by
    intro C hc
    obtain ⟨i,hj,rfl⟩ := mem_image.mp hc
    obtain ⟨hsmall,hok⟩ := legal i (hi hj)
    refine mem_filter.mpr ⟨mem_powerset.mpr hsmall.1,hsmall,hok,free_dec ?_ hf.1⟩
    exact insert_subset (mem_union_right _ (mem_image_of_mem normRow hj)) subset_union_left
  obtain ⟨z,hz,heq⟩ := enc_pool hi
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨he,?_⟩,?_,hf.1,hf.2,?_⟩
  · rw [← card_image_of_injOn hz.1,heq,hs]
  · rw [← difference_card he hz,heq,hd]
  · rw [gaps_card he hz,heq,hm,card_singleton]

theorem upper {H : Finset (Finset ℕ)} (h : H ∈ nearSet) :
    ∃ S : Finset ℕ, H = S.image normRow ∧ Wins S := by
  obtain ⟨hp,hd,hf,hs,hg⟩ := mem_filter.mp h
  obtain ⟨he,hc⟩ := mem_powersetCard.mp hp
  obtain ⟨z,hz⟩ := encode_of_subset he
  refine ⟨H.image z,(normalized he hz).symm,?_⟩
  apply force_winner ((card_image_of_injOn hz.1).trans hc) ((difference_card he hz).trans hd)
    (fun _ h => (inside hz h).1) ((gaps_card he hz).symm.trans hg)
  · exact fun _ hj _ ha hu => tail_not_safe hz hj ha hu hs
  · exact fun hu => trial_not_safe hz hu hs
  · exact fun h2 _ ha hl hu => clash_block hz hf h2 ha hl hu

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem near_iff (H : Finset (Finset ℕ)) :
    H ∈ nearSet ↔ H = (trial 1856 2297 1848).image normRow ∨
    H = (trial 3090 4 2639).image normRow ∨ H = (trial 3090 2 2639).image normRow ∨
    H = (trial 3090 8 2639).image normRow := by
  constructor
  · intro h
    obtain ⟨S,rfl,hS⟩ := upper h
    rcases hS with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  · rintro (rfl|rfl|rfl|rfl)
    · exact realize (by decide +kernel) (by decide +kernel) (by decide +kernel) success0 misses_1856_2297
    · exact realize (by decide +kernel) (by decide +kernel) (by decide +kernel) success1 misses_3090_4
    · exact realize (by decide +kernel) (by decide +kernel) (by decide +kernel) success2 misses_3090_2
    · exact realize (by decide +kernel) (by decide +kernel) (by decide +kernel) success3 misses_3090_8

end F.Cup.PB06
