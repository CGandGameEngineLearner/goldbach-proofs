import Conjectures.TriangleLogSaving.Ov02.Pair
import Conjectures.TriangleLogSaving.Ov02.Geometry
import Conjectures.TriangleLogSaving.Ov02.Collision
import Conjectures.TriangleLogSaving.Ov02.Index
import Conjectures.TriangleLogSaving.Ou02.Classification
import Conjectures.TriangleLogSaving.Ou02.Upper

namespace OV2
open PairErasure Finset
open scoped Classical

noncomputable def oldflip := (M.powersetCard 2).filter (exactAt M)
noncomputable def missed (F : Finset (Finset ℕ)) :=
  OU02.fixes.filter fun C => exactAt (insert C M) F
noncomputable def hist (n : ℕ) := (oldflip.filter fun F => (missed F).card = n).card

lemma meets_comm {A B : Finset ℕ} (h : meet A B) : meet B A :=
  ⟨inter_comm A B ▸ h.1,h.2.2,h.2.1⟩

set_option maxRecDepth 12000 in
lemma flip_pair {A B : Finset ℕ} (ha : A ∈ M) (hb : B ∈ M) (ne : A ≠ B) :
    {A,B} ∈ oldflip ↔ A ∈ family ∧ B ∈ family ∧ meet A B := by
  obtain ⟨sa,ba⟩ := size_bound ha
  obtain ⟨sb,bb⟩ := size_bound hb
  obtain ⟨x,hx,xa,xb,_⟩ := exists_out (A:=A) (B:=B) (C:=∅) (by rw [card_empty]; omega)
  have sub : ({A,B} : Finset (Finset ℕ)) ⊆ M := by
    intro U hu
    rcases mem_insert.mp hu with rfl | hu
    · exact ha
    · exact mem_singleton.mp hu ▸ hb
  rw [oldflip,mem_filter,and_iff_right (mem_powersetCard.mpr ⟨sub,card_pair ne⟩),
    old_iff ha hb ne,pair_iff sa sb ne ⟨x,hx,xa,xb⟩]

theorem fix_list : OU02.fixes = OU02.winners := OU02.classify_fixes OU02.upper

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
lemma repaired {A B : Finset ℕ} (ha : A ∈ family) (hb : B ∈ family) (hne : A ≠ B)
    (hab : meet A B) {k : ℕ} (hk : k ∈ range 42) :
    OU02.winner k ∈ missed {A,B} ↔ meet A (OU02.winner k) ∧ meet B (OU02.winner k) := by
  let C := OU02.winner k
  have cm : C ∈ OU02.fixes := fix_list.symm ▸ (show C ∈ OU02.winners from mem_image_of_mem _ hk)
  have cn : C ∉ M := OU02.original ▸ OU02.winner_out hk
  have cs : C ⊆ D := OU02.winner_sub hk
  have ma := family_in ha
  have mb := family_in hb
  obtain ⟨sa,ba⟩ := size_bound ma
  obtain ⟨sb,bb⟩ := size_bound mb
  have bc : C.card ≤ 4 := sizeMasks.2 k hk
  obtain ⟨x,hx,xa,xb,xc⟩ := exists_out (A:=A) (B:=B) (C:=C) (by omega)
  have fa : A ≠ C := fun h => cn (h ▸ ma)
  have fb : B ≠ C := fun h => cn (h ▸ mb)
  have hf : Full (insert C M \ {A,B}) := by
    have d : OU02.double (insert C OU02.M₀) := (mem_filter.mp cm).2.2.2.2.2
    rw [OU02.original] at d
    apply d
    refine mem_powersetCard.mpr ⟨?_,card_pair hne⟩
    intro V hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_insert_of_mem ma
    · rw [mem_singleton.mp hv]
      exact mem_insert_of_mem mb
  change C ∈ missed {A,B} ↔ meet A C ∧ meet B C
  rw [missed,mem_filter,and_iff_right cm,repair_iff ma mb hne cn hf,and_iff_right ha,and_iff_right hb]
  constructor
  · rintro ⟨m,hm,h1,h2,h3⟩
    exact ⟨(pair_iff sa cs fa ⟨x,hx,xa,xc⟩).mp ⟨m,hm,h1,h3⟩,
      (pair_iff sb cs fb ⟨x,hx,xb,xc⟩).mp ⟨m,hm,h2,h3⟩⟩
  · rintro ⟨hac,hbc⟩
    exact triple_of_meet sa sb cs ⟨x,hx,xa,xb,xc⟩ hab hac hbc

end OV2
