import Conjectures.TriangleLogSaving.Pa04.ModesRaw

/- Index form of the split in OV03/Result by wcwishson (Apache-2.0).
   https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/TriangleLogSaving/Ov03/Result.lean
   Keeping the extra-row condition distinguishes the old triples from
   pairs indexed only by their two old rows. -/
namespace PA4
open PairErasure Finset OV2 OV03
open scoped Classical

namespace ModeAux

structure Links (C : Finset ℕ) (s : Finset ℕ) (F : Rows) : Prop where
  pick : ∃ i ∈ I, i ∈ s
  rows : ∀ i ∈ I, row i ∈ F ↔ i ∈ s
  extra : C ∉ F ↔ s ∈ cores

private lemma on_indices {s : Finset ℕ} (h : s ⊆ I) {i : ℕ} (hi : i ∈ I) :
    row i ∈ s.image row ↔ i ∈ s := by
  constructor
  · intro hrow
    obtain ⟨j,hj,e⟩ := mem_image.mp hrow
    exact inj (h hj) hi e ▸ hj
  · exact mem_image_of_mem _

set_option maxRecDepth 12000 in
private lemma three_info {i j k : ℕ} (ht : (i,j,k) ∈ shared) :
    i ∈ I ∧ j ∈ I ∧ k ∈ I ∧ ({i,j,k} : Finset ℕ).card = 3 := by
  obtain ⟨hi,hj,hk,ij,jk,_⟩ := OV01.mem3.mp (mem_t.mp (List.mem_filter.mp ht).1)
  exact ⟨hi,hj,hk,card_eq_three.mpr ⟨i,j,k,ij.ne,(lt_trans ij jk).ne,jk.ne,rfl⟩⟩

private lemma core_card {s : Finset ℕ} (hs : s ∈ cores) : s.card = 3 := by
  obtain ⟨⟨i,j,k⟩,ht,rfl⟩ := List.mem_map.mp hs
  exact (three_info ht).2.2.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private lemma old_link {C : Finset ℕ} (hc : C ∈ OU02.fixes) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ shared) :
    OV01.three t ∈ modes C ∧ Links C (triple t) (OV01.three t) := by
  have hu : OV01.three t ∈ common := mem_image_of_mem _ (List.mem_toFinset.mpr ht)
  obtain ⟨hf,sub⟩ := (old_modes detected hc).mpr hu
  obtain ⟨i,j,k⟩ := t
  obtain ⟨hi,hj,hk,_⟩ := three_info ht
  refine ⟨hf,⟨i,hi,mem_insert_self _ _⟩,?_,
    iff_of_true (fun h => fix_out hc (sub h)) (List.mem_map.mpr ⟨(i,j,k),ht,rfl⟩)⟩
  intro a ha
  have ss : ({i,j,k} : Finset ℕ) ⊆ I := by
    rw [insert_subset_iff,insert_subset_iff,singleton_subset_iff]
    exact ⟨hi,hj,hk⟩
  simpa only [OV01.three,triple,image_insert,image_singleton] using on_indices ss ha

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private lemma new_link {b : ℕ} (hb : b ∈ range 42) {p : ℕ × ℕ}
    (hp : p ∈ fresh (OU02.winner b)) :
    insert (OU02.winner b) (OV01.two p) ∈ modes (OU02.winner b) ∧
      Links (OU02.winner b) (pair p) (insert (OU02.winner b) (OV01.two p)) := by
  have hc := fix_mem hb
  have h : insert (OU02.winner b) (OV01.two p) ∈ additions (OU02.winner b) :=
    mem_image_of_mem (fun q => insert (OU02.winner b) (OV01.two q)) (List.mem_toFinset.mpr hp)
  have hf := ((new_modes hc (inspected_all hb).2).mpr h).1
  obtain ⟨i,j⟩ := p
  obtain ⟨fi,fj,lt,_⟩ := OV01.mem2.mp (mem_p.mp (List.mem_filter.mp hp).1)
  have hi := fam_sub fi
  have hj := fam_sub fj
  refine ⟨hf,⟨i,hi,mem_insert_self _ _⟩,?_,iff_of_false
    (fun h => h (mem_insert_self _ _)) ?_⟩
  · intro a ha
    have ne : row a ≠ OU02.winner b := fun e => fix_out hc (e ▸ mem_image_of_mem row ha)
    rw [mem_insert,or_iff_right ne]
    have ss : ({i,j} : Finset ℕ) ⊆ I := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨hi,hj⟩
    simpa only [OV01.two,pair,image_insert,image_singleton] using on_indices ss ha
  · intro mem
    have n : ({i,j} : Finset ℕ).card = 3 := core_card mem
    rw [card_pair lt.ne] at n
    contradiction

set_option maxRecDepth 12000 in
lemma part_mode {b : ℕ} (hb : b ∈ range 42) {s : Finset ℕ} (hs : s ∈ parts b) :
    ∃ F ∈ modes (OU02.winner b), Links (OU02.winner b) s F := by
  rcases List.mem_append.mp hs with h | h
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact ⟨_,old_link (fix_mem hb) ht⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact ⟨_,new_link hb hp⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
lemma mode_part {b : ℕ} (hb : b ∈ range 42) {F : Rows}
    (hf : F ∈ modes (OU02.winner b)) :
    ∃ s ∈ parts b, Links (OU02.winner b) s F := by
  have hc := fix_mem hb
  by_cases h : OU02.winner b ∈ F
  · have he := (new_modes hc (inspected_all hb).2).mp ⟨hf,h⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    have hp' := List.mem_toFinset.mp hp
    exact ⟨pair p,List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p,hp',rfl⟩)),
      (new_link hb hp').2⟩
  · have sub : F ⊆ M := by
      have hs := (mem_powersetCard.mp (mem_filter.mp hf).1).1
      intro U hu
      exact (mem_insert.mp (hs hu)).resolve_left (fun e => h (e ▸ hu))
    have he := (old_modes detected hc).mp ⟨hf,sub⟩
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    have ht' := List.mem_toFinset.mp ht
    exact ⟨triple t,List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨t,ht',rfl⟩)),
      (old_link hc ht').2⟩

end ModeAux
end PA4
