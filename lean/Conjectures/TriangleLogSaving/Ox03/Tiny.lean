import Conjectures.TriangleLogSaving.Ox03.Expansion
import Conjectures.TriangleLogSaving.Ox03.Bridge
namespace OX3
open F Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma oldBoard {k : ℕ} {q : State} {i : ℕ} (hi : i ∈ I \ L) : r i ∈ board k q :=
  mem_union_left _ (mem_image_of_mem r hi)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma dryBoard {k : ℕ} {q : State} {i : ℕ} (hi : i ∈ ids q) : tile i ∈ board k q :=
  mem_union_right _ (mem_union_right _ (mem_image_of_mem tile hi))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma oldOutside {k : ℕ} {q : State} (hk : k ∈ stages) (hq : q ∈ stocks)
    {i : ℕ} (hi : i ∈ I \ L) : r i ∉ couple k ∪ dry q := by
  intro h
  have ht := (mem_filter.mp (lower hk hq).1).2.1
  exact (mem_filter.mp (ht.1 h)).2.1.2.1 (mem_image_of_mem _ hi)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma dryOutside {k : ℕ} {q : State} {i : ℕ} (hk : k ∈ stages) (hq : q ∈ stocks)
    (hi : i ∈ ids q) : tile i ∉ couple k := by
  have h := (lower hk hq).2.1
  rw [← h]
  exact fun h' => tile_inert (ids_sub (q := q) hq hi) (mem_filter.mp h').2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
lemma oldPattern {k : ℕ} {q : State} {T : Cuts} {i j : ℕ}
    (hk : k ∈ stages) (hq : q ∈ stocks)
    (hi : i ∈ I \ L) (hj : j ∈ I \ L)
    (hs : T ⊆ (couple k ∪ dry q) ∪ {r i,r j}) {d : ℕ → ℝ}
    (he : ∀ U ∈ board k q, U ∈ T ↔ lin U d ≠ 0) :
    ∀ x ∈ I \ L, lin (r x) d =
      if x = i then lin (r i) d else if x = j then lin (r j) d else 0 := by
  intro x hx
  by_cases xi : x = i
  · rw [if_pos xi,xi]
  rw [if_neg xi]
  by_cases xj : x = j
  · rw [if_pos xj,xj]
  rw [if_neg xj]
  by_contra nz
  have hm := (mem_union.mp (hs ((he _ (oldBoard hx)).mpr nz))).resolve_left (oldOutside hk hq hx)
  rcases mem_insert.mp hm with h|h
  · exact xi (Petal.inj_r (mem_sdiff.mp hx).1 (mem_sdiff.mp hi).1 h)
  · exact xj (Petal.inj_r (mem_sdiff.mp hx).1 (mem_sdiff.mp hj).1 (mem_singleton.mp h))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma pinTable :
    (∀ i ∈ ({2,127} : Finset ℕ), ∀ j ∈ ({11,146} : Finset ℕ),
      i ∈ I \ L ∧ j ∈ I \ L ∧ i ≠ j ∧ pin 4690 4117 i j ∧ (i = 127 ∨ wt 4690 i ≠ 0)) ∧
    (∀ j ∈ allIds, wt j 127 = 0) ∧
    (∀ j ∈ p23, j ≠ 4690 ∧ j ≠ 4117) ∧
    (∀ j ∈ p25, j ≠ 4690 ∧ j ≠ 4117) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 18000000 in
lemma impossibleSmall {k : ℕ} {q : State} (hk : k ∈ stages) (hq : q ∈ stocks)
    (ht : ∀ T ∈ quads (board k q), ∃ U ∈ ({r 2,r 127,tile q.2.2} : Cuts),
      ∃ V ∈ ({r 11,r 146,tile q.2.1} : Cuts), T = couple k ∪ {U,V}) :
    ¬ (modes (board k q) 4).Nonempty := by
  rintro ⟨T,hT⟩
  obtain ⟨hb,d,hd⟩ := direction hT
  obtain ⟨U,hu,V,hv,e⟩ := ht T hb
  have sub := (mem_powersetCard.mp (mem_filter.mp hb).1).1
  have t1 : q.2.1 ∈ ids q := by simp [ids]
  have t2 : q.2.2 ∈ ids q := by simp [ids]
  have side : ∃ i ∈ ({2,127} : Finset ℕ), U = r i ∨ U = tile q.2.2 := by
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with h|h|h
    · exact ⟨2,by decide,.inl h⟩
    · exact ⟨127,by decide,.inl h⟩
    · exact ⟨2,by decide,.inr h⟩
  have side' : ∃ j ∈ ({11,146} : Finset ℕ), V = r j ∨ V = tile q.2.1 := by
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with h|h|h
    · exact ⟨11,by decide,.inl h⟩
    · exact ⟨146,by decide,.inl h⟩
    · exact ⟨11,by decide,.inr h⟩
  obtain ⟨i,hi,ui⟩ := side
  obtain ⟨j,hj,vj⟩ := side'
  obtain ⟨ib,jb,ij,pin0,pin1⟩ := pinTable.1 i hi j hj
  have bound : T ⊆ (couple k ∪ dry q) ∪ {r i,r j} := by
    rw [e]
    refine union_subset (fun _ h => mem_union_left _ (mem_union_left _ h))
      (insert_subset ?_ (singleton_subset_iff.mpr ?_))
    · rcases ui with h|h
      · rw [h]; exact mem_union_right _ (mem_insert_self ..)
      · rw [h]; exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ t2))
    · rcases vj with h|h
      · rw [h]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
      · rw [h]; exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ t1))
  have pat := oldPattern hk hq ib jb bound hd
  have zero (p : ℕ) (hp : p ∈ ids q) (a : q.2.1 ≠ p) (b : q.2.2 ≠ p) :
      (wt p i : ℝ) * lin (r i) d + (wt p j : ℝ) * lin (r j) d = 0 := by
    apply (response ij (ids_sub hq hp) pat).mp
    by_contra ne
    have ht' := (hd _ (dryBoard hp)).mpr ne
    rw [e] at ht'
    have hm := (mem_union.mp ht').resolve_left (dryOutside hk hq hp)
    rcases mem_insert.mp hm with h|h
    · rcases ui with l|l
      · exact oldOutside hk hq ib (mem_union_right _ (mem_image.mpr ⟨p,hp,h.trans l⟩))
      · exact b (tile_inj (ids_sub hq t2) (ids_sub hq hp) (h.trans l).symm)
    · have f := mem_singleton.mp h
      rcases vj with l|l
      · exact oldOutside hk hq jb (mem_union_right _ (mem_image.mpr ⟨p,hp,f.trans l⟩))
      · exact a (tile_inj (ids_sub hq t1) (ids_sub hq hp) (f.trans l).symm)
  have qa := pinTable.2.2.1 _ (mem_product.mp (mem_product.mp hq).2).1
  have qb := pinTable.2.2.2 _ (mem_product.mp (mem_product.mp hq).2).2
  have h0 := zero 4690 (by simp [ids]) qa.1 qb.1
  have h1 := zero 4117 (by simp [ids]) qa.2 qb.2
  have jy := forced pin0 h0 h1
  have vm : V ∈ T := by rw [e]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
  apply (hd V (sub vm)).mp vm
  rcases vj with l|l
  · exact l.symm ▸ jy
  rw [l]
  apply (response ij (ids_sub hq t1) pat).mpr
  rw [jy,mul_zero,add_zero]
  rcases pin1 with rfl|nz
  · rw [pinTable.2.1 _ (ids_sub hq t1),Int.cast_zero,zero_mul]
  rw [jy,mul_zero,add_zero] at h0
  rw [(mul_eq_zero.mp h0).resolve_left (by exact_mod_cast nz),mul_zero]
end
end OX3
