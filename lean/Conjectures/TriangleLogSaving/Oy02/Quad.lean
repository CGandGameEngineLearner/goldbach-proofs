import Conjectures.TriangleLogSaving.Oy02.QuadLower

namespace F.OX
open Finset EdgeBound
open scoped Classical


namespace Quad

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
def selected : List ℕ := [4690,2672,1848,849,2294,3090,4221,4117]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
def nodes : List ℕ :=
  ((List.range 175).filter fun i => decide (i ∉ L)).map code ++
    ((List.range 2).map (word 7) ++ selected.map shortCode)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem represent : ∀ C ∈ B ∪ deck 7 1848 2294 3090 4221, ∃ x ∈ nodes, paint x = C := by
  intro C hC
  rcases mem_union.mp hC with hb | hi
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    obtain ⟨hd, hl⟩ := mem_sdiff.mp hi
    exact ⟨code i, List.mem_append.mpr (Or.inl (List.mem_map.mpr
      ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hd), decide_eq_true hl⟩, rfl⟩)), rfl⟩
  rcases mem_union.mp hi with hc | hp
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp hc
    exact ⟨word 7 j, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr
      ⟨j, List.mem_range.mpr (mem_range.mp hj), rfl⟩)))), rfl⟩
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
  have hmem : j ∈ selected := by simpa [selected, passive] using hj
  exact ⟨shortCode j, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_map.mpr
    ⟨j, hmem, rfl⟩)))), paint_shortCode j⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem upper : (blocks nodes).toFinset.card ≤ 24 := by
  decide +kernel

/- The positive-weight obstruction of Os04.Enough, applied to this deck. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem enclosed : quads (B ∪ deck 7 1848 2294 3090 4221) ⊆
    (blocks nodes).toFinset.image (fun U => U.image paint) := by
  intro S hs
  obtain ⟨hS,m,pos,hz⟩ := mem_filter.mp hs
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
  obtain ⟨X,hX⟩ := card_pos.mp (show 0 < S.card by omega)
  have he : (S.erase X).card = 3 := by rw [card_erase_of_mem hX,hcard]
  obtain ⟨Y,Z,W,hyz,hyw,hzw,hrest⟩ := card_eq_three.mp he
  have hY : Y ∈ S.erase X := by rw [hrest]; simp
  have hZ : Z ∈ S.erase X := by rw [hrest]; simp
  have hW : W ∈ S.erase X := by rw [hrest]; simp
  obtain ⟨a,ha,rfl⟩ := represent _ (hsub hX)
  obtain ⟨b,hb,rfl⟩ := represent _ (hsub (mem_erase.mp hY).2)
  obtain ⟨c,hc,rfl⟩ := represent _ (hsub (mem_erase.mp hZ).2)
  obtain ⟨d,hd,rfl⟩ := represent _ (hsub (mem_erase.mp hW).2)
  have za := hz _ hX
  have zb := hz _ (mem_erase.mp hY).2
  have zc := hz _ (mem_erase.mp hZ).2
  have zd := hz _ (mem_erase.mp hW).2

  have hd0 := present ha hb hc hd (adj_ok pos za zb (mem_erase.mp hY).1.symm)
    (adj_ok pos za zc (mem_erase.mp hZ).1.symm)
    (adj_ok pos za zd (mem_erase.mp hW).1.symm)
    (adj_ok pos zb zc hyz) (adj_ok pos zb zd hyw)
    (adj_ok pos zc zd hzw)
  refine mem_image.mpr ⟨{a,b,c,d},List.mem_toFinset.mpr hd0,?_⟩
  rw [image_insert,image_insert,image_insert,image_singleton,← hrest,insert_erase hX]

end Quad

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
theorem quadExample : (quads (B ∪ deck 7 1848 2294 3090 4221)).card = 24 := by
  apply le_antisymm
  · exact (card_le_card Quad.enclosed).trans (card_image_le.trans Quad.upper)
  · exact quadBound (Or.inl rfl) (by decide)

end F.OX
