import Conjectures.TriangleLogSaving.Pa04.DataOld

namespace PA4
open PairErasure Finset OV2 OV03
open scoped Classical
noncomputable section

-- The OV01 two- and three-row classification is indexed here by the
-- explicit lists of OV03. We need both directions before taking spans.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
private lemma support_check :
    oldPoints ⊆ I ∧ ∀ s ∈ olds, ∀ i ∈ s, i ∈ oldPoints := by decide +kernel

set_option maxRecDepth 8192 in
private lemma old_image {s : Finset ℕ} (hs : s ∈ olds) {i : ℕ} (hi : i ∈ I) :
    row i ∈ s.image row ↔ i ∈ s := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    have hji := inj (support_check.1 (support_check.2 s hs j hj)) hi he
    exact hji ▸ hj
  exact fun h => mem_image_of_mem row h

set_option maxRecDepth 8192 in
private lemma represented {F : Rows} (ex : OV01.Exact F) :
    ∃ s ∈ olds, F = s.image row := by
  have hsub : F ⊆ M ∧ (F.card = 2 ∨ F.card = 3) := by
    obtain ⟨x,y,hx,hy,hn,hs,hf⟩ := ex
    exact ⟨fun C hc => ((hf C).mp hc).1,OV01.bound hx hy hn hs hf⟩
  rcases hsub.2 with c | c
  · obtain ⟨i,hi,j,hj,ij,rfl⟩ := OV01.split2 hsub.1 c
    have h := mem_p.mpr (OV01.only2 hi hj ij ex)
    refine ⟨pair (i,j),List.mem_append.mpr (.inl (List.mem_map_of_mem h)),?_⟩
    simp only [pair,image_insert,image_singleton]
  · obtain ⟨i,hi,j,hj,k,hk,ij,jk,rfl⟩ := OV01.split3 hsub.1 c
    have h := mem_t.mpr (OV01.only3 hi hj hk ij jk ex)
    refine ⟨triple (i,j,k),List.mem_append.mpr (.inr (List.mem_map_of_mem h)),?_⟩
    simp only [triple,image_insert,image_singleton]

set_option maxRecDepth 8192 in
private lemma realized {s : Finset ℕ} (hs : s ∈ olds) : OV01.Exact (s.image row) := by
  rcases List.mem_append.mp hs with hp | ht
  · obtain ⟨⟨i,j⟩,hm,rfl⟩ := List.mem_map.mp hp
    simp only [pair,image_insert,image_singleton]
    exact (OV01.gives2 (mem_p.mp hm)).2.2
  · obtain ⟨⟨i,j,k⟩,hm,rfl⟩ := List.mem_map.mp ht
    simp only [triple,image_insert,image_singleton]
    have hh := mem_t.mp hm
    exact (OV01.gives3 hh (OV01.count3.2 _ hh)).2.2

theorem old_has (s : Finset ℕ) (hs : s ∈ olds) : has (space M) s := by
  obtain ⟨x,y,hx,hy,_,he,hf⟩ := realized hs
  refine ⟨dv x y,Submodule.subset_span ⟨x,y,hx,hy,he,fun _ => rfl⟩,?_⟩
  intro i hi
  rw [ev,read_dv,ne_eq,sub_eq_zero,← old_image hs hi,hf]
  exact (and_iff_right (show row i ∈ M from mem_image_of_mem _ hi)).symm

set_option maxRecDepth 8192 in
theorem old_zero {d : W} (hd : d ∈ space M) {i : ℕ} (hi : i ∈ I)
    (ho : i ∉ oldPoints) : ev i d = 0 := by
  have incl : space M ≤ LinearMap.ker (ev i) := by
    apply Submodule.span_le.mpr
    rintro w ⟨x,y,hx,hy,hs,hw⟩
    apply LinearMap.mem_ker.mpr
    rw [show w = dv x y from funext hw,ev,read_dv,sub_eq_zero]
    by_contra hn
    have ne : ¬ ∀ a ∈ D, x a = y a := by
      intro he
      apply hn
      unfold obs
      exact sum_congr rfl fun a ha => by rw [he a ha]
    have ex : OV01.Exact (diff M x y) := ⟨x,y,hx,hy,ne,hs,fun _ => mem_filter⟩
    obtain ⟨s,hmem,heq⟩ := represented ex
    have hri : row i ∈ diff M x y := mem_filter.mpr ⟨mem_image_of_mem _ hi,hn⟩
    rw [heq,old_image hmem hi] at hri
    exact ho (support_check.2 s hmem i hri)
  exact LinearMap.mem_ker.mp (incl hd)

end
end PA4
