import Conjectures.TriangleLogSaving.Ox03.Tiny
import Conjectures.TriangleLogSaving.Ox03.ModeCount
import Conjectures.TriangleLogSaving.Ox03.Quads
namespace OX3
open F Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
private lemma common :
    sharedIx ⊆ I \ L ∧ ∀ p ∈ allIds, ∀ i ∈ sharedIx, wt p i = 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 50000000 in
private lemma responseTable :
    (∀ t ∈ edges, t.1 ∈ I \ L ∧ t.2 ∈ I \ L ∧ t.1 ≠ t.2 ∧
      (pin 4690 1848 t.1 t.2 ∨ t = (152,109) ∨
        ((t = (12,5) ∨ t = (12,0)) ∧ pin 4690 4478 t.1 t.2))) ∧
    (∀ p ∈ allIds, wt p 152 = wt p 109 ∧
      (p ≠ 3419 → p ≠ 4478 → wt p 12 = wt p 5 ∧ wt p 12 = wt p 0)) ∧
    ({(152,109),(12,5),(12,0)} : Finset (ℕ × ℕ)) ⊆ edges := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private lemma enough {k : ℕ} {q : State} {i j : ℕ}
    (hk : k ∈ stages) (hq : q ∈ stocks) (hi : i ∈ I \ L) (hj : j ∈ I \ L)
    (ht : block k i j ∈ quads (board k q)) (eq : ∀ p ∈ ids q, wt p i = wt p j) :
    block k i j ∈ modes (board k q) 4 := by
  have ij : i ≠ j := by
    intro e
    subst j
    have c := (mem_powersetCard.mp (mem_filter.mp ht).1).2
    rw [block,pair_eq_singleton,union_singleton] at c
    have a := (sample_checked k (List.mem_range.mpr (stage_lt hk))).2.1
    have b := card_insert_le (r i) (couple k)
    omega
  apply realize hk hq hi hj ij ht 1 (-1) (by norm_num) (by norm_num)
  intro d hd U hu
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  apply (response ij (ids_sub hq hp) hd).mpr
  rw [eq p hp]
  ring

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
private lemma necessary {q : State} (hq : q ∈ stocks) (hs : tenShape q)
    {i j : ℕ} (ht : (i,j) ∈ edges) (hm : block 4 i j ∈ modes (board 4 q) 4) :
    (i,j) ∈ casesFor q := by
  have hk : 4 ∈ stages := by decide
  obtain ⟨ib,jb,ij,test⟩ := responseTable.1 (i,j) ht
  change i ∈ I \ L at ib
  change j ∈ I \ L at jb
  change i ≠ j at ij
  obtain ⟨_,d,hd⟩ := direction hm
  have sub : block 4 i j ⊆ (couple 4 ∪ dry q) ∪ {r i,r j} :=
    union_subset_union (fun _ hx => mem_union_left _ hx) (Subset.refl _)
  have pat := oldPattern hk hq ib jb sub hd
  have nz := (hd _ (oldBoard jb)).mp
    (show r j ∈ block 4 i j from mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))
  have zero (p : ℕ) (hp : p ∈ ids q) :
      (wt p i : ℝ) * lin (r i) d + (wt p j : ℝ) * lin (r j) d = 0 := by
    apply (response ij (ids_sub hq hp) pat).mp
    by_contra h
    have t := (hd _ (dryBoard hp)).mpr h
    have mem := (mem_union.mp t).resolve_left (dryOutside hk hq hp)
    have out := (tile_ready p (ids_sub hq hp)).1.2.1
    rcases mem_insert.mp mem with e|e
    · rw [e] at out; exact out (mem_image_of_mem _ ib)
    · rw [mem_singleton.mp e] at out; exact out (mem_image_of_mem _ jb)
  have h0 := zero 4690 (by simp [ids])
  rcases test with p|e|⟨e,p⟩
  · have h1 := zero 1848 (by simp [ids,hs.1])
    exact (nz (forced p h0 h1)).elim
  · rw [e,casesFor]; split <;> simp
  · by_cases h : unitShape q
    · have hh : q.2.1 = 4478 := h
      have h1 := zero 4478 (by simp [ids,hh])
      exact (nz (forced p h0 h1)).elim
    · rw [casesFor,if_neg h]
      exact mem_insert_of_mem (mem_insert.mpr (e.imp_right mem_singleton.mpr))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
private lemma permitted {q : State} (hq : q ∈ stocks) (hs : tenShape q)
    {i j : ℕ} (h : (i,j) ∈ casesFor q) : block 4 i j ∈ modes (board 4 q) 4 := by
  have hx : (i,j) = (152,109) ∨ (¬unitShape q ∧ ((i,j) = (12,5) ∨ (i,j) = (12,0))) := by
    unfold casesFor at h
    split at h
    · exact .inl (mem_singleton.mp h)
    next n =>
      simp only [mem_insert,mem_singleton] at h
      exact h.imp_right fun e => ⟨n,e⟩
  have he : (i,j) ∈ edges := by
    apply responseTable.2.2
    simp only [mem_insert,mem_singleton]
    exact hx.imp_right And.right
  obtain ⟨hi,hj,_,_⟩ := responseTable.1 _ he
  have ht : block 4 i j ∈ quads (board 4 q) := by
    rw [ten_eq hq hs]
    have fromPair (s : Finset (ℕ × ℕ)) (f : ℕ → ℕ → Cuts) (u v : ℕ) (hu : (u,v) ∈ s) :
        f u v ∈ s.image (fun t => f t.1 t.2) :=
      mem_image.mpr ⟨(u,v),hu,rfl⟩
    exact fromPair edges (block 4) i j he
  refine enough (k := 4) (q := q) (i := i) (j := j) (by decide) hq hi hj ht ?_
  intro p hp
  have ht' := responseTable.2.1 p (ids_sub hq hp)
  rcases hx with e|⟨n,e⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ht'.1
  have m : q.2.1 ≠ 4478 := n
  have c22 : q.1.2 ∈ p22 := (mem_product.mp (mem_filter.mp (mem_product.mp hq).1).1).2
  have c25 : q.2.2 ∈ p25 := (mem_product.mp (mem_product.mp hq).2).2
  have limits : (∀ x ∈ p22, x ≠ 3419 ∧ x ≠ 4478) ∧ (∀ x ∈ p25, x ≠ 3419 ∧ x ≠ 4478) := by
    decide +kernel
  have none : p ≠ 3419 ∧ p ≠ 4478 := by
    simp only [ids,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · rw [hs.1]; decide
    · decide
    · exact limits.1 _ c22
    · exact ⟨hs.2.1,m⟩
    · exact limits.2 _ c25
    · decide
  have both := ht'.2 none.1 none.2
  rcases e with e|e
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact both.1
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact both.2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
lemma oneCase {k : ℕ} {q : State} (hk : k ∈ stages) (hq : q ∈ stocks) :
    let H := couple k ∪ dry q
    ((modes (B ∪ H) 4).Nonempty ↔ 10 ≤ (quads (B ∪ H)).card) ∧
    ((quads (B ∪ H)).card = 10 ↔ k = 4 ∧ tenShape q) ∧
    ((quads (B ∪ H)).card = 10 → (modes (B ∪ H) 4).card = if unitShape q then 1 else 3) := by
  dsimp only
  by_cases h : k = 2 ∨ k = 5
  · have t := tiny h hq
    have a := few (k := k) (q := q) t
    have b := impossibleSmall hk hq t
    have n : k ≠ 4 := by omega
    exact ⟨iff_of_false b (not_le.mpr a),iff_of_false a.ne (fun x => n x.1),
      fun e => (a.ne e).elim⟩
  obtain ⟨lb,eq,i,hi,j,hj,hb⟩ := larger hk hq h
  have hm := enough hk hq (common.1 hi) (common.1 hj) hb fun p hp =>
    (common.2 p (ids_sub hq hp) i hi).trans (common.2 p (ids_sub hq hp) j hj).symm
  refine ⟨iff_of_true ⟨_,hm⟩ lb,eq,?_⟩
  intro hc
  obtain ⟨rfl,hs⟩ := eq.mp hc
  apply countModes (q := q)
  ext T
  constructor
  · intro hT
    have hq' := (direction hT).1
    rw [ten_eq hq hs] at hq'
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp hq'
    exact mem_image.mpr ⟨(u,v),necessary hq hs hu hT,rfl⟩
  · intro hT
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp hT
    exact permitted hq hs hu

end
end OX3
