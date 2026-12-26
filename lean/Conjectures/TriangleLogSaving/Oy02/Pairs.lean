import Conjectures.TriangleLogSaving.Oy02.PairsData

namespace OYPair
open Finset F.OX OV2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem read_iff {p : ℕ × ℕ} {C : Finset ℕ} {i : ℕ}
    (hc : C = (points i).toFinset ∧ (points i).Nodup) :
    quiet p C ↔ reads i p := by
  unfold quiet reads
  rw [hc.1, List.sum_toFinset _ hc.2, List.sum_toFinset _ hc.2]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem test_deck {k i j u v : ℕ} (hk : k ∈ range 12) (hkeep : F.Probe.keep k = true)
    (hp : Params i j u v) {p : ℕ × ℕ} (hm : p ∈ modes) :
    (∀ C ∈ deck k i j u v, quiet p C) ↔ good k ∧ permit (delta i) (grade j) p := by
  rw [pool_eq,List.mem_toFinset] at hm
  obtain ⟨hi,hj,hu,hv,_⟩ := hp
  have act : (∀ C ∈ F.couple k, quiet p C) ↔ good k := by
    rw [F.couple, forall_mem_image, ← actTest k hk hkeep p hm]
    exact forall_congr' fun t => forall_congr' fun ht => read_iff (actRows k hk hkeep t ht)
  have n (x : ℕ) (hx : x ∈ neutral) : quiet p (cut x) :=
    (read_iff (passRows x (by simp only [List.mem_append]; exact Or.inl (Or.inl hx)))).mpr
      (neutralTest x hx p hm)
  have f₁ := n 4690 (by decide)
  have f₂ := n 2672 (by decide)
  have f₃ := n 849 (by decide)
  have f₄ := n 4117 (by decide)
  have fu := n u (by simp only [neutral,List.mem_append]; exact Or.inl (Or.inr hu))
  have fv := n v (by simp only [neutral,List.mem_append]; exact Or.inr hv)
  have fi := (read_iff (p:=p) (passRows i (by simp only [List.mem_append]; exact Or.inl (Or.inr hi)))).trans
    (iTest i hi p hm)
  have fj := (read_iff (p:=p) (passRows j (by simp only [List.mem_append]; exact Or.inr hj))).trans
    (jTest j hj p hm)
  rw [F.OX.deck, forall_mem_union, act, forall_mem_image]
  simp only [passive,forall_mem_insert,mem_singleton,forall_eq, f₁,f₂,f₃,f₄,fu,fv,fi,fj,
    true_and, and_true, permit]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
def kept (i j : ℕ) := modes.filter (permit (delta i) (grade j))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem present (i j : ℕ) : (28,29) ∈ kept i j := by
  refine mem_filter.mpr ⟨?_,Or.inr (by decide), Or.inr (Or.inr (by decide)), Or.inr (Or.inr (by decide))⟩
  rw [pool_eq]
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem inside {i j : ℕ} : kept i j ⊆ edges :=
  (filter_subset _ _).trans (filter_subset _ _)

end OYPair

namespace F.OX
open Finset OYPair OV2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem witness28 : ∃ w v, pos w ∧ pos v ∧ ¬ eqD w v ∧ same M₀ w v ∧ diff M₀ w v = {r 28,r 29} := by
  classical
  rw [OYPair.original,pair28]
  have h : pack (28,29) ∈ oldflip := by
    rw [listing]
    exact mem_image_of_mem _ (OYPair.inside (present 1848 2294))
  exact (mem_filter.mp h).2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
def size (i j : ℕ) : ℕ := ([169,176,177,184].getD (grade j) 0) - delta i

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem cardCheck : ∀ a ∈ range 2, ∀ b ∈ range 4,
    (pool.toFinset.filter (permit a b)).card = ([169,176,177,184].getD b 0) - a :=
  by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem card_of_kept {i j u v : ℕ} (hp : Params i j u v) : (kept i j).card = size i j := by
  have ha : delta i ∈ range 2 := by unfold delta; split <;> decide
  have hb : grade j ∈ range 4 := by
    rw [mem_range]
    unfold OYPair.grade
    split
    · decide
    · exact Nat.mod_lt _ (by decide)
  rw [kept,pool_eq]
  exact cardCheck _ ha _ hb

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem modesAt {k i j u v : ℕ} (hk : k ∈ range 12) (hkeep : Probe.keep k = true)
    (hp : Params i j u v) (hsmall : ∀ U ∈ deck k i j u v, small U) :
    ((together (deck k i j u v)).Nonempty ↔ k = 7 ∨ k = 11) ∧
    ({r 28,r 29} ∈ together (deck k i j u v) ↔ k = 7 ∨ k = 11) ∧
    ((k = 7 ∨ k = 11) → (together (deck k i j u v)).card = size i j) := by
  rw [OYPair.extend hsmall,pair28]
  by_cases h : good k
  · have he : (modes.filter fun p => ∀ C ∈ deck k i j u v, quiet p C) = kept i j := by
      apply filter_congr
      intro p hm
      rw [test_deck hk hkeep hp hm, and_iff_right h]
    rw [he]
    have hx := mem_image_of_mem pack (present i j)
    refine ⟨iff_of_true ⟨_,hx⟩ h,iff_of_true hx h,fun _ => ?_⟩
    rw [card_image_of_injOn (pack_inj.mono (show ↑(kept i j) ⊆ (↑edges : Set (ℕ × ℕ)) from OYPair.inside)),
      card_of_kept hp]
  · have he : (modes.filter fun p => ∀ C ∈ deck k i j u v, quiet p C) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hm hh
      exact h ((test_deck hk hkeep hp hm).mp hh).1
    rw [he,image_empty]
    exact ⟨iff_of_false (by simp) h,iff_of_false (by simp) h,fun x => (h x).elim⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private def possible :=
  (((group 17).toFinset ×ˢ (group 22).toFinset).filter
    (fun p => Params p.1 p.2 3090 4219)).image fun p => size p.1 p.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem sizeSet (n : ℕ) : (∃ i j u v : ℕ, Params i j u v ∧ size i j = n) ↔
    n ∈ ({168,169,175,176,177,183,184} : Finset ℕ) := by
  have he : possible = {168,169,175,176,177,183,184} := by decide +kernel
  rw [← he]
  constructor
  · rintro ⟨i,j,u,v,⟨hi,hj,_,_,h⟩,hn⟩
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr
      ⟨List.mem_toFinset.mpr hi,List.mem_toFinset.mpr hj⟩,hi,hj,by decide,by decide,h⟩,hn⟩
  · intro h
    obtain ⟨⟨i,j⟩,hm,hn⟩ := mem_image.mp h
    exact ⟨i,j,3090,4219,(mem_filter.mp hm).2,hn⟩

end F.OX
