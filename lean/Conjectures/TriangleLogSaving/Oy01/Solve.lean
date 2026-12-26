import Conjectures.TriangleLogSaving.Oy01.Base
import Conjectures.TriangleLogSaving.Oy01.Mode
import Conjectures.TriangleLogSaving.Oy01.Positive
import Conjectures.TriangleLogSaving.Oy01.Negative
import Conjectures.TriangleLogSaving.Ou01
namespace OY1
open F Finset
open scoped Classical

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private lemma mapInfo : ∀ i ∈ PairErasure.core, F.code (PairErasure.label i) = PairErasure.code i := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma rowImage {s : Finset ℕ} (h : s ⊆ PairErasure.core) :
    (s.image PairErasure.label).image r = s.image PairErasure.row := by
  rw [image_image]
  apply image_congr
  intro i hi
  change F.r (PairErasure.label i) = PairErasure.row i
  unfold F.r PairErasure.row
  rw [mapInfo i (h hi)] <;> rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma tableOld : M₀ = PairErasure.M := by
  change PairErasure.old.image F.r ∪ PairErasure.H = PairErasure.I.image PairErasure.row
  rw [← PairErasure.relabel.1,rowImage (Subset.refl PairErasure.core),← PairErasure.extra_rows,
    ← image_union,PairErasure.cover]

private lemma joined {H : Cuts} {k : ℕ} {q : State}
    (a : act H = couple k) (b : H \ act H = dry q) : couple k ∪ dry q = H := by
  rw [← a,← b]
  ext U
  simp only [mem_union,mem_sdiff]
  have h : U ∈ act H → U ∈ H := fun hh => (mem_filter.mp hh).1
  tauto

private lemma increase {A C : Cuts} (hs : A ⊆ C) (h : inj pos A) : inj pos C := by
  intro w v hw hv he
  exact h w v hw hv fun U hu => he U (hs hu)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
lemma result : family.Nonempty ∧ ∀ H ∈ family,
    (inj pos (M₀ ∪ H) ↔ modes (B ∪ H) 4 = ∅) ∧
    (inj pos (M₀ ∪ act H) ↔ inj pos (M₀ ∪ H)) := by
  constructor
  · exact ⟨_,(lower (k := 2) (q := ((1848,2294),3090,4220))
      (by decide +kernel) (by decide +kernel)).1⟩
  intro H hh
  obtain ⟨k,hk,q,hq,a,b⟩ := upper hh
  rw [tableOld,a,← joined a b]
  have extY : inj pos (PairErasure.M ∪ couple k) →
      inj pos (PairErasure.M ∪ (couple k ∪ dry q)) :=
    increase (union_subset_union (Subset.refl _) subset_union_left)
  have em := emptyIff hk hq
  unfold board at em
  rw [em]
  by_cases h : k = 2 ∨ k = 5
  · have p := activeInj h
    exact ⟨iff_of_true (extY p) h,iff_of_true p (extY p)⟩
  · have n := negative hk hq h
    exact ⟨iff_of_false n h,iff_of_false (fun h' => n (extY h')) n⟩

end OY1
