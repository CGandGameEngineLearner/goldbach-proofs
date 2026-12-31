import Mathlib
import Conjectures.SampleCompression.LabelSensitivity.Forced
import Conjectures.SampleCompression.LabelSensitivity.SubsetSix

namespace PairSix

open PairRule Finset
open scoped Classical

variable {g : Rule X}

/-- Each unordered active support is counted in increasing order. -/
private noncomputable def edges (g : Rule X) : Finset (X × X) :=
  univ.filter (fun p => p.1 < p.2 ∧ Active H g p.1 p.2)

private lemma twice (w : Works H g) :
    (edges g).card + (edges g).card ≤ Count H g := by
  let E := edges g
  have dis : Disjoint E (E.image Prod.swap) := by
    rw [disjoint_left]
    rintro _ ha hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp hp).2.1.not_ge (mem_filter.mp ha).2.1.le
  have hs : (↑(E ∪ E.image Prod.swap) : Set (X × X)) ⊆
      {p | Active H g p.1 p.2} := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact (mem_filter.mp h).2.2
    obtain ⟨q, hq, rfl⟩ := mem_image.mp h
    exact Active.symm w (mem_filter.mp hq).2.2
  have h := Set.ncard_le_ncard hs
  rw [Set.ncard_coe_finset, card_union_of_disjoint dis, card_image_of_injective _ Prod.swap_injective] at h
  exact h

private def edge (i j : X) := (min i j, max i j)

private lemma belongs (w : Works H g) {i j : X} (a : Active H g i j) :
    edge i j ∈ edges g := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rcases lt_or_gt_of_ne a.1.ne with h | h
  · simpa only [edge, min_eq_left h.le, max_eq_right h.le] using And.intro h a
  · simpa only [edge, min_eq_right h.le, max_eq_left h.le] using And.intro h (Active.symm w a)

private def Fork (g : Rule X) (i j k : X) : Prop :=
  i < j ∧ Active H g i k ∧ Active H g j k

private lemma edge_eq {i j k l : X} (h : edge i j = edge k l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  rcases le_total i j with a | a <;> rcases le_total k l with b | b <;>
    simp only [edge, min_eq_left, max_eq_right, min_eq_right, max_eq_left,
      a, b, Prod.mk.injEq] at h <;> grind

private lemma unique_fork (w : Works H g) (small : (edges g).card ≤ 2)
    {i j k u v z : X} (a : Fork g i j k) (b : Fork g u v z) :
    u = i ∧ v = j ∧ z = k := by
  obtain ⟨ij, ik, jk⟩ := a
  obtain ⟨uv, uz, vz⟩ := b
  have ne : edge i k ≠ edge j k := by
    intro h
    have := edge_eq h
    grind
  have hs : {edge i k, edge j k} ⊆ edges g :=
    insert_subset (belongs w ik) (singleton_subset_iff.mpr (belongs w jk))
  have he := eq_of_subset_of_card_le hs (small.trans (by simp [ne]))
  have sides {x : X} (hx : Active H g x z) :
      (x = i ∧ z = k ∨ x = k ∧ z = i) ∨ (x = j ∧ z = k ∨ x = k ∧ z = j) := by
    have h := belongs w hx
    rw [← he, mem_insert, mem_singleton] at h
    exact h.imp edge_eq edge_eq
  have hu := sides uz
  have hv := sides vz
  grind

private def SilentHit (g : Rule X) (f : Row) : Prop :=
  ∃ i j, i < j ∧ ¬ Active H g i j ∧ g i j (f i) (f j) = f

private lemma fork_of_bad (w : Works H g) {f : Row} {i j k : X}
    (ij : i < j) (a : ¬ Active H g i j) (hit : g i j (f i) (f j) = f)
    (ik : i ≠ k) (jk : j ≠ k) (bad : Bad f i j k) : Fork g i j k := by
  have r : Rich H i j := pair_full i j ij.ne
  have p : Rich H i k := pair_full i k ik
  have q : Rich H j k := pair_full j k jk
  refine ⟨ij, ?_, ?_⟩
  · by_contra z
    have h := forced w r p q a z (!f k) bad (f i) (f j)
    rw [hit] at h
    simp at h
  · by_contra z
    have h' : ¬ Active H g j i := fun t => a (Active.symm w t)
    have vb : Bad f j i k := by
      intro x y
      obtain ⟨h, hh, hi, hj, hk⟩ := bad y x
      exact ⟨h, hh, hj, hi, hk⟩
    have h := forced w r.symm q p h' z (!f k) vb (f j) (f i)
    rw [w.1 j i, hit] at h
    simp at h

/-- With at most two active supports all successes on other supports must
use the same missing corner. The isolated obstruction determines the row. -/
private lemma unique_silent (w : Works H g) (small : (edges g).card ≤ 2)
    {f t : Row} (hf : f ∈ H) (ht : t ∈ H)
    (af : SilentHit g f) (at' : SilentHit g t) : f = t := by
  obtain ⟨i, j, ij, inact, hit⟩ := af
  obtain ⟨u, v, uv, inact', hit'⟩ := at'
  obtain ⟨k, ik, jk, bk⟩ := all_slices f hf i j ij.ne
  obtain ⟨z, uz, vz, bz⟩ := all_slices t ht u v uv.ne
  have a := fork_of_bad w ij inact hit ik jk bk
  have b := fork_of_bad w uv inact' hit' uz vz bz
  obtain ⟨rfl, rfl, rfl⟩ := unique_fork w small a b
  exact lone hf ht _ _ _ ij.ne ik jk
    (fun _ r s m => (unique_fork w small a (fork_of_bad w ij inact hit r s m)).2.2)
    (fun _ r s m => (unique_fork w small a (fork_of_bad w uv inact' hit' r s m)).2.2)

/-- Two active supports allow at most eight rows, with at most one
further row reconstructed on an inactive support. The class has ten. -/
theorem lower (d : Rule X) (w : Works H d) : 6 ≤ Count H d := by
  by_contra! hlt
  have small : (edges d).card ≤ 2 := by
    have := twice w
    omega
  let A := edges d ×ˢ (univ : Finset (Bool × Bool))
  let values := A.image (fun p => d p.1.1 p.1.2 p.2.1 p.2.2)
  have bound : values.card ≤ 8 := by
    refine card_image_le.trans ?_
    simp only [A, card_product, card_univ, Fintype.card_prod, Fintype.card_bool]
    omega
  have one : ∃ t : Row, ∀ f ∈ H, SilentHit d f → f = t := by
    by_cases he : ∃ t ∈ H, SilentHit d t
    · obtain ⟨t, ht, h⟩ := he
      exact ⟨t, fun _ hf af => unique_silent w small hf ht af h⟩
    · exact ⟨zero, fun f hf af => (he ⟨f, hf, af⟩).elim⟩
  obtain ⟨t, ht⟩ := one
  have sub : H ⊆ (↑(insert t values) : Set Row) := by
    intro f hf
    obtain ⟨i, _, j, _, ne, fit⟩ := w.2 f hf univ (by decide)
    have hit : d i j (f i) (f j) = f := funext fun k => fit k (mem_univ _)
    have claim : ∀ i j : X, i < j → d i j (f i) (f j) = f → f ∈ insert t values := by
      intro u v lt eq
      by_cases h : Active H d u v
      · apply mem_insert_of_mem
        exact mem_image.mpr ⟨((u,v),f u,f v), mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, lt, h⟩, mem_univ _⟩, eq⟩
      · exact mem_insert.mpr (Or.inl (ht f hf ⟨u,v,lt,h,eq⟩))
    rcases lt_or_gt_of_ne ne with hij | hji
    · exact claim i j hij hit
    · exact claim j i hji ((w.1 _ _ _ _).trans hit)
  have hcard := Set.ncard_le_ncard sub
  rw [card_H, Set.ncard_coe_finset] at hcard
  have hi := card_insert_le t values
  omega

end PairSix
