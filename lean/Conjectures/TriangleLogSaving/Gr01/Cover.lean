import Conjectures.TriangleLogSaving.Gr01.Core

namespace GR
open Finset

theorem size_zero (C H : Finset ℤ) (F : Node → Finset ℤ) (n : ℕ)
    (a : Node) (ha : a ∈ reach C H F n) :
    0 ∈ a.1 ∧ a.1.card + a.2.card = n+1 := by
  induction n generalizing a with
  | zero =>
    simp only [reach,mem_singleton] at ha
    subst a
    simp
  | succ n ih =>
    rw [reach] at ha
    obtain ⟨b,hb,h⟩ := mem_biUnion.mp ha
    obtain ⟨hz,hs⟩ := ih b hb
    rcases mem_union.mp h with hx | hy
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      simp only [card_insert_of_notMem (mem_filter.mp ht).2]
      exact ⟨mem_insert_of_mem hz,by omega⟩
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
      simp only [card_insert_of_notMem (mem_filter.mp ht).2]
      exact ⟨hz,by omega⟩

theorem cover (P E C H : Finset ℤ) (F : Node → Finset ℤ) (d : ℕ) (hd : 0 < d)
    (hdis : Disjoint P E) (good : Node → Prop)
    (expand : ∀ p ∈ P, ∀ a, fits P E p a → a.1.card + a.2.card < d →
      good a ∨ ∃ b ∈ nextX C F a ∪ nextY H F a, fits P E p b) :
    ∃ S : Finset Node,
      (∀ a ∈ S, 0 ∈ a.1 ∧ Disjoint a.1 a.2 ∧ a.1.card + a.2.card ≤ d ∧
        (a.1.card + a.2.card < d → good a)) ∧
      (∀ p ∈ P, ∃ a ∈ S, fits P E p a) ∧
      ∀ m k : ℕ, (S.filter fun a => a.1.card = m ∧ a.2.card = k) ⊆
        ((reach C H F (m+k-1)).filter fun a => a.1.card = m ∧ a.2.card = k) := by
  classical
  let S := ((range d).biUnion (reach C H F)).filter fun a =>
    Disjoint a.1 a.2 ∧ (a.1.card + a.2.card < d → good a)
  refine ⟨S,?_,?_,?_⟩
  · intro a ha
    obtain ⟨h,hdisj,hi⟩ := mem_filter.mp ha
    obtain ⟨n,hn,ha'⟩ := mem_biUnion.mp h
    obtain ⟨hz,hs⟩ := size_zero C H F n a ha'
    exact ⟨hz,hdisj,hs.le.trans (mem_range.mp hn),hi⟩
  · intro p hp
    by_contra hno
    have cont (n : ℕ) (hn : n < d) (a : Node) (ha : a ∈ reach C H F n)
        (hf : fits P E p a) : a.1.card + a.2.card < d ∧ ¬ good a := by
      have hdj : Disjoint a.1 a.2 := disjoint_left.mpr fun j hj hj' =>
        disjoint_left.mp hdis (hf.1 j hj) (hf.2 j hj')
      by_contra! h
      apply hno
      exact ⟨a,mem_filter.mpr ⟨mem_biUnion.mpr ⟨n,mem_range.mpr hn,ha⟩,hdj,h⟩,hf⟩
    have chain (n : ℕ) (hn : n ≤ d) : ∃ a ∈ reach C H F n, fits P E p a := by
      induction n with
      | zero =>
        refine ⟨({0},∅),by simp [reach],?_⟩
        simp [fits,hp]
      | succ n ih =>
        obtain ⟨a,ha,hf⟩ := ih (by omega)
        obtain ⟨hlt,hbad⟩ := cont n hn a ha hf
        obtain ⟨b,hb,hb'⟩ := (expand p hp a hf hlt).resolve_left hbad
        rw [reach]
        exact ⟨b,mem_biUnion.mpr ⟨a,ha,hb⟩,hb'⟩
    obtain ⟨a,ha,hf⟩ := chain (d-1) (by omega)
    have hlt := (cont (d-1) (by omega) a ha hf).1
    have hs := (size_zero C H F _ a ha).2
    omega
  · intro m k a ha
    obtain ⟨h,hm,hk⟩ := mem_filter.mp ha
    obtain ⟨n,_,ha'⟩ := mem_biUnion.mp (mem_filter.mp h).1
    have hs := (size_zero C H F n a ha').2
    have en : m+k-1 = n := by omega
    rw [en]
    exact mem_filter.mpr ⟨ha',hm,hk⟩

end GR
