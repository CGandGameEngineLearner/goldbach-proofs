import Mathlib

open Finset
namespace BoolLC
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
variable {P N : Finset α} {C : Finset ι} {x y : ι → Finset α} {a b : α → ℝ} {c : ℝ}

structure Fam (P N : Finset α) (C : Finset ι) (x y : ι → Finset α)
    (a b : α → ℝ) (c : ℝ) : Prop where
  hp : ∀ i ∈ C, x i ⊆ P
  hn : ∀ i ∈ C, y i ⊆ N
  hi : ∀ i ∈ C, ∀ j ∈ C, x i = x j → y i = y j → i = j
  hc : ∀ i ∈ C, ∀ j ∈ C, ∃ k ∈ C, x k = x i ∩ x j ∧ y k = y i ∩ y j
  ha : ∀ p ∈ P, 1 ≤ a p
  hb : ∀ n ∈ N, 1 ≤ b n
  hw : ∀ i ∈ C, (c + (∑ p ∈ x i, a p) - ∑ n ∈ y i, b n) ∈ ({0,1} : Set ℝ)

omit [DecidableEq α] [DecidableEq ι] in
private theorem eq_sub {X Y : Finset α} (h : X ⊆ Y) (ha : ∀ p ∈ Y, 1 ≤ a p)
    (hh : (∑ p ∈ Y, a p) ≤ ∑ p ∈ X, a p) : X = Y := by
  by_contra hn
  classical
  have hs := sum_sdiff h (f := a)
  have hpos : 0 < ∑ p ∈ Y \ X, a p := sum_pos (fun p hp => zero_lt_one.trans_le
    (ha p (mem_sdiff.mp hp).1)) (sdiff_nonempty.mpr (fun z => hn (Subset.antisymm h z)))
  linarith

theorem Fam.basic (f : Fam P N C x y a b c) :
    C.card + 1 ≤ 2 ^ P.card + 2 ^ N.card := by
  classical
  let D := C.filter fun i => c + (∑ p ∈ x i, a p) - ∑ n ∈ y i, b n = 1
  let E := C \ D
  have hh (i) (hi : i ∈ C) :
      c + (∑ p ∈ x i, a p) - ∑ n ∈ y i, b n = 0 ∨
      c + (∑ p ∈ x i, a p) - ∑ n ∈ y i, b n = 1 := f.hw i hi
  have he (i) (hi : i ∈ E) :
      c + (∑ p ∈ x i, a p) - ∑ n ∈ y i, b n = 0 := by
    obtain ⟨hc,hd⟩ := mem_sdiff.mp hi
    exact (hh i hc).resolve_right fun e => hd (mem_filter.mpr ⟨hc,e⟩)
  have pos (i) (hi : i ∈ D) (j) (hj : j ∈ C) (hx : x i = x j) : y i ⊆ y j := by
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨k,hk,h1,h2⟩ := f.hc i hi j hj
    rw [← hx,inter_self] at h1
    have hs := hh k hk
    rw [h1,h2] at hs
    have z : (y i ∩ y j) = y i := eq_sub inter_subset_left
      (fun p hp => f.hb p (f.hn i hi hp)) (by rcases hs with h|h <;> linarith)
    exact inter_eq_left.mp z
  have neg (i) (hi : i ∈ E) (j) (hj : j ∈ C) (hy : y i = y j) : x i ⊆ x j := by
    have hi' := he i hi
    obtain ⟨k,hk,h1,h2⟩ := f.hc i (mem_sdiff.mp hi).1 j hj
    rw [← hy,inter_self] at h2
    have hs := hh k hk
    rw [h1,h2] at hs
    have z : (x i ∩ x j) = x i := eq_sub inter_subset_left
      (fun p hp => f.ha p (f.hp i (mem_sdiff.mp hi).1 hp)) (by rcases hs with h|h <;> linarith)
    exact inter_eq_left.mp z
  have di : Set.InjOn x D := by
    intro i hi j hj e
    have h := (mem_filter.mp (show i ∈ D from hi)).1
    have g := (mem_filter.mp (show j ∈ D from hj)).1
    exact f.hi i h j g e (Subset.antisymm (pos i hi j g e) (pos j hj i h e.symm))
  have ei : Set.InjOn y E := by
    intro i hi j hj e
    have h := (mem_sdiff.mp (show i ∈ E from hi)).1
    have g := (mem_sdiff.mp (show j ∈ E from hj)).1
    exact f.hi i h j g (Subset.antisymm (neg i hi j g e) (neg j hj i h e.symm)) e
  have dp : D.image x ⊆ P.powerset := image_subset_iff.mpr fun i hi =>
    mem_powerset.mpr (f.hp i (mem_filter.mp hi).1)
  have ep : E.image y ⊆ N.powerset := image_subset_iff.mpr fun i hi =>
    mem_powerset.mpr (f.hn i (mem_sdiff.mp hi).1)
  have hD := card_le_card dp
  have hE := card_le_card ep
  have ht : E.card + D.card = C.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hne : D.image x ≠ P.powerset ∨ E.image y ≠ N.powerset := by
    by_contra! h
    obtain ⟨i,hi,heq⟩ := mem_image.mp (show ∅ ∈ D.image x by rw [h.1]; simp)
    obtain ⟨j,hj,jeq⟩ := mem_image.mp (show ∅ ∈ E.image y by rw [h.2]; simp)
    obtain ⟨k,hk,hk1,hk2⟩ := f.hc i (mem_filter.mp hi).1 j (mem_sdiff.mp hj).1
    rw [heq,empty_inter] at hk1
    rw [jeq,inter_empty] at hk2
    have q := pos i hi k hk (heq.trans hk1.symm)
    have r := neg j hj k hk (jeq.trans hk2.symm)
    rw [hk2,subset_empty] at q
    rw [hk1,subset_empty] at r
    have ij := f.hi i (mem_filter.mp hi).1 j (mem_sdiff.mp hj).1
      (heq.trans r.symm) (q.trans jeq.symm)
    exact (mem_sdiff.mp hj).2 (ij ▸ hi)
  rcases hne with h|h
  · have hl := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨dp,h⟩)
    rw [card_image_of_injOn di,card_powerset] at hl
    rw [card_image_of_injOn ei,card_powerset] at hE
    omega
  · have hl := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ep,h⟩)
    rw [card_image_of_injOn ei,card_powerset] at hl
    rw [card_image_of_injOn di,card_powerset] at hD
    omega

omit [DecidableEq ι] in
private theorem recover {u v S : Finset α} (h : u ∩ S = v ∩ S)
    (g : u \ S = v \ S) : u = v := by
  rw [← sdiff_union_inter u S, h, g, sdiff_union_inter]

omit [DecidableEq ι] in
private theorem total (u S : Finset α) (a : α → ℝ) :
    (∑ p ∈ u \ S, a p) + (∑ p ∈ u ∩ S, a p) = ∑ p ∈ u, a p := by
  rw [← sum_union (by exact disjoint_left.mpr fun _ h g =>
    (mem_sdiff.mp h).2 (mem_inter.mp g).2), sdiff_union_inter]

omit [DecidableEq ι] in
theorem Fam.restrict (f : Fam P N C x y a b c)
    (D : Finset ι) (hd : D ⊆ C)
    (hm : ∀ i ∈ D, ∀ j ∈ D, ∃ k ∈ D, x k = x i ∩ x j ∧ y k = y i ∩ y j)
    (S T A B : Finset α)
    (ha : ∀ i ∈ D, x i ∩ S = A) (hb : ∀ i ∈ D, y i ∩ T = B) :
    Fam (P \ S) (N \ T) D (fun i => x i \ S) (fun i => y i \ T) a b
      (c + (∑ q ∈ A, a q) - ∑ q ∈ B, b q) where
  hp i hi := sdiff_subset_sdiff (f.hp i (hd hi)) (Subset.refl _)
  hn i hi := sdiff_subset_sdiff (f.hn i (hd hi)) (Subset.refl _)
  hi i hi j hj hx hy := f.hi i (hd hi) j (hd hj)
    (recover ((ha i hi).trans (ha j hj).symm) hx)
    (recover ((hb i hi).trans (hb j hj).symm) hy)
  hc i hi j hj := by
    obtain ⟨k,hk,h1,h2⟩ := hm i hi j hj
    refine ⟨k,hk,?_,?_⟩
    · rw [h1]; ext; simp; tauto
    · rw [h2]; ext; simp; tauto
  ha p hp := f.ha p (mem_sdiff.mp hp).1
  hb p hp := f.hb p (mem_sdiff.mp hp).1
  hw i hi := by
    have h1 := total (x i) S a
    have h2 := total (y i) T b
    rw [ha i hi] at h1
    rw [hb i hi] at h2
    convert f.hw i (hd hi) using 1
    linarith

omit [DecidableEq ι] in
theorem frame (D : Finset ι) (hne : D.Nonempty)
    (hm : ∀ i ∈ D, ∀ j ∈ D, ∃ k ∈ D, x k = x i ∩ x j ∧ y k = y i ∩ y j) :
    ∃ i ∈ D, ∀ j ∈ D, x i ⊆ x j ∧ y i ⊆ y j := by
  obtain ⟨i,hi,h⟩ := exists_min_image D (fun i => (x i).card + (y i).card) hne
  refine ⟨i,hi,fun j hj => ?_⟩
  obtain ⟨k,hk,h1,h2⟩ := hm i hi j hj
  specialize h k hk
  change (x i).card + (y i).card ≤ (x k).card + (y k).card at h
  rw [h1,h2] at h
  have ha := card_le_card (inter_subset_left (s₁ := x i) (s₂ := x j))
  have hb := card_le_card (inter_subset_left (s₁ := y i) (s₂ := y j))
  exact ⟨inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega)),
    inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega))⟩
end BoolLC
