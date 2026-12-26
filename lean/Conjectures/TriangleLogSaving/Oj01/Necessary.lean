import Conjectures.TriangleLogSaving.Oj01.Base

namespace OJOne
open Finset

-- The six byte slots of a point give its original incidences directly.
private abbrev cell (i x : ℕ) :=
  ∃ j ∈ range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1

private instance (i x : ℕ) : Decidable (cell i x) := by unfold cell; infer_instance

private lemma cell_iff {x i : ℕ} (hx : x ∈ D) (hi : i ≠ 175) :
    x ∈ src i ↔ cell i x := by
  simp only [src, ite_eq_right hi, r, mem_filter, hx, true_and, cell]

private lemma forbid {f : ℕ → Finset ℕ} (h175 : f 175 = orig 175)
    (himg : L.image f = L.image orig) (hp : passes N (row f))
    (i j x y z k : ℕ)
    (h : x ∈ D ∧ y ∈ D ∧ z ∈ D ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
       i ∈ G ∧ i ≠ 175 ∧ cell i x ∧ y ∈ orig j ∧
       (∀ a ∈ G, x ∉ orig a ∧ z ∉ orig a) ∧
       (∀ a ∈ G, a ≠ i → a ≠ 175 → ¬ cell a x ∧ ¬ cell a z) ∧
       ∀ a ∈ N, a ∉ G → a ≠ k →
         ¬ ((cell a x ↔ ¬ cell a y) ∧ (cell a x ↔ ¬ cell a z))) :
    f i ≠ orig j := by
  intro hfi
  obtain ⟨hx,hy,hz,hxy,hxz,hyz,hi,hi',hix,hjy,hout,hrest,hother⟩ := h
  have he := (hp x hx y hy z hz hxy hxz hyz).1
  have hsmall : (N.filter fun a => sep (row f a) x y ∧ sep (row f a) x z) ⊆ {k} := by
    intro a ha
    obtain ⟨ha,hs,ht⟩ := mem_filter.mp ha
    rw [mem_singleton]
    by_contra hak
    by_cases hag : a ∈ G
    · simp only [sep,row,ite_eq_left hag,mem_union] at hs ht
      by_cases hai : a = i
      · subst a
        exact hs.mp (Or.inl ((cell_iff hx hi').mpr hix)) (.inr (hfi.symm ▸ hjy))
      have hf : x ∉ f a ∧ z ∉ f a := by
        rcases mem_insert.mp hag with heq|hm
        · rw [heq,h175]; exact hout 175 (mem_insert_self ..)
        have hmem : f a ∈ L.image orig := himg ▸ mem_image_of_mem f hm
        obtain ⟨b,hb,hb'⟩ := mem_image.mp hmem
        rw [← hb']
        exact hout b (mem_insert_of_mem hb)
      have hsrc : x ∉ src a ∧ z ∉ src a := by
        by_cases heq : a = 175
        · simp [src,heq]
        rw [cell_iff hx heq,cell_iff hz heq]
        exact hrest a hag hai heq
      exact (ht.mpr (not_or.mpr ⟨hsrc.2,hf.2⟩)).elim hsrc.1 hf.1
    · have hne : a ≠ 175 := by intro heq; exact hag (heq.symm ▸ mem_insert_self ..)
      apply hother a ha hag hak
      simpa only [sep,row,ite_eq_right hag,union_empty,cell_iff hx hne,cell_iff hy hne,
        cell_iff hz hne] using And.intro hs ht
  have hh := he.trans (card_le_card hsmall)
  simp at hh

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem necessary (f : ℕ → Finset ℕ) (h175 : f 175 = orig 175)
    (himg : L.image f = L.image orig) (hp : passes N (row f)) :
    (∀ i ∈ G, f i = orig i) ∨ (∀ i ∈ G, f i = alt i) := by
  have hi : Set.InjOn f (↑L : Set ℕ) := by
    apply card_image_iff.mp
    rw [himg]
    decide +kernel
  have poss {i : ℕ} (h : i ∈ L) :
      f i = orig 30 ∨ f i = orig 37 ∨ f i = orig 47 ∨ f i = orig 103 ∨
      f i = orig 121 ∨ f i = orig 173 := by
    have hm : f i ∈ L.image orig := himg ▸ mem_image_of_mem f h
    obtain ⟨a,ha,he⟩ := mem_image.mp hm
    simp only [L,mem_insert,mem_singleton] at ha
    grind
  have p30 := poss (i := 30) (by decide)
  have p37 := poss (i := 37) (by decide)
  have p47 := poss (i := 47) (by decide)
  have p103 := poss (i := 103) (by decide)
  have p121 := poss (i := 121) (by decide)
  have p173 := poss (i := 173) (by decide)
  have n30_37 : f 30 ≠ f 37 := fun h => (by decide : (30:ℕ) ≠ 37) (hi (show 30 ∈ L by decide) (show 37 ∈ L by decide) h)
  have n30_47 : f 30 ≠ f 47 := fun h => (by decide : (30:ℕ) ≠ 47) (hi (show 30 ∈ L by decide) (show 47 ∈ L by decide) h)
  have n30_103 : f 30 ≠ f 103 := fun h => (by decide : (30:ℕ) ≠ 103) (hi (show 30 ∈ L by decide) (show 103 ∈ L by decide) h)
  have n30_121 : f 30 ≠ f 121 := fun h => (by decide : (30:ℕ) ≠ 121) (hi (show 30 ∈ L by decide) (show 121 ∈ L by decide) h)
  have n30_173 : f 30 ≠ f 173 := fun h => (by decide : (30:ℕ) ≠ 173) (hi (show 30 ∈ L by decide) (show 173 ∈ L by decide) h)
  have n37_47 : f 37 ≠ f 47 := fun h => (by decide : (37:ℕ) ≠ 47) (hi (show 37 ∈ L by decide) (show 47 ∈ L by decide) h)
  have n37_103 : f 37 ≠ f 103 := fun h => (by decide : (37:ℕ) ≠ 103) (hi (show 37 ∈ L by decide) (show 103 ∈ L by decide) h)
  have n37_121 : f 37 ≠ f 121 := fun h => (by decide : (37:ℕ) ≠ 121) (hi (show 37 ∈ L by decide) (show 121 ∈ L by decide) h)
  have n37_173 : f 37 ≠ f 173 := fun h => (by decide : (37:ℕ) ≠ 173) (hi (show 37 ∈ L by decide) (show 173 ∈ L by decide) h)
  have n47_103 : f 47 ≠ f 103 := fun h => (by decide : (47:ℕ) ≠ 103) (hi (show 47 ∈ L by decide) (show 103 ∈ L by decide) h)
  have n47_121 : f 47 ≠ f 121 := fun h => (by decide : (47:ℕ) ≠ 121) (hi (show 47 ∈ L by decide) (show 121 ∈ L by decide) h)
  have n47_173 : f 47 ≠ f 173 := fun h => (by decide : (47:ℕ) ≠ 173) (hi (show 47 ∈ L by decide) (show 173 ∈ L by decide) h)
  have n103_121 : f 103 ≠ f 121 := fun h => (by decide : (103:ℕ) ≠ 121) (hi (show 103 ∈ L by decide) (show 121 ∈ L by decide) h)
  have n103_173 : f 103 ≠ f 173 := fun h => (by decide : (103:ℕ) ≠ 173) (hi (show 103 ∈ L by decide) (show 173 ∈ L by decide) h)
  have n121_173 : f 121 ≠ f 173 := fun h => (by decide : (121:ℕ) ≠ 173) (hi (show 121 ∈ L by decide) (show 173 ∈ L by decide) h)
  have e30_37 := forbid h175 himg hp 30 37 169 45 81 5 (by decide +kernel)
  have e30_47 := forbid h175 himg hp 30 47 169 96 28 31 (by decide +kernel)
  have e30_103 := forbid h175 himg hp 30 103 126 9 6 171 (by decide +kernel)
  have e30_121 := forbid h175 himg hp 30 121 169 51 81 5 (by decide +kernel)
  have e30_173 := forbid h175 himg hp 30 173 169 67 81 5 (by decide +kernel)
  have e37_30 := forbid h175 himg hp 37 30 55 78 16 22 (by decide +kernel)
  have e37_47 := forbid h175 himg hp 37 47 148 124 100 6 (by decide +kernel)
  have e37_103 := forbid h175 himg hp 37 103 55 77 13 22 (by decide +kernel)
  have e37_121 := forbid h175 himg hp 37 121 55 51 16 22 (by decide +kernel)
  have e37_173 := forbid h175 himg hp 37 173 55 44 16 22 (by decide +kernel)
  have e47_37 := forbid h175 himg hp 47 37 164 95 99 13 (by decide +kernel)
  have e47_103 := forbid h175 himg hp 47 103 46 77 8 19 (by decide +kernel)
  have e47_121 := forbid h175 himg hp 47 121 46 79 8 127 (by decide +kernel)
  have e47_173 := forbid h175 himg hp 47 173 164 44 99 13 (by decide +kernel)
  have e173_30 := forbid h175 himg hp 173 30 83 10 71 78 (by decide +kernel)
  have e173_47 := forbid h175 himg hp 173 47 119 112 111 100 (by decide +kernel)
  have e173_103 := forbid h175 himg hp 173 103 86 7 159 132 (by decide +kernel)
  have e173_121 := forbid h175 himg hp 173 121 12 51 42 127 (by decide +kernel)
  have a30 : f 30 = orig 30 := by grind
  have a37 : f 37 = orig 37 := by grind
  have a47 : f 47 = orig 47 := by grind
  have a173 : f 173 = orig 173 := by grind
  have last : (f 103 = orig 103 ∧ f 121 = orig 121) ∨
      (f 103 = orig 121 ∧ f 121 = orig 103) := by grind
  rcases last with ⟨h1,h2⟩|⟨h1,h2⟩
  · left
    intro i hi'
    simp only [G,L,mem_insert,mem_singleton] at hi'
    grind
  · right
    intro i hi'
    simp only [G,L,mem_insert,mem_singleton] at hi'
    rcases hi' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [alt] <;> norm_num <;> assumption

end OJOne
