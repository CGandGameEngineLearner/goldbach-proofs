import Conjectures.TriangleLogSaving.Gb03.Scatter

namespace TideB
open Finset

def up (i : Fin 3) : Fin 5 := Fin.castLE (by decide) i

private lemma contactArm (v : V) (i : Fin 5) : D v i ∈ arms v :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ i))

private lemma auxPoint {v : V} {U : USet} {t : Picks} (i : Fin 5) (j : ℤ)
    (hi : i ≠ 0) (hj : j ∈ offs (Fin.natAdd 4 i)) :
    (t i:ℤ)+j*R v ∈ board v U t :=
  mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr
    ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,mem_image_of_mem _ hj⟩))

private lemma plusOne {Z : Finset ℤ} {v : V} (y : ℤ) (i : Fin 5)
    (hu : mark Z v i y ≤ 1) (hp : y+D v i ∈ Z) : mark Z v i y = 1 := by
  by_cases hi : i = 0
  · subst i
    simpa [mark,D] using hp
  simp only [mark,hi,↓reduceIte,col, hp] at hu ⊢
  split_ifs at hu ⊢ <;> norm_num at *

private lemma doubleHit {Z : Finset ℤ} {v : V} (y : ℤ) (i : Fin 5) (hi : i ≠ 0)
    (hm : y-D v i ∈ Z) (hp : y+D v i ∈ Z) : mark Z v i y = 2 := by
  norm_num [mark,hi,col,hm,hp]

theorem contacts {N m : ℕ} {v : V} {U : USet} {t : Picks} (h : Ready N m v U t) {n : ℕ} {E : Finset ℕ}
    (hl : ∀ x ∈ board v U t, ∀ d ∈ arms v, x+d ∈ mirror n E) :
    let g := panel n v (board v U t)
    (∀ i, ∀ x ∈ E, 0 ≤ g i x) ∧
    (∀ i : Fin 3, ∀ x ∈ E, g (up i) x = 0 ∨ g (up i) x = 1) ∧
    (∀ x ∈ E, (∑ i : Fin 3, g (up i) x) ≤ 2) ∧
    (∀ x ∈ E, g 3 x + g 4 x ≤ 2) ∧
    (∀ j, ∃ x ∈ E, ∀ i, g i x = if i=j then 1 else 0) ∧
    (∃ x ∈ E, g 1 x = 1 ∧ g 2 x = 1 ∧ g 3 x = 2) ∧
    (∃ x ∈ E, g 0 x = 1 ∧ g 2 x = 1 ∧ g 4 x = 2) ∧
    ∀ i j : Fin 3, i ≠ j → ∃ x ∈ E, g (up i) x = 1 ∧ g (up j) x = 1 := by
  let Z := board v U t
  let g := panel n v Z
  obtain ⟨_,_,hs,hu,hb,ha⟩ := scatter h.toDry
  have point (i : Fin 5) (hi : i ≠ 0) : (t i:ℤ) ∈ Z := by
    have hz : (0:ℤ) ∈ offs (Fin.natAdd 4 i) := by fin_cases i <;> decide
    simpa [Z] using (auxPoint (v := v) (U := U) (t := t) i 0 hi hz)
  have oneTwo : ∃ x ∈ E, g 1 x = 1 ∧ g 2 x = 1 ∧ g 3 x = 2 := by
    obtain ⟨x,hx,he⟩ := hl _ (point 1 (by decide)) _ (contactArm v 3)
    refine ⟨x,hx,?_⟩
    unfold g panel
    rw [← he]
    refine ⟨plusOne _ _ (hu 1 _) ?_, plusOne _ _ (hu 2 _) ?_,
      doubleHit _ _ (by decide) ?_ ?_⟩
    · convert auxPoint (v := v) (U := U) (t := t) 1 1001 (by decide) (by decide) using 1
      simp [D]
      ring
    · convert auxPoint (v := v) (U := U) (t := t) 1 1010 (by decide) (by decide) using 1
      simp [D]
      ring
    · simpa using point 1 (by decide)
    · convert auxPoint (v := v) (U := U) (t := t) 1 2000 (by decide) (by decide) using 1
      simp [D]
      ring
  have zeroTwo : ∃ x ∈ E, g 0 x = 1 ∧ g 2 x = 1 ∧ g 4 x = 2 := by
    obtain ⟨x,hx,he⟩ := hl _ (point 2 (by decide)) _ (contactArm v 4)
    refine ⟨x,hx,?_⟩
    unfold g panel
    rw [← he]
    refine ⟨plusOne _ _ (hu 0 _) ?_, plusOne _ _ (hu 2 _) ?_,
      doubleHit _ _ (by decide) ?_ ?_⟩
    · simpa [D,Z] using (auxPoint (v := v) (U := U) (t := t) 2 1200 (by decide) (by decide))
    · convert auxPoint (v := v) (U := U) (t := t) 2 1210 (by decide) (by decide) using 1
      simp [D]
      ring
    · simpa using point 2 (by decide)
    · convert auxPoint (v := v) (U := U) (t := t) 2 2400 (by decide) (by decide) using 1
      simp [D]
      ring
  refine ⟨?_,?_,fun x _ => hs (n-x:ℤ),fun x _ => (hb (n-x:ℤ)).1,?_,oneTwo,zeroTwo,?_⟩
  · intro i x _
    unfold panel mark col
    split_ifs <;> norm_num
  · intro i x _
    have he := hu i (n-x:ℤ)
    unfold panel up mark col
    unfold mark col at he
    split_ifs at he ⊢ <;> norm_num at *
  · intro j
    obtain ⟨x,hx,he⟩ := hl _ (mem_insert_self _ _) _ (contactArm v j)
    refine ⟨x,hx,fun i => ?_⟩
    unfold panel
    rw [← he]
    exact ha i j
  · have zeroOne : ∃ x ∈ E, g 0 x = 1 ∧ g 1 x = 1 := by
      obtain ⟨x,hx,he⟩ := hl _ (point 3 (by decide)) _ (contactArm v 0)
      refine ⟨x,hx,?_⟩
      unfold g panel
      rw [← he]
      refine ⟨plusOne _ _ (hu 0 _) ?_, plusOne _ _ (hu 1 _) ?_⟩
      · simpa [D] using point 3 (by decide)
      · simpa [D,Z] using (auxPoint (v := v) (U := U) (t := t) 3 1 (by decide) (by decide))
    obtain ⟨x,hx,hx0,hx1⟩ := zeroOne
    obtain ⟨y,hy,hy0,hy2,_⟩ := zeroTwo
    obtain ⟨z,hz,hz1,hz2,_⟩ := oneTwo
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ⟨x,hx,hx0,hx1⟩
    · exact ⟨y,hy,hy0,hy2⟩
    · exact ⟨x,hx,hx1,hx0⟩
    · exact (hij rfl).elim
    · exact ⟨z,hz,hz1,hz2⟩
    · exact ⟨y,hy,hy2,hy0⟩
    · exact ⟨z,hz,hz2,hz1⟩
    · exact (hij rfl).elim

end TideB
