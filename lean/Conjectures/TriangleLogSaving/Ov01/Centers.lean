import Conjectures.TriangleLogSaving.Ou01.Geometry

namespace OV01
open PairErasure Finset

private noncomputable def bump (x : ℕ) (t : ℝ) (y : ℕ) := if y = x then t else 0

private lemma bump_nonneg (x y : ℕ) {t : ℝ} (h : 0 ≤ t) : 0 ≤ bump x t y := by
  unfold bump
  split
  · exact h
  · exact le_rfl

private lemma obs_bump (U : Finset ℕ) {x : ℕ} (hx : x ∈ D) (t : ℝ) :
    obs U (bump x t) = if x ∈ U then -t else t := by
  unfold obs
  rw [sum_eq_single_of_mem x hx]
  · simp [bump]
  · intro y _ ne
    simp [bump,ne]

/- Choose one point in each of the four cells of the given parity.
   The three signed observations on those points are mutually orthogonal,
   and each vanishes on constant weights. -/
theorem center_three {A B C : Finset ℕ}
    (h : ∃ p : Bool, ∀ i j k : Bool, (i ^^ j ^^ k) = p →
      ∃ x ∈ D, (x ∈ A ↔ i = true) ∧ (x ∈ B ↔ j = true) ∧ (x ∈ C ↔ k = true))
    (d : ℕ → ℝ) :
    ∃ m : ℕ → ℝ, (∀ x ∈ D, |d x| < m x) ∧
      obs A m = 0 ∧ obs B m = 0 ∧ obs C m = 0 := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨x,hx,ax,bx,cx⟩ := hp false false p (by cases p <;> rfl)
  obtain ⟨y,hy,ay,by',cy⟩ := hp false true (!p) (by cases p <;> rfl)
  obtain ⟨z,hz,az,bz,cz⟩ := hp true false (!p) (by cases p <;> rfl)
  obtain ⟨w,hw,aw,bw,cw⟩ := hp true true p (by cases p <;> rfl)
  let u (v : ℕ) := |d v| + 1
  let a := obs A u
  let b := obs B u
  let c := if p then -obs C u else obs C u
  let L := |a| + |b| + |c|
  let X := (L-a-b-c)/4
  let Y := (L-a+b+c)/4
  let Z := (L+a-b+c)/4
  let W := (L+a+b-c)/4
  refine ⟨fun i => u i + bump x X i + bump y Y i + bump z Z i + bump w W i,?_,?_,?_,?_⟩
  · intro i _
    have lx : 0 ≤ X := by
      unfold X L
      linarith only [le_abs_self a,le_abs_self b,le_abs_self c]
    have ly : 0 ≤ Y := by
      unfold Y L
      linarith only [le_abs_self a,neg_le_abs b,neg_le_abs c]
    have lz : 0 ≤ Z := by
      unfold Z L
      linarith only [neg_le_abs a,le_abs_self b,neg_le_abs c]
    have lw : 0 ≤ W := by
      unfold W L
      linarith only [neg_le_abs a,neg_le_abs b,le_abs_self c]
    unfold u
    linarith only [bump_nonneg x i lx,bump_nonneg y i ly,bump_nonneg z i lz,bump_nonneg w i lw]
  · simp only [obs_plus,obs_bump A hx,obs_bump A hy,obs_bump A hz,obs_bump A hw,
      ax,ay,az,aw,Bool.false_eq_true,ite_false,ite_true]
    unfold X Y Z W a
    ring
  · simp only [obs_plus,obs_bump B hx,obs_bump B hy,obs_bump B hz,obs_bump B hw,
      bx,by',bz,bw,Bool.false_eq_true,ite_false,ite_true]
    unfold X Y Z W b
    ring
  · simp only [obs_plus,obs_bump C hx,obs_bump C hy,obs_bump C hz,obs_bump C hw,
      cx,cy,cz,cw]
    unfold X Y Z W c
    cases p <;> simp <;> ring

theorem center_two {A B : Finset ℕ}
    (h : ∀ i j : Bool, ∃ x ∈ D, (x ∈ A ↔ i = true) ∧ (x ∈ B ↔ j = true))
    (d : ℕ → ℝ) :
    ∃ m : ℕ → ℝ, (∀ x ∈ D, |d x| < m x) ∧ obs A m = 0 ∧ obs B m = 0 := by
  let C := (A \ B) ∪ (B \ A)
  have hc : ∀ i j k : Bool, (i ^^ j ^^ k) = false →
      ∃ x ∈ D, (x ∈ A ↔ i = true) ∧ (x ∈ B ↔ j = true) ∧ (x ∈ C ↔ k = true) := by
    intro i j k eq
    obtain ⟨x,hx,ax,bx⟩ := h i j
    refine ⟨x,hx,ax,bx,?_⟩
    rw [mem_union,mem_sdiff,mem_sdiff,ax,bx]
    cases i <;> cases j <;> cases k <;> simp_all
  obtain ⟨m,g,a,b,_⟩ := center_three (A := A) (B := B) (C := C) ⟨false,hc⟩ d
  exact ⟨m,g,a,b⟩

end OV01
