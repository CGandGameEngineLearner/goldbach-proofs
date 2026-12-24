import Conjectures.TriangleLogSaving.Ny04.Complete

namespace XFour
open Finset

private lemma dominates {P : Finset ℕ} (d m : ℕ → ℝ) (pos : ∀ x ∈ P, 0 < m x) :
    ∃ k : ℝ, ∀ x ∈ P, |d x| < k * m x := by
  refine ⟨1 + ∑ x ∈ P, |d x| / m x, ?_⟩
  intro x hx
  apply (div_lt_iff₀ (pos x hx)).mp
  have hle : |d x| / m x ≤ ∑ y ∈ P, |d y| / m y :=
    single_le_sum (f := fun y => |d y| / m y)
      (fun y hy => div_nonneg (abs_nonneg _) (pos y hy).le) hx
  exact lt_of_le_of_lt hle (lt_add_of_pos_left _ one_pos)

/- The signed scores prescribed by s are realized by a vector d.  A large
   enough multiple of the positive bisector m dominates |d| pointwise.
   Adding and subtracting d then flips precisely the prescribed scores. -/
lemma combine (E T : Finset ℕ) (s m : ℕ → ℝ)
    (ne : ∃ i ∈ I, s i ≠ 0)
    (supp : ∀ i ∈ (I \ E) \ T, s i = 0)
    (ann : ∀ j ∈ I, j ∉ D → (∑ i ∈ I, (adj j i : ℝ) * s i) = 0)
    (pos : ∀ x ∈ D, 0 < m x) (half : ∀ i ∈ T, sc m (r i) = 0) :
    ∃ w v : ℕ → ℝ, hit E w v ∧ ∀ l ∈ (I \ E) \ T, sc w (r l) = sc v (r l) := by
  obtain ⟨d,hd⟩ := realize s ann
  obtain ⟨k,large⟩ := dominates d m pos
  let w := fun x => k * m x + 1 * d x
  let v := fun x => k * m x + (-1) * d x
  have hs (b : ℝ) (i : ℕ) (hi : i ∈ I) :
      sc (fun x => k * m x + b * d x) (r i) = k * sc m (r i) + b * s i := by
    rw [← hd i hi]
    unfold sc
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    split <;> ring
  have hw (i : ℕ) (hi : i ∈ I) : sc w (r i) = k * sc m (r i) + 1 * s i := hs 1 i hi
  have hv (i : ℕ) (hi : i ∈ I) : sc v (r i) = k * sc m (r i) + (-1) * s i := hs (-1) i hi
  have eq (l : ℕ) (hl : l ∈ (I \ E) \ T) : sc w (r l) = sc v (r l) := by
    have li := (mem_sdiff.mp (mem_sdiff.mp hl).1).1
    rw [hw l li,hv l li,supp l hl]
    ring
  refine ⟨w,v,⟨?_,?_,?_,?_⟩,eq⟩
  · intro x hx
    dsimp [w]
    linarith only [(abs_lt.mp (large x hx)).1]
  · intro x hx
    dsimp [v]
    linarith only [(abs_lt.mp (large x hx)).2]
  · intro heq
    obtain ⟨i,hi,hn⟩ := ne
    apply hn
    have h : sc w (r i) = sc v (r i) := by
      unfold sc
      exact sum_congr rfl (fun x hx => by rw [heq x hx])
    rw [hw i hi,hv i hi] at h
    linarith only [h]
  · intro i hi
    by_cases ht : i ∈ T
    · have hI := (mem_sdiff.mp hi).1
      rw [hw i hI,hv i hI,half i ht]
      ring
    · rw [eq i (mem_sdiff.mpr ⟨hi,ht⟩)]

end XFour
