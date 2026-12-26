import Conjectures.TriangleLogSaving.Pa05.OV.Complete

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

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
lemma combine {T : Finset ℕ} (ti : T ⊆ I) (ne : T.Nonempty) (s m : ℕ → ℝ)
    (supp : ∀ i ∈ I, s i ≠ 0 ↔ i ∈ T)
    (ann : ∀ j ∈ I, j ∉ D → (∑ i ∈ I, (adj j i : ℝ) * s i) = 0)
    (pos : ∀ x ∈ D, 0 < m x) (half : ∀ i ∈ T, sc m (r i) = 0) :
    ∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x) ∧ (∀ x ∈ D, 0 < v x) ∧
      (∀ i ∈ I, sc w (r i)^2 = sc v (r i)^2) ∧ (¬ ∀ x ∈ D, w x = v x) ∧
      (I.filter fun i => sc w (r i) ≠ sc v (r i)) = T := by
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
  have diff (i : ℕ) (hi : i ∈ I) : sc w (r i) ≠ sc v (r i) ↔ i ∈ T := by
    rw [← supp i hi,hw i hi,hv i hi]
    constructor
    · intro h hz
      apply h
      rw [hz]
      ring
    · intro h he
      apply h
      linarith only [he]
  refine ⟨w,v,?_,?_,?_,?_,?_⟩
  · intro x hx
    dsimp [w]
    linarith only [(abs_lt.mp (large x hx)).1]
  · intro x hx
    dsimp [v]
    linarith only [(abs_lt.mp (large x hx)).2]
  · intro i hi
    rw [hw i hi,hv i hi]
    by_cases ht : i ∈ T
    · rw [half i ht]
      ring
    · have hz : s i = 0 := not_ne_iff.mp (mt (supp i hi).mp ht)
      rw [hz]
      ring
  · intro heq
    obtain ⟨i,hi⟩ := ne
    apply (diff i (ti hi)).mpr hi
    unfold sc
    exact sum_congr rfl (fun x hx => by rw [heq x hx])
  · ext i
    rw [mem_filter]
    exact ⟨fun h => (diff i h.1).mp h.2, fun h => ⟨ti h,(diff i (ti h)).mpr h⟩⟩

end XFour
