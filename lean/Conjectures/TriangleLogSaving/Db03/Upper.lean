import Conjectures.TriangleLogSaving.Db03.Defs

open Finset
namespace Dble

theorem upper {p : ℕ} [NeZero p] (R A C : Finset ℕ) (l r : ℕ → ℕ)
    (hu : R = A ∪ C) (hd : Disjoint A C)
    (c : ℕ → ZMod p) (hc : c 0 = 1)
    (clip : ∃ g : ZMod p → ℝ, g 1 = 1 ∧ ∀ x y, |g x + g y| ≤ (fee p (x+y) : ℝ))
    (u v : ℕ → ℝ) (hb : ∀ x ∈ R, u x ∈ Set.Icc (0:ℝ) 1 ∧ v x ∈ Set.Icc (0:ℝ) 1)
    (hz : (∑ x ∈ R, (u x - v x)) = 0 ∧ conserv C l r (fun x => u x - v x)) :
    2 * |(∑ x ∈ A, u x) - ∑ x ∈ A, v x| ≤ (min (2*A.card) (total p C l r c) : ℕ) := by
  let w := fun x => u x - v x
  have hw : ∀ x ∈ R, |w x| ≤ 1 := by
    intro x hx
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := hb x hx
    exact abs_le.mpr ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
  rw [← sum_sub_distrib, Nat.cast_min]
  refine le_min ?_ ?_
  · have he : |∑ x ∈ A, w x| ≤ ∑ _x ∈ A, (1:ℝ) := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun x hx => hw x (by rw [hu]; exact mem_union_left _ hx))
    push_cast
    simpa [w, sum_sub_distrib] using mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨g, hg, hap⟩ := clip
  have e := hz.1
  rw [hu, sum_union hd] at e
  rw [eq_neg_of_add_eq_zero_left e, abs_neg]
  have h := hz.2 (fun t => g (c t))
  rw [hc, hg, mul_one, mul_comm _ (2:ℝ)] at h
  rw [← abs_of_pos (by norm_num : (2:ℝ) > 0), ← abs_mul, ← h, total, Nat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [abs_mul]
  have h1 := hw x (by rw [hu]; exact mem_union_right _ hx)
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hap _ _)

end Dble
