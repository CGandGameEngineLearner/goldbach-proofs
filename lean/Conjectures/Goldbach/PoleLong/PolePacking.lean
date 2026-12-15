import Conjectures.Goldbach.PoleLong.PoleScale

/-! Linear, instead of quadratic, dependence on the number of separated
points in the peaked part of a double sum. -/
noncomputable section
namespace HeckeShadow.Pole
open Finset

def weight (w t : ℝ) := 2*w^2/(w+t)^2
def primitive (w t : ℝ) := 2*w*t/(w+t)

theorem telescope {w t : ℝ} (hw : 0 < w) (ht : 1 ≤ t) :
    primitive w (t-1) + weight w t ≤ primitive w t := by
  have ht' : 0 ≤ t-1 := by linarith
  have ht₀ : 0 ≤ t := by linarith
  unfold primitive weight
  field_simp
  nlinarith [sq_nonneg w]

theorem one_side {w : ℝ} (hw : 0 < w) (f : ℕ → ℝ) (S : Finset ℕ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |f i - f j|)
    (hpos : ∀ i ∈ S, 1 ≤ f i) (T : ℝ) (ht : 0 ≤ T) (htop : ∀ i ∈ S, f i ≤ T) :
    ∑ i ∈ S, weight w (f i) ≤ primitive w T := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|he
    · rw [he,sum_empty,primitive]; positivity
    obtain ⟨i,hi,him⟩ := S.exists_max_image f he
    have hs := erase_subset i S
    have hle : ∀ j ∈ S.erase i, f j ≤ f i-1 := by
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      have h := hsep i hi j hj (Ne.symm hne)
      rw [abs_of_nonneg (sub_nonneg.mpr (him j hj))] at h
      linarith
    have ht₁ := hpos i hi
    have hb := ih (S.erase i) (erase_ssubset hi)
      (fun _ hx _ hy => hsep _ (hs hx) _ (hs hy)) (fun _ hx => hpos _ (hs hx))
      (f i-1) (by linarith) hle
    rw [← sum_erase_add _ _ hi]
    refine ((add_le_add_left hb _).trans (telescope hw ht₁)).trans ?_
    have hh : 0 < f i := by linarith
    unfold primitive
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (htop i hi) hw.le]

theorem half_line {w : ℝ} (hw : 0 < w) (f : ℕ → ℝ) (S : Finset ℕ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |f i - f j|)
    (hpos : ∀ i ∈ S, 1 ≤ f i) :
    ∑ i ∈ S, weight w (f i) ≤ 2*w := by
  rcases S.eq_empty_or_nonempty with he|he
  · rw [he,sum_empty]; positivity
  obtain ⟨i,hi,him⟩ := S.exists_max_image f he
  have ht : 0 ≤ f i := zero_le_one.trans (hpos i hi)
  refine (one_side hw f S hsep hpos (f i) ht him).trans ?_
  rw [primitive,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg w]

theorem both_sides {w : ℝ} (hw : 0 < w) (f : ℕ → ℝ) (S : Finset ℕ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |f i - f j|)
    (hpos : ∀ i ∈ S, 1 ≤ |f i|) :
    ∑ i ∈ S, weight w |f i| ≤ 4*w := by
  rw [← sum_filter_add_sum_filter_not S (fun i => 0 ≤ f i),show 4*w = 2*w+2*w by ring]
  apply add_le_add
  · refine le_trans (le_of_eq ?_) (half_line hw f (S.filter fun i => 0 ≤ f i)
      (fun _ hx _ hy => hsep _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1) ?_)
    · exact sum_congr rfl fun _ hi => congrArg _ (abs_of_nonneg (mem_filter.mp hi).2)
    · intro i hi
      rw [← abs_of_nonneg (mem_filter.mp hi).2]
      exact hpos _ (mem_filter.mp hi).1
  · refine le_trans (le_of_eq ?_) (half_line hw (fun i => -f i)
      (S.filter fun i => ¬ 0 ≤ f i) ?_ ?_)
    · exact sum_congr rfl fun _ hi => congrArg _ (abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2))
    · intro i hi j hj h
      rw [neg_sub_neg,abs_sub_comm]
      exact hsep _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 h
    · intro i hi
      rw [← abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2)]
      exact hpos _ (mem_filter.mp hi).1

end HeckeShadow.Pole
