import Conjectures.Collatz.DriftWeightedBoundary.Base

noncomputable section
namespace DWB
open Finset

variable {S : Finset ℕ} {f : ℕ → ℝ}

/-- Pushing the weights forward preserves the total mass on the union of the two
supports. The positive and negative parts of the resulting change of mass are
therefore equal, and the negative part is supported inside the original set. -/
theorem boundary_error (hf : ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1)
    (g : ℕ → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖∑ x ∈ S, (f x : ℂ) * (g (T x) - g x)‖ ≤ 2 * boundary S f := by
  let R := S ∪ S.image T
  let m := fun y => ∑ x ∈ S.filter (fun x => T x = y), f x
  let n := fun y => if y ∈ S then f y else (0 : ℝ)
  have sub : S ⊆ R := subset_union_left
  have ht : ∀ x ∈ S, T x ∈ R := fun x hx => mem_union_right _ (mem_image_of_mem _ hx)
  have hm : ∑ y ∈ R, m y = ∑ x ∈ S, f x := sum_fiberwise_of_maps_to ht _
  have hn : ∑ y ∈ R, n y = ∑ x ∈ S, f x := by
    calc
      _ = ∑ y ∈ S, n y := (sum_subset sub (fun y _ hy => by simp [n,hy])).symm
      _ = _ := sum_congr rfl fun y hy => by simp [n,hy]
  have hneg : ∑ y ∈ R, max 0 (n y - m y) = boundary S f := by
    calc
      _ = ∑ y ∈ S, max 0 (n y - m y) := by
        symm
        apply sum_subset sub
        intro y _ hy
        have hm0 : 0 ≤ m y := sum_nonneg (fun x hx => (hf x (mem_filter.mp hx).1).2.1)
        rw [show n y = 0 by simp [n,hy], max_eq_left (by linarith : 0 - m y ≤ 0)]
      _ = _ := sum_congr rfl fun y hy => by simp [n,hy,m]
  have hvar : ∑ y ∈ R, |m y - n y| = 2 * boundary S f := by
    have aux (a b : ℝ) : |a - b| = a - b + 2 * max 0 (b - a) := by
      rcases le_total a b with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]; ring
    simp_rw [aux]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,hneg,hm,hn,sub_self,zero_add]
  have hm' : ∑ y ∈ R, (m y : ℂ) * g y = ∑ x ∈ S, (f x : ℂ) * g (T x) := by
    rw [← sum_fiberwise_of_maps_to ht (fun x => (f x : ℂ) * g (T x))]
    apply sum_congr rfl
    intro y _
    dsimp [m]
    rw [Complex.ofReal_sum,sum_mul]
    exact sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])
  have hn' : ∑ y ∈ R, (n y : ℂ) * g y = ∑ x ∈ S, (f x : ℂ) * g x := by
    calc
      _ = ∑ y ∈ S, (n y : ℂ) * g y :=
        (sum_subset sub (fun y _ hy => by simp [n,hy])).symm
      _ = _ := sum_congr rfl fun y hy => by simp [n,hy]
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← hm',← hn',← sum_sub_distrib,← hvar]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum ?_
  intro y _
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg y)

private theorem iterate_shift (k x : ℕ) : X k (T x) = X (k+1) x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg T ih

private theorem iterate_bound (hf : ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1)
    (a : ℕ → ℝ) (ha : ∀ x, |a x| ≤ 1) (k : ℕ) :
    ∑ x ∈ S, f x * a (X k x) ≤ (∑ x ∈ S, f x * a x) + 2 * (k : ℝ) * boundary S f := by
  induction k with
  | zero => simp [X]
  | succ k ih =>
    have hi := boundary_error hf (fun x => (a (X k x) : ℂ))
      (fun x => by rw [Complex.norm_real,Real.norm_eq_abs]; exact ha _)
    have hd : (∑ x ∈ S, f x * (a (X (k+1) x) - a (X k x))) ≤ 2 * boundary S f := by
      apply (le_abs_self _).trans
      rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sum]
      simpa only [iterate_shift,Complex.ofReal_mul,Complex.ofReal_sub] using hi
    simp_rw [mul_sub] at hd
    rw [sum_sub_distrib] at hd
    rw [Nat.cast_succ]
    linarith

/-- Test the pushforward at the indicator of the lower interval. Points from
the shell land there after the chosen number of steps, except for a set counted
by the exceptional bound. -/
theorem shell_bound (hf : ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1) (j : ℕ) :
    ∑ x ∈ shell S j, f x ≤ 2 * ((j : ℝ) + 1) * boundary S f + ((exception j).card : ℝ) := by
  let a := fun x : ℕ => if x < 2^j then (1 : ℝ) else 0
  have hiter := iterate_bound hf a (fun x => by dsimp [a]; split <;> simp) (j+1)
  rw [Nat.cast_succ] at hiter
  have hp : ∀ x ∈ S,
      (if x % 2 = 1 ∧ 2^j ≤ x ∧ x < 2^(j+1) then f x else 0) + f x * a x ≤
      f x * a (X (j+1) x) + if x ∈ exception j then (1 : ℝ) else 0 := by
    intro x hx
    obtain ⟨_,h0,h1⟩ := hf x hx
    apply le_trans (b := if x < 2^(j+1) then f x else 0)
    · have hpow : 2^j ≤ (2:ℕ)^(j+1) := by rw [pow_succ]; omega
      dsimp [a]
      split_ifs <;> simp only [mul_one,mul_zero] <;> first | omega | linarith
    · by_cases h : x < 2^(j+1)
      · by_cases h' : X (j+1) x < 2^j
        · simp [a,h,h',exception,not_le.mpr h']
        · simpa [a,h,h',exception,le_of_not_gt h'] using h1
      · by_cases h' : X (j+1) x < 2^j
        · simpa [a,h,h',exception] using h0
        · simp [a,h,h',exception]
  have hs := sum_le_sum hp
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hs
  have hc := card_le_card (show S.filter (fun x => x ∈ exception j) ⊆ exception j from
    fun x hx => (mem_filter.mp hx).2)
  have hc' : ((S.filter (fun x => x ∈ exception j)).card : ℝ) ≤ ((exception j).card : ℝ) := by
    exact_mod_cast hc
  unfold shell
  linarith

end DWB
end
