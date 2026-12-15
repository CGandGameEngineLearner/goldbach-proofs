import Conjectures.Goldbach.PoleLong.EvenEndpoint

/-! Replace the trigonometric test with averages of the actual coefficients
at even powers of primes. The estimate below costs no factor of the width. -/
noncomputable section
namespace HeckeShadow.EvenKernel
open Finset

def powerMean (n k : ℕ) : ℝ :=
  (∑ p ∈ central n, (coeffTau (p^(2*k)):ℝ) / ((p^(2*k):ℕ):ℝ)^(11/2:ℝ)) /
    (central n).card

theorem power_eq (n k : ℕ) :
    powerMean n k = (∑ p ∈ central n, DeltaMean.a (p^(2*k))) / (central n).card := by
  unfold powerMean
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have h : 0 < p := (mem_filter.mp hp).2.pos
  rw [coeffTau_eq (pow_pos h _)]
  rfl

theorem difference (n k : ℕ) :
    mode n (k+1) / (central n).card = (powerMean n (k+1) - powerMean n k) / 2 := by
  rw [power_eq, power_eq, mode_arithmetic, ← sub_div, ← sum_sub_distrib,
    div_right_comm _ _ 2, sum_div _ _ 2]
  congr 1

theorem power_bound (n M : ℕ) :
    ∑ k ∈ Icc 2 M, (mode n k / (central n).card)^2 ≤
      ∑ k ∈ Icc 1 M, (powerMean n k)^2 := by
  let T := Icc 2 M
  let f := fun k => (powerMean n k)^2
  have sub : T ⊆ Icc 1 M := by
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨by omega,hu⟩
  have sub' : T.image (fun k => k-1) ⊆ Icc 1 M := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun k : ℕ => k-1) T := by
    intro i hi j hj h
    have h₁ := (mem_Icc.mp hi).1
    have h₂ := (mem_Icc.mp hj).1
    dsimp at h
    omega
  have h₁ := sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => sq_nonneg _)
  have h₂ := sum_le_sum_of_subset_of_nonneg (f:=f) sub' (fun _ _ _ => sq_nonneg _)
  rw [sum_image hinj] at h₂
  calc
    _ ≤ ∑ k ∈ T, (f k + f (k-1)) / 2 := by
      refine sum_le_sum fun k hk => ?_
      have hl := (mem_Icc.mp hk).1
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [Nat.succ_eq_add_one, difference, Nat.add_sub_cancel]
      unfold f
      nlinarith [sq_nonneg (powerMean n (j+1) + powerMean n j)]
    _ ≤ _ := by
      rw [← sum_div, sum_add_distrib]
      change _ ≤ ∑ k ∈ Icc 1 M, f k
      linarith only [h₁,h₂]

end HeckeShadow.EvenKernel
