import Conjectures.Collatz.InverseOffsetComparison.Base

noncomputable section
open Finset
namespace IOC

/- The window is proportional to the square root of k+1. Its relative
   width pays half the error budget, while the remaining errors decay
   at least as fast as the reciprocal of that square root. -/
theorem threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ w : ℕ, 0 < w ∧
      4 * (108 / (w:ℝ)) + 2 * (k:ℝ) * (108 / (w:ℝ)) ^ 3 +
        2 * ((6*w+1:ℕ):ℝ) / Real.sqrt ((k:ℝ)+1) ≤ ε := by
  let δ := ε/24
  let A := 432/δ + 2 * (108/δ)^3 + 14
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK⟩ := exists_nat_gt ((A/(ε/2))^2)
  refine ⟨K, fun k hk => ?_⟩
  let t := Real.sqrt ((k:ℝ)+1)
  have ht : 0 < t := by unfold t; positivity
  have ht2 : t^2 = (k:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hA : A/t ≤ ε/2 := by
    have hK' : (K:ℝ) ≤ k := by exact_mod_cast hk
    have ha : A / (ε/2) ≤ t := Real.le_sqrt_of_sq_le (by linarith only [hK,hK'])
    rw [div_le_iff₀ ht]
    rw [div_le_iff₀ (by positivity), mul_comm t] at ha
    exact ha
  let w := ⌈δ*t⌉₊
  have lo : δ*t ≤ (w:ℝ) := Nat.le_ceil _
  have hi : (w:ℝ) < δ*t+1 := Nat.ceil_lt_add_one (by positivity)
  have hw : (0 : ℝ) < w := (mul_pos hd ht).trans_le lo
  refine ⟨w,by exact_mod_cast hw,?_⟩
  push_cast
  change 4 * (108 / (w:ℝ)) + 2 * (k:ℝ) * (108 / (w:ℝ)) ^ 3 +
      2 * (6*(w:ℝ)+1) / t ≤ ε
  calc
    _ ≤ 4 * (108 / (δ*t)) + 2 * t^2 * (108 / (δ*t))^3 + 2 * (6*(δ*t+1)+1)/t := by
      have hkt : (k:ℝ) ≤ t^2 := by linarith only [ht2]
      gcongr
    _ = A/t + 12*δ := by unfold A; field_simp; ring
    _ ≤ ε := by unfold δ at *; linarith only [hA]

end IOC
end
