module

public import EHP.QuarticLinearWeight

@[expose] public section
noncomputable section

namespace EHP

theorem curvedRayKernelBound_antitone (m v w : ℝ) (hm : 0≤m) (hv : 1<v) (hvw : v≤w) :
    curvedRayKernelBound w m ≤ curvedRayKernelBound v m := by
  unfold curvedRayKernelBound
  gcongr

/-- The geometric majorant of the linear series works for all reciprocal
degrees at most one quarter. -/
theorem large_curved_linear_square (x s : ℝ) (hx : x≤1/4) (hs : 5/2≤s) :
    Summable (fun q => (curvedLinearWeight x s q)^2) ∧
    (∑' q, (curvedLinearWeight x s q)^2) ≤ (8/5:ℝ)^2 := by
  have hs₀ : 0≤s := by linarith
  obtain ⟨hh,hS⟩ := quartic_linear_square_bound s (by linarith)
  have hweight (q : ℕ) : curvedLinearWeight x s q ≤ curvedLinearWeight (1/4) s q := by
    unfold curvedLinearWeight
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs₀ _)
    apply curvedRayKernelBound_antitone
    · positivity
    · linarith [Nat.cast_nonneg (α:=ℝ) q]
    · linarith
  have hpoint (q : ℕ) := pow_le_pow_left₀ (curvedLinearWeight_nonneg x s (by linarith) hs₀ q)
    (hweight q) 2
  have h := Summable.of_nonneg_of_le (fun q => sq_nonneg (curvedLinearWeight x s q)) hpoint hh
  exact ⟨h,(h.tsum_le_tsum hpoint hh).trans hS⟩

end EHP
