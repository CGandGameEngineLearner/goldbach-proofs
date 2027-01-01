import Avoid180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section
variable {K k : Type} [NormedField K] [Field k] [Finite k]
variable [IsUltrametricDist K]
local notation "ν" => NormedField.toAbsoluteValue K

theorem eval_bound (p : K[X]) (u : K) :
    ‖p.eval u‖ ≤ gaussNorm ν ‖u‖ p := by
  rw [eval_eq_sum,Polynomial.sum_def]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (gaussNorm_nonneg ν p (norm_nonneg u))
  intro i _
  rw [norm_mul,norm_pow]
  exact le_gaussNorm ν p (norm_nonneg u) i

theorem linear_max (u z : K) (h : ‖u‖ ≤ ‖u-z‖) :
    ‖(X - C z).eval u‖ = gaussNorm ν ‖u‖ (X - C z) := by
  apply le_antisymm (eval_bound _ _)
  have hz : ‖z‖ ≤ ‖u - z‖ := by
    have hl := IsUltrametricDist.norm_add_le_max u (-(u-z))
    rw [← sub_eq_add_neg,sub_sub_cancel,norm_neg] at hl
    exact hl.trans (max_le h le_rfl)
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm ν ‖u‖ (X - C z)
  rw [hi,eval_sub,eval_X,eval_C,coeff_sub,coeff_X,coeff_C]
  change ‖(if 1 = i then (1 : K) else 0) - (if i = 0 then z else 0)‖ * _ ≤ _
  by_cases h0 : i = 0
  · simpa [h0]
  by_cases h1 : 1 = i
  · simpa [← h1]
  simp [h0,h1]
#print axioms linear_max
