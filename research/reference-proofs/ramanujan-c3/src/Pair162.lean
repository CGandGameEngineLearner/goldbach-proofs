import UnitApprox162
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {G : Type} [Group G] {F : Horosphere r N}

theorem adj_error (a b : ℂ) (u w v : E) (h : ⟪u,v⟫_ℂ = ⟪v,w⟫_ℂ) :
    ‖b - star a‖ * ‖v‖^2 ≤ ‖u - a • v‖ * ‖v‖ + ‖v‖ * ‖w - b • v‖ := by
  have he : (b - star a) * ⟪v,v⟫_ℂ =
      ⟪u - a • v,v⟫_ℂ - ⟪v,w - b • v⟫_ℂ := by
    rw [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,h]
    change (b - star a) * _ = (_ - star a * _) - _
    ring
  have hn := norm_sub_le ⟪u - a • v,v⟫_ℂ ⟪v,w - b • v⟫_ℂ
  rw [← he,norm_mul,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hn
  exact hn.trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

theorem norm_error (T : Bool → End ℂ E) (d : Bool → ℂ) (v : E) {η : ℝ} (hp : 0 < η)
    (h : residual Finset.univ T d v < (η/3)^2 * ‖v‖^2) (i : Bool) :
    ‖T i v - d i • v‖ < (η/3) * ‖v‖ := by
  have h1 : ‖T i v - d i • v‖^2 ≤ residual Finset.univ T d v :=
    Finset.single_le_sum (f := fun j => ‖T j v - d j • v‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [mul_pow];exact h1.trans_lt h)

#print axioms adj_error
#print axioms norm_error
