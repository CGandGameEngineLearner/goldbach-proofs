import CircleMul138
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix.SpecialLinearGroup
theorem reflect_pair :
    (upper 1 * lower (-1) * upper 1) ∈ compactRank ∧
    (upper (-1) * lower 1 * upper (-1)) ∈ compactRank := by
  constructor <;> unfold compactRank <;> simp only [Set.mem_ofPred_eq,coe_mul] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [upper,lower,transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply]

theorem lower_circle (m : ℕ) (t : ℂ) : ev m (lower t) ∈ circleSpan m := by
  rw [flipRoot]
  exact circle_mul (circle_mul (circle_mem _ reflect_pair.1) (upper_circle _ _))
    (circle_mem _ reflect_pair.2)

theorem full_circle (m : ℕ) (s : SL) : ev m s ∈ circleSpan m := by
  obtain ⟨a,x,y,z,rfl⟩ := short_word s
  exact circle_mul (lower_circle _ _) (circle_mul (circle_mul (upper_circle _ _)
    (lower_circle _ _)) (upper_circle _ _))

#print axioms full_circle
