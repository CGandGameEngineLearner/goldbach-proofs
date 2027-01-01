import DiagonalSpan138
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

def leftRot : SL := ⟨!![3/5,4/5;-(4/5),3/5],by norm_num [Matrix.det_fin_two]⟩
def rightRot : SL := ⟨!![4/5,-(3/5);3/5,4/5],by norm_num [Matrix.det_fin_two]⟩
def gain : ℂˣ := Units.mk0 (3/4) (by norm_num)

theorem left_ok : leftRot ∈ compactRank := by
  change leftRot.val.conjTranspose * leftRot.val = 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [leftRot,map_ofNat,Matrix.mul_apply,Fin.sum_univ_two]

theorem right_ok : rightRot ∈ compactRank := by
  change rightRot.val.conjTranspose * rightRot.val = 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rightRot,map_ofNat,Matrix.mul_apply,Fin.sum_univ_two]

open Matrix.SpecialLinearGroup in
theorem boost : leftRot * diagonal gain * rightRot = upper (7/12) := by
  have e : diagonal gain = diag2 (gain : ℂ) gain.ne_zero := rfl
  rw [e]
  apply Subtype.ext
  rw [coe_mul,coe_mul,diag2_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [leftRot,rightRot,gain,Matrix.vecMul,dotProduct,Matrix.mul_apply,Fin.sum_univ_two,
      upper,transvection_coe,Matrix.single_apply]

#print axioms boost
#print axioms left_ok
#print axioms right_ok
