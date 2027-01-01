import Haar157
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

abbrev CountingSpace (Q : Type) := ↥(lp (fun _ : Q => ℂ) 2)
def axis (q : Q) : CountingSpace Q := lp.single 2 q (1 : ℂ)
def readAxis : CountingSpace Q →ₗ[ℂ] (Q → ℂ) where
  toFun x := x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem axis_read (p q : Q) : readAxis (axis p) q = if p = q then 1 else 0 := by
  change (axis p).val q = _
  simp [axis,lp.single_apply,Pi.single_apply,eq_comm]

theorem axis_orth (p q : Q) (hp : p ≠ q) : ⟪axis p,axis q⟫_ℂ = 0 := by
  rw [axis,axis,lp.inner_single_left,lp.single_apply,Pi.single_eq_of_ne hp,inner_zero_right]

theorem axis_unit (p : Q) : ‖axis p‖ = 1 := by
  rw [axis,lp.norm_single (by norm_num : (0:ℝ≥0∞) < 2),norm_one]

#print axioms axis_read
#print axioms axis_orth
#print axioms axis_unit
