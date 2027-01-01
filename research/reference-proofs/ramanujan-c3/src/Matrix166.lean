import Range166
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

namespace Iw
variable (A : Iw F G)

attribute [local instance] Gauge.norm Gauge.ultra
namespace Gauge
variable {A : Iw F G} (R : A.Gauge)

theorem tor_bound (a : Lattice r) (i j : Fin R.d) :
    ‖R.ρ (A.t a) i j‖ ≤ R.q ^ R.top a := by
  have e : R.ρ (A.t a) = Matrix.diagonal (R.diag a 1) := by simpa using R.tor a 1
  rw [e]
  by_cases he : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq,R.size,map_one,toAdd_one,add_zero]
    exact zpow_le_zpow_right₀ R.large.le (R.le_top a i)
  · rw [Matrix.diagonal_apply_ne _ he,norm_zero]
    exact zpow_nonneg (zero_le_one.trans R.large.le) _

theorem double_bound (a : Lattice r) (k l : A.K) (i j : Fin R.d) :
    ‖R.ρ (k.val * A.t a * l.val) i j‖ ≤ R.q ^ R.top a := by
  have hp := zpow_nonneg (zero_le_one.trans R.large.le) (R.top a)
  have h := entries_mul zero_le_one hp (R.integral k k.property) (R.tor_bound a)
  rw [one_mul] at h
  have e := entries_mul hp zero_le_one h (R.integral l l.property) i j
  rw [mul_one] at e
  rw [map_mul,map_mul]
  exact e
#print axioms double_bound
