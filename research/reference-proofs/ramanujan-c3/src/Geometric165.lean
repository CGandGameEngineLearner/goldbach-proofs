import Integral165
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

variable [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure] [LocallyCompactSpace N]

def shellMass (c z : ℂ) (n : ℕ) : ℂ := (if n = 0 then 1-c else 0) + c*z^n

theorem shell_series (c z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (shellMass c z) ((1-c) + c*(1-z)⁻¹) :=
  (hasSum_ite_eq 0 (1-c)).add ((hasSum_geometric_of_norm_lt_one hz).mul_left c)

theorem shell_nonzero (c z : ℂ) (hc : ‖1-c‖ ≤ 1) (hz : ‖z‖ < 1) :
    (∑' n, shellMass c z n) ≠ 0 := by
  rw [(shell_series c z hz).tsum_eq]
  have ht : 1-z ≠ 0 := sub_ne_zero.mpr (fun e => by rw [← e,norm_one] at hz;exact lt_irrefl _ hz)
  intro h
  have e : (1-c)*z = 1 := by
    have hh := congrArg (fun t => t*(1-z)) h
    change (1-c+c*(1-z)⁻¹)*(1-z) = 0*(1-z) at hh
    rw [add_mul,mul_assoc,inv_mul_cancel₀ ht,mul_one,zero_mul] at hh
    linear_combination -hh
  have hl : ‖(1-c)*z‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) hc) hz
  rw [e,norm_one] at hl
  exact lt_irrefl _ hl
#print axioms shell_nonzero
