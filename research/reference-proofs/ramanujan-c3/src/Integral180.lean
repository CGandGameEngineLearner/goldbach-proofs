import Stage180
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Polynomial
noncomputable section
variable {K k : Type} [NormedField K] [Field k] [Finite k]
variable [IsUltrametricDist K]
local notation "ν" => NormedField.toAbsoluteValue K

open BoundedContinuousFunction
variable [CompleteSpace K] [IsAlgClosed K] {Y : Type} [TopologicalSpace Y]
namespace Stage
variable (D : Stage Y k K)

def regular (p : PowerSeries k) : Y →ᵇ K :=
  ofNormedAddCommGroup (fun y => D.g y (inc k p)) (D.cont _) 1 (fun y => (D.point y).1.1 p)

theorem regular_mem (p : PowerSeries k) : D.regular p ∈ D.algebra := by
  apply (D.param.chart D.j).closed.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε D.lt
  obtain ⟨f,hf,h⟩ := D.approx ((p.trunc n).map D.j) 0
  refine ⟨f,hf,?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ hn
  apply (BoundedContinuousFunction.norm_le (pow_nonneg (D.pos.le.trans D.ordered) n)).mpr
  intro y
  rw [sub_apply,h,fraction,pow_zero,div_one,eval_map,PowerSeries.eval₂_trunc_eq_sum_range]
  have hy := (D.point y).1.1.error p n
  rw [(D.point y).2] at hy
  exact hy.trans (pow_le_pow_left₀ (norm_nonneg _) (D.point y).1.2.2 _)
#print axioms regular_mem
