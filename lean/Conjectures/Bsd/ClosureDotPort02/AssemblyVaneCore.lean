import Conjectures.Bsd.ClosureHwCelltestsRadial.Part1
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window Filter MeasureTheory Real
open scoped Topology

def axis (θ:ℝ) (n:ℤ) (z:ℝ×ℝ) := (rot (n*θ) z).1
theorem axis_continuous (θ:ℝ) (n:ℤ) : Continuous (axis θ n) := by
  change Continuous (fun z : ℝ×ℝ => Real.cos ((n:ℝ)*θ)*z.1 + Real.sin ((n:ℝ)*θ)*z.2)
  have hfst : Continuous (fun z : ℝ×ℝ => z.1) := continuous_fst
  have hsnd : Continuous (fun z : ℝ×ℝ => z.2) := continuous_snd
  have hc : Continuous (fun z : ℝ×ℝ => Real.cos ((n:ℝ)*θ)*z.1) := hfst.const_mul _
  have hs : Continuous (fun z : ℝ×ℝ => Real.sin ((n:ℝ)*θ)*z.2) := hsnd.const_mul _
  exact hc.add hs
theorem axis_measurable (θ:ℝ) (n:ℤ) : Measurable (axis θ n) := (axis_continuous θ n).measurable
structure Vane (θ:ℝ) where
  μ : Measure (ℝ×ℝ)
  projects : ∀ n,MeasurePreserving (axis θ n) μ gauss
namespace Vane
variable {θ:ℝ} (R:Vane θ)
instance : IsProbabilityMeasure R.μ where
  measure_univ := by
    have h := (R.projects 0).measure_preimage (s:=Set.univ) .univ
    simpa using h

theorem int_sq (n:ℤ) : ∫ z,(axis θ n z)^2 ∂R.μ=2 :=
  (int_map (R.projects n) (fun v=>v^2) (by fun_prop)).trans gauss_sq
theorem intable_sq (n:ℤ) : Integrable (fun z=>(axis θ n z)^2) R.μ :=
  (R.projects n).integrable_comp_of_integrable gauss_intable_sq
theorem intable_abs (n:ℤ) : Integrable (fun z=>|axis θ n z|) R.μ :=
  (R.projects n).integrable_comp_of_integrable gauss_intable.abs
end Vane
end OAI.NumberTheory.RankCircuits.Assembly
