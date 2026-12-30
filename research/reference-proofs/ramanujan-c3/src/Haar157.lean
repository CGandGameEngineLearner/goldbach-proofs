import Cosets157
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

namespace Horosphere
variable (F : Horosphere r N) [IsTopologicalGroup N]
theorem fiber_open (a : Lattice r) (q : F.Index) : IsOpen ((F.proj a) ⁻¹' {q}) := by
  by_cases h : q.1 = a
  · rw [F.fiber_eq q h]
    exact (F.op a).preimage (continuous_const.mul continuous_id)
  · have e : (F.proj a) ⁻¹' {q} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro g hg
      exact h (congrArg Sigma.fst (show F.proj a g = q from hg).symm)
    rw [e]
    exact isOpen_empty

variable [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure]

def amp (a : Lattice r) : ℂ := (Real.sqrt (μ.real (F.K a)) : ℂ) * F.phase a

theorem fiber_volume {a : Lattice r} (q : F.Index) (hq : q.1 = a) :
    μ.real ((F.proj a) ⁻¹' {q}) = ‖F.amp μ q.1‖^2 := by
  rw [F.fiber_eq q hq,Measure.real,measure_preimage_mul,hq,amp,norm_mul,F.unit,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt measureReal_nonneg]
  rfl

#print axioms fiber_volume
#print axioms fiber_open
