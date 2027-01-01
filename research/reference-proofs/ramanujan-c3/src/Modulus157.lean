import Chart157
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
variable (F : Horosphere r N) [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure] [LocallyCompactSpace N]

structure Laws : Prop where
  tor_add : ∀ a u g, (F.tor (a+u)).symm g = (F.tor a).symm ((F.tor u).symm g)
  phase_add : ∀ a u, F.phase (a+u) = F.phase a * F.phase u

def modulus (u : Lattice r) : ℝ :=
  let e := (F.tor u).symm
  let : (μ.map e).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map μ e
  (μ.map e).haarScalarFactor μ

theorem scale (h : F.Laws) (a u : Lattice r) :
    μ.real (F.K (a+u)) = F.modulus μ u * μ.real (F.K a) := by
  let e := (F.tor u).symm
  let : (μ.map e).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map μ e
  have he : (F.K (a+u) : Set N) = e ⁻¹' (F.K a : Set N) := by
    ext g
    change (F.tor (a+u)).symm g ∈ F.D.U ↔ (F.tor a).symm (e g) ∈ F.D.U
    rw [h.tor_add]
  rw [Measure.real,he,← Measure.map_apply (f := ⇑e) e.continuous.measurable (F.op a).measurableSet,
    Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure (μ.map e) μ (F.cmp a).closure,
    ENNReal.toReal_smul]
  rfl

def factor (u : Lattice r) : ℂ := (Real.sqrt (F.modulus μ u) : ℂ) * F.phase u

theorem amp_add (h : F.Laws) (a u : Lattice r) :
    F.amp μ (a+u) = F.factor μ u * F.amp μ a := by
  have hn : 0 ≤ F.modulus μ u := NNReal.coe_nonneg _
  rw [amp,F.scale μ h,Real.sqrt_mul hn,h.phase_add,Complex.ofReal_mul,factor,amp]
  ring

#print axioms scale
#print axioms amp_add
