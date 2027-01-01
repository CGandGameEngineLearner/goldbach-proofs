import Axes157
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
  (μ : Measure N) [μ.IsHaarMeasure]

def chart : Chart r N F.Index (CountingSpace F.Index) where
  μ := μ
  ht := Sigma.fst
  proj := F.proj
  rep := F.rep
  level _ _ := rfl
  section_eq := F.section_eq
  amp := fun q => F.amp μ q.1
  fiber := fun _ q h => F.fiber_volume μ q h
  meas := fun a q => (F.fiber_open a q).measurableSet
  axis := axis
  read := readAxis
  inj := fun _ _ h => lp.ext h
  at_axis := axis_read
  orth := axis_orth
  unit := axis_unit

def exhaust : Exhaust (F.chart μ) where
  H := F.D.level
  compact := F.D.compact
  big := F.D.covers
  mass k := ENNReal.toReal_pos
    ((F.D.opened k).measure_pos μ ⟨1,(F.D.level k).one_mem⟩).ne'
    ((F.D.compact k).measure_lt_top (μ := μ)).ne
  openFiber := F.fiber_open
  stabilizer a := ⟨F.K a,F.cmp a,fun g h e => (F.same a g h).mp e⟩

#print axioms chart
#print axioms exhaust
