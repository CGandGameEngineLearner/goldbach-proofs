import Labels160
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

def monomial (x : SatTorus r) (a : Lattice r) : ℂ := ∏ i, (x i : ℂ) ^ a i

namespace Iw
variable (A : Iw F G) (D : A.Kernel I J)
  [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure]

def transform (i : I) (x : SatTorus r) := ∑ j ∈ D.t,
  D.c i j * (A.χ (A.parts (D.g i j)).z : ℂ) *
    ((Real.sqrt (F.modulus μ (A.parts (D.g i j)).a) : ℂ) * monomial x (A.parts (D.g i j)).a)

theorem transform_phase {y : SatTorus r} (hy : F.phase = monomial y) (i : I) :
    A.satake D μ i = A.transform D μ i y := by
  simp only [satake,transform,Horosphere.factor,hy]

#print axioms transform_phase
