import Bound165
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

variable [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (ν : Measure X) (p : X → G)

def intertwine (x : SatTorus r) (g : G) : ℂ :=
  ∫ t, A.sectionValue μ x (p t * g) ∂ν

include ho hc in
theorem translate_integrable (h : F.Laws) (hp : Continuous p) (x : SatTorus r)
    (hi : Integrable (fun t => A.sectionValue μ x (p t)) ν) (g : G) :
    Integrable (fun t => A.sectionValue μ x (p t * g)) ν := by
  obtain ⟨C,hC⟩ := A.section_bound μ ho hc h x g
  apply (hi.norm.const_mul C).mono'
  · exact ((A.section_cont μ ho x).comp (hp.mul continuous_const)).aestronglyMeasurable
  · exact Eventually.of_forall fun t => hC (p t)

include ho hc in
theorem intertwine_hecke (h : F.Laws) (hp : Continuous p) (x : SatTorus r)
    (hi : Integrable (fun t => A.sectionValue μ x (p t)) ν)
    (D : A.Kernel I J) (i : I) :
    (∑ j ∈ D.t, D.c i j * A.intertwine μ ν p x (D.g i j)) =
      A.intertwine μ ν p x 1 * A.transform D μ i x := by
  simp only [intertwine,mul_one,← integral_const_mul,← integral_mul_const]
  rw [← integral_finsetSum D.t (fun j _ =>
    (A.translate_integrable μ ho hc ν p h hp x hi (D.g i j)).const_mul (D.c i j))]
  exact integral_congr_ae (Eventually.of_forall fun t => A.spherical_line μ h x D i (p t))
#print axioms intertwine_hecke
