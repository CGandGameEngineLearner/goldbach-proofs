import Shells165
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


structure Shift (x y : SatTorus r) (n : N) (a : Lattice r) where
  e : X → X
  meas : Measurable e
  jac : ℝ≥0∞
  changeMeasure : Measure.map e ν = jac • ν
  b : Lattice r
  z : A.Z
  factor : ((A.χ z : ℂ) * weight (F := F) μ x b) * (jac.toReal : ℂ) =
    weight (F := F) μ y a
  move : ∀ t, ∃ m, p t * A.point n a = A.point m b * z.val * p (e t)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem section_center (h : F.Laws) (x : SatTorus r) (z : A.Z) (g : G) :
    A.sectionValue μ x (g*z.val) = (A.χ z : ℂ) * A.sectionValue μ x g := by
  have he := A.section_left μ h x 1 0 z g
  rw [A.comm z]
  simpa [point,A.zero,weight,delta_zero μ h,monomial] using he

include ho in
theorem shift_read (h : F.Laws) (hp : Continuous p) (x y : SatTorus r) (n : N)
    (a : Lattice r) (S : A.Shift μ ν p x y n a) :
    A.intertwine μ ν p x (A.point n a) =
    weight (F := F) μ y a * ∫ t, A.sectionValue μ x (p t) ∂ν := by
  have h₁ (t) : A.sectionValue μ x (p t * A.point n a) =
      ((A.χ S.z : ℂ) * weight (F := F) μ x S.b) * A.sectionValue μ x (p (S.e t)) := by
    obtain ⟨m,hm⟩ := S.move t
    rw [hm,A.section_left μ h]
  unfold intertwine
  simp only [h₁]
  have hm := ((A.section_cont μ ho x).comp hp).aestronglyMeasurable (μ := Measure.map S.e ν)
  rw [integral_const_mul,← integral_map S.meas.aemeasurable (f := fun t => A.sectionValue μ x (p t)) hm,
    S.changeMeasure,integral_smul_measure,Complex.real_smul,← mul_assoc,S.factor]
#print axioms shift_read
