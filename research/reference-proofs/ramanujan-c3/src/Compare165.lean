import Line165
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


include ho hc in
theorem compare_transform (h : F.Laws) (hp : Continuous p) (x y : SatTorus r)
    (hs : ∀ n a, Nonempty (A.Shift μ ν p x y n a))
    {c z : ℂ} (hc' : ‖1-c‖ ≤ 1) (hz : ‖z‖ < 1)
    (S : Shells ν (fun t => A.sectionValue μ x (p t)) c z)
    (D : A.Kernel I J) (i : I) : A.transform D μ i y = A.transform D μ i x := by
  obtain ⟨hi,hn⟩ := shells_integral ν S hc' hz
  have e := A.intertwine_hecke μ ho hc ν p h hp x hi D i
  simp only [A.integral_line μ ho ν p h hp x y hs,A.section_one μ h,one_mul] at e
  have hy := A.spherical_line μ h y D i 1
  simp only [one_mul,A.section_one μ h] at hy
  rw [← hy]
  apply mul_right_cancel₀ hn
  rw [Finset.sum_mul,mul_comm (A.transform D μ i x)]
  simp only [mul_assoc]
  exact e
#print axioms compare_transform
