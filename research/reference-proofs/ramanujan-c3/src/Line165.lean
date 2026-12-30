import Shift165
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


include ho in
theorem integral_line (h : F.Laws) (hp : Continuous p) (x y : SatTorus r)
    (hs : ∀ n a, Nonempty (A.Shift μ ν p x y n a)) (g : G) :
    A.intertwine μ ν p x g =
    A.sectionValue μ y g * ∫ t, A.sectionValue μ x (p t) ∂ν := by
  obtain ⟨n,a,z,k,he⟩ := A.cover g
  rw [show g = A.point n a * z.val * k.val from he,A.section_read,mul_assoc (A.χ z : ℂ)]
  obtain ⟨S⟩ := hs n a
  rw [← A.shift_read μ ho ν p h hp x y n a S]
  unfold intertwine
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [← mul_assoc,A.section_right,← mul_assoc,A.section_center μ h]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem section_one (h : F.Laws) (x : SatTorus r) : A.sectionValue μ x 1 = 1 := by
  have he := A.section_read μ x 1 0 1 1
  simpa [point,A.zero,weight,delta_zero μ h,monomial] using he
#print axioms integral_line
