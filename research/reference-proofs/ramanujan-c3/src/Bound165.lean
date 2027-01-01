import Pull165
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

omit [LocallyCompactSpace N] in
include ho in
theorem section_cont (x : SatTorus r) : Continuous (A.sectionValue μ x) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  apply (continuousAt_const (y := A.sectionValue μ x g)).congr_of_eventuallyEq
  have h : ∀ᶠ t in 𝓝 g, g⁻¹*t ∈ A.K :=
    (ho.preimage (continuous_const.mul continuous_id : Continuous (fun t => g⁻¹*t))).mem_nhds
      (by change g⁻¹*g ∈ A.K; simp)
  filter_upwards [h] with t ht
  simpa using (A.section_right μ x g ⟨_,ht⟩)

include ho hc in
theorem section_bound (h : F.Laws) (x : SatTorus r) (g : G) :
    ∃ C : ℝ, ∀ t : G, ‖A.sectionValue μ x (t*g)‖ ≤ C * ‖A.sectionValue μ x t‖ := by
  have ht : Continuous (fun k => ‖A.sectionValue μ x (k*g)‖) :=
    ((A.section_cont μ ho x).comp (continuous_id.mul continuous_const)).norm
  obtain ⟨C,hC⟩ := hc.bddAbove_image ht.continuousOn
  refine ⟨C,fun t => ?_⟩
  obtain ⟨n,a,z,k,he⟩ := A.cover t
  rw [show t = A.point n a * z.val * k.val from he,mul_assoc _ k.val,
    A.section_left μ h,A.section_read,norm_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC (mem_image_of_mem _ k.property)) (norm_nonneg _)
#print axioms section_bound
