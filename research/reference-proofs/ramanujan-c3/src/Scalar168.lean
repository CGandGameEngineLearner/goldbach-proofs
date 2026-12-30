import Remove168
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

theorem central_scalar (h : F.Laws) (z : A.Z) :
    A.sphericalMap μ (A.centralTranslate z A.identityKernel) =
    (A.χ z : ℂ) • (1 : SatTorus r → ℂ) := by
  funext x
  rw [A.section_sum,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  change A.sumOn (A.sectionValue μ x) (A.translateCoeff A.identityKernel z.val) = _
  rw [A.translated_sum _ (A.section_right μ x)]
  have he (q : G ⧸ A.K) : A.sectionValue μ x (z.val*q.out) =
      (A.χ z : ℂ) * A.sectionValue μ x q.out := by
    rw [← A.comm z,A.section_center μ h]
  have h₁ : (∑ q ∈ A.identityKernel.val.support, A.identityKernel.val q •
      A.sectionValue μ x q.out) = 1 := by
    rw [← A.sum_read (fun t => A.sectionValue μ x t),A.identity_read _ (A.section_right μ x),
      A.section_one μ h]
  simp only [he,smul_eq_mul,mul_left_comm _ (A.χ z : ℂ)]
  simp only [smul_eq_mul] at h₁
  rw [← Finset.mul_sum,h₁,mul_one]

theorem translate_spherical (h : F.Laws) (z : A.Z) (b : A.bi) :
    A.sphericalMap μ (A.centralTranslate z b) = (A.χ z : ℂ) • A.sphericalMap μ b := by
  rw [← A.central_product,A.spherical_mul μ h,A.central_scalar μ h,smul_mul_assoc,one_mul]
#print axioms translate_spherical
