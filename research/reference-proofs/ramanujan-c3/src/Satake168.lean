import Identity168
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

omit [LocallyCompactSpace N] in
theorem section_sum (x : SatTorus r) (b : A.bi) :
    A.sphericalMap μ b x = A.sumOn (A.sectionValue μ x) b.val := by
  rw [sum_read,sphericalMap,LinearMap.comp_apply,Submodule.subtype_apply,
    Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply]
  rfl

theorem section_product (h : F.Laws) (x : SatTorus r) (b : A.bi) (g : G) :
    (∑ q ∈ b.val.support, b.val q • A.sectionValue μ x (g*q.out)) =
    A.sectionValue μ x g * A.sphericalMap μ b x := by
  have e := A.spherical_line μ h x (A.singleBatch b) () g
  rw [A.single_support] at e
  unfold singleBatch at e
  rw [A.batch_transform] at e
  exact e

theorem spherical_mul (h : F.Laws) (b c : A.bi) :
    A.sphericalMap μ (A.convolution b c) = A.sphericalMap μ b * A.sphericalMap μ c := by
  funext x
  rw [Pi.mul_apply,A.section_sum,A.convolution_read _ (A.section_right μ x),
    A.section_sum μ x b,sum_read,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  rw [A.section_product μ h,smul_mul_assoc]

theorem spherical_one (h : F.Laws) : A.sphericalMap μ A.identityKernel = 1 := by
  funext x
  rw [A.section_sum,A.identity_read _ (A.section_right μ x),A.section_one μ h]
  rfl
#print axioms spherical_mul
#print axioms spherical_one
