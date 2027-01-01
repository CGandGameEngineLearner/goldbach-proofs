import Section165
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

theorem spherical_line (h : F.Laws) (x : SatTorus r) (D : A.Kernel I J) (i : I) (g : G) :
    (∑ j ∈ D.t, D.c i j * A.sectionValue μ x (g * D.g i j)) =
      A.sectionValue μ x g * A.transform D μ i x := by
  obtain ⟨n,a,z,k,hg⟩ := A.cover g
  obtain ⟨σ,hs,ht⟩ := D.left i k k.property
  rw [show g = A.point n a * z.val * k.val from hg,A.section_read,transform,Finset.mul_sum]
  conv => rhs; rw [← hs,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨e,l,hl⟩ := ht j hj
  simp only [Equiv.coe_toEmbedding,e]
  rw [mul_assoc _ k.val,hl,← mul_assoc,A.section_right,A.section_left μ h]
  unfold sectionValue weight
  ring
#print axioms spherical_line
