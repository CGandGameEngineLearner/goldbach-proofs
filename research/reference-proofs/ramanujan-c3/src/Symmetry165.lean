import Root165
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

variable {W : Type} [Group W] (P : WeylAction r W)
include ho hc in
theorem symmetric_of_rank_one (h : F.Laws) (hm : P.MonomialAction)
    (hr : A.RankOneCharts μ P) : A.Symmetric ho hc μ P := by
  obtain ⟨S,hS,hR⟩ := hr
  intro a w
  have hw : w ∈ Subgroup.closure S := by rw [hS];trivial
  induction hw using Subgroup.closure_induction with
  | mem w hw => exact A.root_symmetry μ ho hc P h hm w (hR w hw) _
  | one => intro x;rw [P.one]
  | mul u v _ _ hu hv => intro x;rw [P.mul,hu,hv]
  | inv u _ hu =>
    intro x
    have e := hu (P.act u⁻¹ x)
    rw [← P.mul,mul_inv_cancel,P.one] at e
    exact e.symm
#print axioms symmetric_of_rank_one
