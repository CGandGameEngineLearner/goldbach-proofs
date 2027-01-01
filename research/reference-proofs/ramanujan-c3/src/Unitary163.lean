import Global163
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

variable [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def UnitaryLevel (U : A.bi → End ℂ H) : Prop :=
  ∃ (_ : MeasurableSpace G) (_ : BorelSpace G) (μ : Measure G)
    (_ : μ.IsHaarMeasure) (_ : μ.IsInvInvariant)
    (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (π : G →* End ℂ V) (L : H →ₗ[ℂ] V),
    IsUnitaryAction π ∧ (∀ x y, ⟪L x,L y⟫_ℂ = ⟪x,y⟫_ℂ) ∧
    (∀ x k, k ∈ A.K → π k (L x) = L x) ∧
    ∀ b x, L (U b x) = A.applyK π (L x) b

theorem adjoint_of_unitary {U : A.bi → End ℂ H} (h : A.UnitaryLevel U) :
    A.AdjointAction ho hc U := by
  obtain ⟨_,_,μ,_,_,V,_,_,π,L,hu,hi,hk,hl⟩ := h
  intro b
  refine ⟨A.adj ho hc b,A.local_adjoint ho hc b,?_⟩
  intro x
  rw [← hi,← hi x,hl,hl]
  exact A.global_adjoint ho hc μ π (L x) (hk x) hu b
#print axioms adjoint_of_unitary
