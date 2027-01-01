import Stable161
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
variable (A : Iw F G) [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

variable [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure] {W : Type} [Fintype W] [Group W] (P : WeylAction r W)


theorem stable_of_adjoint (hm : P.MonomialAction) (h : A.CartanBound P)
    (hs : A.Symmetric ho hc μ P) (x : SatTorus r) (adj : A.bi → A.bi)
    (ha : ∀ b y, A.sphericalMap μ (adj b) y = star (A.sphericalMap μ b (dualStar y)))
    (hu : ∀ b, A.sphericalMap μ (adj b) x = star (A.sphericalMap μ b x)) :
    P.Stable x := by
  apply A.stable_of_eval ho hc μ P hm h hs x
  intro b
  exact star_injective ((ha b x).symm.trans (hu b))

#print axioms stable_of_adjoint
