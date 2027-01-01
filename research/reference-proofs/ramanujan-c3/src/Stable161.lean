import Separate161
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


theorem stable_of_eval (hm : P.MonomialAction) (h : A.CartanBound P)
    (hs : A.Symmetric ho hc μ P) (x : SatTorus r)
    (he : ∀ b, A.sphericalMap μ b (dualStar x) = A.sphericalMap μ b x) :
    P.Stable x := by
  have ht := A.triangular ho hc μ P h hs
  obtain ⟨w,hw⟩ := P.separate x (dualStar x) (by
    intro f _
    obtain ⟨b,hb⟩ := P.test_mem hm (dualStar x) f (P.span_orbits ht)
    have e := he b
    rw [hb,P.test_zero] at e
    exact e.symm)
  exact ⟨w,hw.symm⟩

#print axioms stable_of_eval
