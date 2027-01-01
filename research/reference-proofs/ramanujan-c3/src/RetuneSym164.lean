import Retune164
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

variable [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure] {W : Type} [Group W] (P : WeylAction r W)
theorem retune_symmetric (y : SatTorus r) (hu : dualStar y = y)
    (h : A.Symmetric ho hc μ P) : (A.retune y hu).Symmetric ho hc μ P := by
  intro a w x
  have e : (A.retune y hu).charFn ho hc a = A.charFn ho hc a := by
    apply Subtype.ext
    apply Finsupp.ext
    intro q
    have hq := ((A.retune y hu).cosets_iff ho hc a q).trans (A.cosets_iff ho hc a q).symm
    refine ((A.retune y hu).char_apply ho hc a q).trans (Eq.trans ?_ (A.char_apply ho hc a q).symm)
    by_cases hq' : q ∈ A.cosets ho hc a
    · exact (ite_eq_left (hq.mpr hq')).trans (ite_eq_left hq').symm
    · exact (ite_eq_right (mt hq.mp hq')).trans (ite_eq_right hq').symm
  rw [e,A.retune_map y hu μ]
  exact h a w x
#print axioms retune_symmetric
