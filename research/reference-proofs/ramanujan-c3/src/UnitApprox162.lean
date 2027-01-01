import Rephase162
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
  (μ : Measure N) [μ.IsHaarMeasure] [LocallyCompactSpace N]

theorem unit_approx [Fintype I] (b : I → A.bi) (h : F.Laws)
    (x : SatTorus r) (hx : dualStar x = x) (η : ℝ) (hp : 0 < η) :
    ∃ v, residual Finset.univ (A.operator ho hc (A.fromBatch b))
      (fun i => A.sphericalMap μ (b i) x) v < (η/3)^2 * ‖v‖^2 := by
  let R := F.rephase x hx
  let D := A.fromBatch b
  let Y := A.spherical ho hc D μ Finset.univ
  let S : R.SphericalSum μ Finset.univ (A.operator ho hc D)
      (fun i => A.sphericalMap μ (b i) x) :=
    { J := Y.J, t := Y.t, u := Y.u, n := Y.n, c := Y.c
      value := by
        intro i _
        rw [← A.batch_transform μ b i]
        rfl
      act := Y.act }
  have ha : PacketData Finset.univ (A.operator ho hc D)
      (fun i => A.sphericalMap μ (b i) x) (fun _ => True) :=
    ⟨r,N,R.Index,_,_,_,R.chart μ,R.exhaust μ,⟨R.expansion μ (F.rephase_laws x hx h) S⟩,
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => trivial⟩
  obtain ⟨B⟩ := packets_to_boxes ha
  obtain ⟨v,_,hv⟩ := box_approx B hp
  exact ⟨v,hv⟩

#print axioms unit_approx
