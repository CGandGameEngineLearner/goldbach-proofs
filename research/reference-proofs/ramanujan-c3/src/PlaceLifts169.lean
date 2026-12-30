import Realize169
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
  (μ : Measure N) [μ.IsHaarMeasure] [LocallyCompactSpace N] {W : Type} [Fintype W] [Group W] (P : WeylAction r W)


variable {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]


variable {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
attribute [local instance] TwoPlaces.add TwoPlaces.ip TwoPlaces.finite

def PlaceLifts (K : Subgroup B) (Z : I → BernsteinOperator B)
    (s : Finset I) (T : I → End ℂ E) (v : E)
    (t : Finset J) (U : J → End ℂ L) (z : L)
    (b : J → A.bi) (O : Set (SatTorus r)) (target : Set (I → ℂ)) : Prop :=
  ∃ (C : A.TwoPlaces K) (w : C.level),
    Nonempty (BatchLift s T v (fun i => C.bernstein (Z i)) w) ∧
    Nonempty (BatchLift t U z (fun j => C.spherical (b j)) w) ∧
    ∀ (x : C.level) (u : I → ℂ) (y : SatTorus r), x ≠ 0 →
      (∀ i, C.bernstein (Z i) x = u i • x) →
      (∀ c, C.spherical c x = A.sphericalMap μ c y • x) →
      P.Good O y → ∃ c ∈ target, ∀ i ∈ s, u i = c i

omit [LocallyCompactSpace N] [IsTopologicalGroup G] [Fintype W] in
theorem central_of_places {K : Subgroup B} {Z : I → BernsteinOperator B}
    {s : Finset I} {T : I → End ℂ E} {v : E} {t : Finset J} {U : J → End ℂ L} {z : L}
    {b : J → A.bi} {O : Set (SatTorus r)} {target : Set (I → ℂ)}
    (hp : A.PlaceLifts μ P K Z s T v t U z b O target) :
    A.CentralLifts μ P s T v t U z b O target := by
  obtain ⟨C,w,hv,hz,hg⟩ := hp
  exact ⟨C.level,_,_,C.finite,w,fun i => C.bernstein (Z i),C.spherical,
    C.unitary_level,C.central_level,fun i j => C.commute _ _,fun i j => C.commute_star _ _,
    fun i c => C.mixed _ _,hv,hz,hg⟩
#print axioms central_of_places
