import Pair173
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

attribute [local instance] FourthWindow.groupX FourthWindow.topX FourthWindow.tgX
  FourthWindow.measX FourthWindow.ct FourthWindow.mc FourthWindow.inv
  FourthWindow.groupY FourthWindow.topY FourthWindow.nonarch FourthWindow.sep

def PlaceTensors (K : Subgroup B) (Z : I → BernsteinOperator B)
    (s : Finset I) (T : I → End ℂ E) (v : E)
    (t : Finset J) (U : J → End ℂ L) (z : L)
    (b : J → A.bi) (O : Set (SatTorus r)) (target : Set (I → ℂ)) : Prop :=
  ∃ W : FourthWindow, ∀ k : OpenSubgroup W.Y, (k : Set W.Y) ⊆ W.U → IsCompact (k : Set W.Y) →
  ∃ (C : A.TwoPlaces K) (w : C.level) (ev : C.level → W.X → ℂ),
    (∀ x y, ⟪x,y⟫_ℂ = ∫ g in W.D, (starRingEnd ℂ) (ev x g) * ev y g ∂W.μ) ∧
    (TensorPair W.Γ W.μ W.D (W.window k) W.u ev s T v (fun i => C.bernstein (Z i)) t U z (fun j => C.spherical (b j)) w) ∧
    ∀ (x : C.level) (u : I → ℂ) (y : SatTorus r), x ≠ 0 →
      (∀ i, C.bernstein (Z i) x = u i • x) →
      (∀ c, C.spherical c x = A.sphericalMap μ c y • x) →
      P.Good O y → ∃ c ∈ target, ∀ i ∈ s, u i = c i

omit [IsTopologicalGroup B] [LocallyCompactSpace N] [IsTopologicalGroup G] [Fintype W] in
theorem periods_of_tensors {K : Subgroup B} {Z : I → BernsteinOperator B}
    {s : Finset I} {T : I → End ℂ E} {v : E} {t : Finset J} {U : J → End ℂ L} {z : L}
    {b : J → A.bi} {O : Set (SatTorus r)} {target : Set (I → ℂ)}
    (hp : A.PlaceTensors μ P K Z s T v t U z b O target) :
    A.PlacePeriods μ P K Z s T v t U z b O target := by
  obtain ⟨W,h⟩ := hp
  refine ⟨W,fun k hk hc => ?_⟩
  obtain ⟨C,w,ev,he,ht,hg⟩ := h k hk hc
  exact ⟨C,w,ev,he,(period_of_tensor ht).1,(period_of_tensor ht).2,hg⟩
#print axioms periods_of_tensors
