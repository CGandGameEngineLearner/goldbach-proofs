import Descend168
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

def CentralLifts (s : Finset I) (T : I → End ℂ E) (v : E)
    (t : Finset J) (U : J → End ℂ L) (z : L)
    (b : J → A.bi) (O : Set (SatTorus r)) (target : Set (I → ℂ)) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : FiniteDimensional ℂ H) (w : H) (T' : I → End ℂ H) (R : A.bi → End ℂ H),
    A.UnitaryLevel R ∧ A.CentralLevel R ∧
    (∀ i j, Commute (T' i) (T' j)) ∧ (∀ i j, Commute (star (T' i)) (T' j)) ∧
    (∀ i c, Commute (T' i) (R c)) ∧
    Nonempty (BatchLift s T v T' w) ∧
    Nonempty (BatchLift t U z (fun j => R (b j)) w) ∧
    ∀ (x : H) (u : I → ℂ) (y : SatTorus r), x ≠ 0 →
      (∀ i, T' i x = u i • x) → (∀ c, R c x = A.sphericalMap μ c y • x) →
      P.Good O y → ∃ c ∈ target, ∀ i ∈ s, u i = c i


omit [LocallyCompactSpace N] [IsTopologicalGroup G] [Fintype W] in
theorem finite_of_central (hd : A.Descent μ P)
    {s : Finset I} {T : I → End ℂ E} {v : E} {t : Finset J} {U : J → End ℂ L} {z : L}
    {b : J → A.bi} {O : Set (SatTorus r)} {target : Set (I → ℂ)}
    (hp : A.CentralLifts μ P s T v t U z b O target) :
    A.FiniteLifts μ P s T v t U z b O target := by
  obtain ⟨H,_,_,_,w,T',R,hu,hz,h⟩ := hp
  exact ⟨H,_,_,_,w,T',R,hu,hd H R hu hz,h⟩
#print axioms finite_of_central
