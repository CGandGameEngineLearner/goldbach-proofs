import Spectrum167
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

def FiniteLifts (s : Finset I) (T : I → End ℂ E) (v : E)
    (t : Finset J) (U : J → End ℂ L) (z : L)
    (b : J → A.bi) (O : Set (SatTorus r)) (target : Set (I → ℂ)) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : FiniteDimensional ℂ H) (w : H) (T' : I → End ℂ H) (R : A.bi → End ℂ H),
    A.UnitaryLevel R ∧ A.SatakeAction μ P R ∧
    (∀ i j, Commute (T' i) (T' j)) ∧ (∀ i j, Commute (star (T' i)) (T' j)) ∧
    (∀ i c, Commute (T' i) (R c)) ∧
    Nonempty (BatchLift s T v T' w) ∧
    Nonempty (BatchLift t U z (fun j => R (b j)) w) ∧
    ∀ (x : H) (u : I → ℂ) (y : SatTorus r), x ≠ 0 →
      (∀ i, T' i x = u i • x) → (∀ c, R c x = A.sphericalMap μ c y • x) →
      P.Good O y → ∃ c ∈ target, ∀ i ∈ s, u i = c i

omit [LocallyCompactSpace N] in
theorem unitary_of_finite (hm : P.MonomialAction) (h : A.CartanBound P)
    (hs : A.Symmetric ho hc μ P)
    {s : Finset I} {T : I → End ℂ E} {v : E} {t : Finset J} {U : J → End ℂ L} {z : L}
    {b : J → A.bi} {O : Set (SatTorus r)} {target : Set (I → ℂ)}
    (hp : A.FiniteLifts μ P s T v t U z b O target) :
    A.UnitaryLifts μ P s T v t U z b O target := by
  obtain ⟨H,_,_,_,w,T',R,ha,hr,ht,ht',hc',hv,hz,hg⟩ := hp
  have had (c : A.bi) : ∃ d, star (R c) = R d := by
    obtain ⟨d,_,hd⟩ := A.adjoint_of_unitary ho hc ha c
    exact ⟨d,Resolution.identify_star _ _ hd⟩
  obtain ⟨n,x,u,vals,hw,ho',he,hf⟩ := Resolution.two_families T' R ht ht'
    (A.satake_commute μ P hr) hc' had w
  have hy (a : Fin n) := A.eigen_point μ P hm (A.triangular ho hc μ P h hs) hr
    (x a) (fun c => ⟨vals a c,hf a c⟩)
  choose y hY using hy
  refine ⟨H,_,_,n,x,T',R,u,y,ho',fun i _ a _ => he a i,ha,hY,?_,?_,?_⟩
  · rwa [hw]
  · rwa [hw]
  · exact fun a hne => hg _ _ _ hne (he a) (hY a)
#print axioms unitary_of_finite
