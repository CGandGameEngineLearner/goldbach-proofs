import Unitary163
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

def UnitaryLifts (s : Finset I) (T : I → End ℂ E) (v : E)
    (t : Finset J) (U : J → End ℂ L) (z : L)
    (b : J → A.bi) (O : Set (SatTorus r)) (target : Set (I → ℂ)) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (n : ℕ) (x : Fin n → H) (T' : I → End ℂ H) (R : A.bi → End ℂ H)
    (u : Fin n → I → ℂ) (y : Fin n → SatTorus r),
    Orthogonal Finset.univ x ∧ EigenOn s Finset.univ x T' u ∧
    A.UnitaryLevel R ∧ (∀ a c, R c (x a) = A.sphericalMap μ c (y a) • x a) ∧
    Nonempty (BatchLift s T v T' (∑ a, x a)) ∧
    Nonempty (BatchLift t U z (fun j => R (b j)) (∑ a, x a)) ∧
    ∀ a, x a ≠ 0 → P.Good O (y a) → ∃ c ∈ target, ∀ i ∈ s, u a i = c i

theorem labels_of_unitary [Fintype J] (hm : P.MonomialAction) (h : A.CartanBound P)
    (hs : A.Symmetric ho hc μ P) (hl : F.Laws)
    {s : Finset I} {T : I → End ℂ E} {v : E} {t : Finset J} {U : J → End ℂ L} {z : L}
    {b : J → A.bi} {O : Set (SatTorus r)} {target : Set (I → ℂ)}
    (hp : A.UnitaryLifts μ P s T v t U z b O target) :
    LabelLifts P s T v t U z (A.transform (A.fromBatch b) μ) O target := by
  obtain ⟨H,_,_,n,x,T',R,u,y,ho',ht,ha,he,hv,hz,hg⟩ := hp
  refine ⟨H,_,_,n,x,T',fun j => R (b j),u,y,ho',ht,?_,hv,hz,?_⟩
  · intro i _ a _
    simp only [A.batch_transform]
    exact he a _
  · intro a hh
    exact ⟨A.stable_of_block ho hc μ P hm h hs hl _ (A.adjoint_of_unitary ho hc ha) hh (he a),hg a hh⟩

#print axioms labels_of_unitary
