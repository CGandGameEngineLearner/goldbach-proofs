import Tower178
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology
noncomputable section
variable {R : Type} [NormedCommRing R]

structure Piece where
  ring : Type
  [normed : NormedCommRing ring]
  tower : Tower ring
  X : Type
  point : X → PrimeSpectrum ring

namespace Piece
variable (P : Piece)
attribute [local instance] Piece.normed

def FiniteSection {D : Type} [Finite D] (s : P.X → D) : Prop :=
  ∀ d, ∃ e : P.ring, IsIdempotentElem e ∧
    ∀ z, s z = d ↔ e ∉ (P.point z).asIdeal

theorem fixed {D : Type} [Finite D] {s : P.X → D} (hs : P.FiniteSection s)
    (x y : P.X) : s x = s y := by
  obtain ⟨e,he,h⟩ := hs (s x)
  have hx := (h x).mp rfl
  rcases P.tower.trivial e he with h0 | h1
  · exact (hx (h0.symm ▸ (P.point x).asIdeal.zero_mem)).elim
  · apply Eq.symm
    apply (h y).mpr
    rw [h1]
    exact (P.point y).isPrime.one_notMem

structure Section (s : P.X → ℂ) where
  D : ℕ → Type
  [finite : ∀ n, Finite (D n)]
  reduction : ∀ n, P.X → D n
  cut : ∀ n, P.FiniteSection (reduction n)
  decode : (∀ n, D n) → ℂ
  recover : ∀ z, decode (fun n => reduction n z) = s z

theorem Section.constant {s : P.X → ℂ} (a : P.Section s) (x y : P.X) :
    s x = s y := by
  rw [← a.recover x,← a.recover y]
  congr 1
  funext n
  let _ := a.finite n
  exact P.fixed (a.cut n) x y
#print axioms Section.constant
