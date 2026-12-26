import Conjectures.TriangleLogSaving.Pa02.Defs

namespace PA2
open PairErasure Finset OV2
open scoped Classical

def partialHit (p : Item) : Prop :=
  ∃ x y z, triad x y z ∧ flex x y z = p.1 ∧ (obs p.2 x)^2 = (obs p.2 y)^2 ∧
    (obs p.2 x)^2 ≠ (obs p.2 z)^2

def qualifies (p : Item) : Prop :=
  (p.1 ⊆ M ∧ p.2 ∈ OU02.fixes) ∧ partialHit p

private theorem filtered {S : Finset (Finset ℕ)} {T : Finset (Finset ℕ)}
    {P : Item → Prop} [DecidablePred P] {V : Finset Item}
    (f : ∀ p : Item, p.2 ∈ T → P p → p ∈ V)
    (g : ∀ p ∈ V, (p.1 ⊆ S ∧ p.2 ∈ T) ∧ P p) :
    (S.powerset ×ˢ T).filter P = V := by
  ext p
  rw [mem_filter,mem_product,mem_powerset]
  exact ⟨fun h => f p h.1.2 h.2,g p⟩

theorem classify
    (f : ∀ p : Item, p.2 ∈ OU02.fixes → partialHit p → p ∈ target)
    (g : ∀ p ∈ target, qualifies p) : bad = target :=
  filtered (S := M) (T := OU02.fixes) (P := partialHit) (V := target) f g

end PA2
