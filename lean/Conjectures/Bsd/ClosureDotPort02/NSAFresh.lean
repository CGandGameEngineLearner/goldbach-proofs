import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Conjectures.Bsd.ClosureFreshSource

/- Adapted from OpenAI/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   SPDX-License-Identifier: Apache-2.0
   NSA/Fresh original blob 9ac8a059e46ab61b1757b65ec9a5b2fff5a8f11e.
   [NEED-PC1] Reuses the accepted fresh-coordinate ultrafilter theorem.
   Only the actual Source carrier and cardinal cofinality assembly are added. -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.ShelfModel

open Filter

structure Source (K : Type) where
  Coord : Type
  [order : LinearOrder Coord]
  [nonempty : Nonempty Coord]
  after (f : K → Coord) : ∃ i, ∀ k, f k < i
  uf : Ultrafilter (Coord → Finset K)
  fresh (i : Coord) (p : Finset K → (Coord → Finset K) → Prop)
    (hp : ∀ a x y, (∀ j < i, x j = y j) → (p a x ↔ p a y))
    (s : Finset K)
    (win : ∀ a ≥ s, ∀ᶠ x in uf, p a x) : ∀ᶠ x in uf, p (x i) x

open Cardinal

theorem Source.exists (K : Type) [Infinite K] : Nonempty (Source K) := by
  let C := ((2 : Cardinal) ^ #K).ord.ToType
  have h : #K < Order.cof C := by
    rw [Ordinal.cof_toType]
    exact Cardinal.lt_cof_ord_power (aleph0_le_mk K) one_lt_two
  have hnon : Nonempty C := not_isEmpty_iff.mp
    (mt Order.cof_eq_zero_iff.mpr (ne_of_gt (bot_le.trans_lt h)))
  letI : Nonempty C := hnon
  have hafter : ∀ f : K → C, ∃ i, ∀ k, f k < i := by
    intro f
    by_contra! e
    exact h.not_ge ((Order.cof_le (s := Set.range f) fun i => by
      obtain ⟨k,hk⟩ := e i; exact ⟨_,⟨k,rfl⟩,hk⟩).trans mk_range_le)
  obtain ⟨u,hu⟩ := Conjectures.Bsd.ClosureFreshSource K C hafter
  exact ⟨{ Coord := C, order := inferInstance, nonempty := hnon,
           after := hafter, uf := u, fresh := hu }⟩

instance Source.coordOrder {K : Type} (s : Source K) : LinearOrder s.Coord := s.order
instance Source.coordNonempty {K : Type} (s : Source K) : Nonempty s.Coord := s.nonempty

end OAI.NumberTheory.RankCircuits.NSA.ShelfModel
