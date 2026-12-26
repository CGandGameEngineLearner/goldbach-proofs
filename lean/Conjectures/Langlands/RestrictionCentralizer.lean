import Mathlib

/-! # Restriction of a centralizing character (03-joint-spectrum, step J4)

Volume 3, J4 of the manuscript
`EDGE-Public/papers/function-field-ramanujan-and-reciprocity/03-joint-spectrum/paper.md`.

Once a representation `ρ : G →* H` is restricted to a subgroup `K ≤ G`, the
centralizer of `ρ(K)` may be strictly larger than that of `ρ(G)`.  Given a set
`S ⊆ G` of right coset representatives (every `g ∈ G` factors as `g = k * s`
with `k ∈ K`, `s ∈ S`), an element `x ∈ H` commutes with all of `ρ(G)` if and
only if it commutes with `ρ(K)` and with `ρ(S)`.  The forward direction is
restriction; the converse is the coset decomposition plus
`Commute.mul_right`. -/
theorem Conjectures.Langlands.RestrictionCentralizer : (by
  classical
  exact ∀ (G H : Type) [Group G] [Group H] (ρ : G →* H) (K : Subgroup G) (S : Set G) (x : H), (∀ g, ∃ k ∈ K, ∃ s ∈ S, g=k*s) → ((∀ g, Commute x (ρ g)) ↔ ((∀ k ∈ K, Commute x (ρ k)) ∧ ∀ s ∈ S, Commute x (ρ s)))) := by
  intro G H _ _ ρ K S x hcos
  constructor
  · intro hx
    exact ⟨fun k _ => hx k, fun s _ => hx s⟩
  · rintro ⟨hK, hS⟩ g
    obtain ⟨k, hk, s, hs, rfl⟩ := hcos g
    have hk' : Commute x (ρ k) := hK k hk
    have hs' : Commute x (ρ s) := hS s hs
    rw [map_mul]
    exact hk'.mul_right hs'
