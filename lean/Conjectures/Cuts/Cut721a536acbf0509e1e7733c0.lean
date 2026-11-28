import Mathlib

/-!
Cut of L-no-three-in-line-density-gain.

The parent asks for a fixed d > 0 and, for every side length bound B, an n > B
together with a triple-free grid set S inside the n x n grid of size at least
(3/2 + d) n.

The two premises are of genuinely different nature, and neither implies the
parent on its own:

* child 1 (construction): large grid sets with many points and only few
  collinear triples (#triples <= A n), beating 3/2 by d' > A. The set it
  produces is NOT admissible for the parent, since it still contains triples.
* child 2 (deletion lemma): every finite grid set becomes triple-free after
  deleting at most one point per collinear triple. This is elementary
  hypergraph bookkeeping and carries no construction.

Combining them is the construct-then-prune pipeline: from child 1 delete at most
A n points, leaving (3/2 + d') n - A n = (3/2 + (d' - A)) n triple-free points.
Since d' - A > 0 by hypothesis, the parent holds with d = d' - A.
-/

namespace Conjectures.Cuts

/-- Collinear means the signed doubled area vanishes. -/
def ntlCollinear (a b c : ℕ × ℕ) : Prop :=
  ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) =
    ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))

/-- The collinear triples contained in S. -/
noncomputable def ntlTriples (S : Finset (ℕ × ℕ)) : Finset (Finset (ℕ × ℕ)) := by
  classical
  exact (S.powersetCard 3).filter
    (fun t => ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ntlCollinear a b c)

/-- S is a no-three-in-line configuration inside the n x n grid. -/
def ntlValid (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ z ∈ S, z.1 < n ∧ z.2 < n) ∧
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
    ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠
      ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)))

end Conjectures.Cuts

theorem Conjectures.Cuts.Cut721a536acbf0509e1e7733c0
    (h₁ : ∃ d' A : ℝ, 0 < d' ∧ 0 < A ∧ A < d' ∧
      ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ S : Finset (ℕ × ℕ),
        (∀ z ∈ S, z.1 < n ∧ z.2 < n) ∧
        (3 / 2 + d') * (n : ℝ) ≤ (S.card : ℝ) ∧
        ((Conjectures.Cuts.ntlTriples S).card : ℝ) ≤ A * (n : ℝ))
    (h₂ : ∀ (n : ℕ) (S : Finset (ℕ × ℕ)), ∃ S' : Finset (ℕ × ℕ),
      S' ⊆ S ∧ Conjectures.Cuts.ntlValid n S' ∧
      (S.card : ℝ) - (S'.card : ℝ) ≤ ((Conjectures.Cuts.ntlTriples S).card : ℝ)) :
    (let valid := fun (n : ℕ) (S : Finset (ℕ × ℕ)) => (∀ z ∈ S, z.1 < n ∧ z.2 < n) ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠ ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))); ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ S : Finset (ℕ × ℕ), valid n S ∧ (3/2+d)*(n:ℝ) ≤ (S.card:ℝ)) := by
  obtain ⟨d', A, hd', hA, hAlt, H⟩ := h₁
  refine ⟨d' - A, by linarith, ?_⟩
  intro B
  obtain ⟨n, hnB, S, _hgrid, hcard, htr⟩ := H B
  obtain ⟨S', hsub, hv', hdel⟩ := h₂ n S
  refine ⟨n, hnB, S', hv', ?_⟩
  have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hmass : (S.card : ℝ) - ((Conjectures.Cuts.ntlTriples S).card : ℝ) ≤ (S'.card : ℝ) := by
    linarith
  have hA' : ((Conjectures.Cuts.ntlTriples S).card : ℝ) ≤ A * (n : ℝ) := htr
  nlinarith
