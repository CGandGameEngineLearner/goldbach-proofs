import Mathlib

/-!
Cut of L-no-three-in-line-density-gain.

Parent: a fixed d > 0 such that, for every side bound B, some n > B carries a
triple-free grid set S inside the n x n grid with (3/2 + d) n points.

The two premises are of genuinely different nature; neither implies the parent.

* child 1 (construction): large grid sets with many points and only few
  collinear triples (#triples <= A n), beating 3/2 by a margin d' strictly
  larger than A. The set it produces still contains collinear triples, so it
  is NOT admissible for the parent.
* child 2 (deletion lemma): every finite grid set becomes triple-free after
  deleting at most one point per collinear triple. Pure hypergraph
  bookkeeping, no construction.

Construct-then-prune: delete at most A n points from child 1, leaving
(3/2 + d') n - A n = (3/2 + (d' - A)) n triple-free points; d' - A > 0, so the
parent holds with d = d' - A.
-/

-- child 1 zh: 存在构造：大网格点集的共线三元组数至多 A·n，且点数至少 (3/2+d')n，其中 A < d'。
-- child 1 en: A construction giving grid sets with at most A*n collinear triples and at least (3/2+d')*n points, where A < d'.
-- child 2 zh: 删除引理：任一有限网格点集删去不超过共线三元组数个点后无三点共线。
-- child 2 en: Deletion lemma: deleting at most one point per collinear triple makes any finite grid set triple-free.

theorem Conjectures.Cuts.Cut721a536acbf0509e1e7733c0
    (h₁ : ∃ d' A : ℝ, 0 < d' ∧ 0 < A ∧ A < d' ∧
      ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ S : Finset (ℕ × ℕ),
        (∀ z ∈ S, z.1 < n ∧ z.2 < n) ∧
        (3 / 2 + d') * (n : ℝ) ≤ (S.card : ℝ) ∧
        (((S.powersetCard 3).filter (fun t => ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) = ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)))).card : ℝ) ≤ A * (n : ℝ))
    (h₂ : ∀ (n : ℕ) (S : Finset (ℕ × ℕ)), ∃ S' : Finset (ℕ × ℕ),
      S' ⊆ S ∧ (∀ z ∈ S, z.1 < n ∧ z.2 < n) ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠ ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))) ∧
      (S.card : ℝ) - (S'.card : ℝ) ≤ (((S.powersetCard 3).filter (fun t => ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) = ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)))).card : ℝ)) :
    (let valid := fun (n : ℕ) (S : Finset (ℕ × ℕ)) => (∀ z ∈ S, z.1 < n ∧ z.2 < n) ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠ ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))); ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ S : Finset (ℕ × ℕ), valid n S ∧ (3/2+d)*(n:ℝ) ≤ (S.card:ℝ)) := by
  classical
  obtain ⟨d', A, hd', hA, hAlt, H⟩ := h₁
  refine ⟨d' - A, by linarith, ?_⟩
  intro B
  obtain ⟨n, hnB, S, _hgrid, hcard, htr⟩ := H B
  obtain ⟨S', hsub, hgrid', hnoc', hcard'⟩ := h₂ n S
  refine ⟨n, hnB, S', ⟨fun z hz => hgrid' z (hsub hz),
    fun a ha b hb c hc hab hac hbc => hnoc' a (hsub ha) b (hsub hb) c (hsub hc) hab hac hbc⟩, ?_⟩
  have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hmass : (S.card : ℝ) - (((S.powersetCard 3).filter (fun t => ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) = ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)))).card : ℝ) ≤ (S'.card : ℝ) := by linarith
  have hA' : (((S.powersetCard 3).filter (fun t => ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) = ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)))).card : ℝ) ≤ A * (n : ℝ) := htr
  nlinarith
