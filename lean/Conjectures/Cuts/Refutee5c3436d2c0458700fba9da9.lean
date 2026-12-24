import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.Params
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.WordsConcat
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.GraphToughBridge
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.GraphWitness

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Refutation of Kriesell's degree-two conjecture for minimally 1-tough graphs

We refute the conjecture that every finite minimally `1`-tough graph contains a vertex of
degree `2`, following the explicit counterexample construction of Luo–Wu (arXiv:2612.38255):

* `Params.lean` and `Endpoint.lean` set up `q > 10^40`, endpoint sets `E i`, and Lemma 2.1.
* `WordsSumset.lean`, `WordsCliques.lean`, `WordsConnectors.lean`, `WordsBlockCount.lean`,
  `WordsConcatExchange.lean`, `WordsConcatCore.lean`, `WordsExpansion.lean`,
  `WordsAssemble.lean`, and `WordsConcat.lean` prove Lemmas 4.1–4.4, Proposition 4.5, and
  construct the word family of Lemma 2.2 (`exists_wordFamily`).
* `GraphConstruct.lean`, `GraphCount.lean`, `GraphPathBounds.lean`, `GraphTough.lean`,
  `GraphToughBridge.lean`, and `GraphWitness.lean` construct `graphOf W`, prove `1`-toughness
  (`tough_graphOf`), prove edge-deletion minimality (`minimal_of_tough`), and show that no
  vertex has degree `2` (`degree_ne_two`).
-/

theorem Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9 : ¬ (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      let tough := fun (H : SimpleGraph V) (s : ℝ) =>
        ∀ X : Set V, let c := Nat.card (H.induce Xᶜ).ConnectedComponent; 1 < c → s * (c:ℝ) ≤ (X.ncard:ℝ)
      let minimal := fun t : ℝ =>
        (tough G t ∧ ∀ s : ℝ, t < s → ¬ tough G s) ∧
        ∀ e ∈ G.edgeSet, ¬ tough (G.deleteEdges {e}) t
      minimal 1 → ∃ v : V, G.degree v = 2) := by
  intro hconj
  obtain ⟨P⟩ := Conjectures.Mathoverflow.KriesellDegreeTwo.exists_params
  obtain ⟨W⟩ := Conjectures.Mathoverflow.KriesellDegreeTwo.exists_wordFamily P
  obtain ⟨hmin, hdeg⟩ := Conjectures.Mathoverflow.KriesellDegreeTwo.minimal_of_tough W
    (Conjectures.Mathoverflow.KriesellDegreeTwo.tough_graphOf W)
  obtain ⟨v, hv⟩ := hconj
    (Conjectures.Mathoverflow.KriesellDegreeTwo.V W)
    (Conjectures.Mathoverflow.KriesellDegreeTwo.graphOf W)
    hmin
  exact hdeg v hv
