import Mathlib
import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Bridge
import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.EvenPairs
import Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic.Lower

/-!
Strongly antimagic biregular bipartite graphs.

The case split and the main labeling ideas follow Yunfei Li,
Strongly antimagic biregular bipartite graphs,
https://hexagonmath.org/2612.07538v1 .
We use Hall matchings, a direct estimate on cubic matchings and an
endpoint argument for odd degrees. The labeling on odd cycles is based
on T. Li, Z.-X. Song, G. Wang, D. Yang and C.-Q. Zhang, Antimagic orientations
of even regular graphs, J. Graph Theory 90 (2019), 46–53, Section 2.
-/


theorem Conjectures.AntimagicGraphs.BiregularBipartiteStronglyAntimagic : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let IsStronglyAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e) ∧
        ∀ u v : V, G.degree u < G.degree v →
          (∑ e ∈ G.incidenceFinset u, f e) < (∑ e ∈ G.incidenceFinset v, f e)
  let IsBiregularBipartite : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ (s t : ℕ) (X Y : Finset V),
        2 ≤ s ∧ s ≤ t ∧ Disjoint X Y ∧ X ∪ Y = Finset.univ ∧
        (∀ x ∈ X, G.degree x = s) ∧ (∀ y ∈ Y, G.degree y = t) ∧
        (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, ¬ G.Adj u v)
  let subdivOne {W : Type} (R : W → W → Prop) : SimpleGraph (W ⊕ ({ p : W × W // R p.1 p.2 } × Fin 1)) :=
    SimpleGraph.fromRel fun a b => match a, b with
      | .inl u, .inr (p, i) => (p.1.1 = u ∧ i.val = 0) ∨ (p.1.2 = u ∧ i.val = 0)
      | _, _ => False
  exact
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsBiregularBipartite G → IsStronglyAntimagic G) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsBiregularBipartite G → IsAntimagic G) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∃ (m d : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
        2 ≤ d ∧ H.IsRegularOfDegree d ∧
        Nonempty (G ≃g subdivOne (fun u v : Fin m => H.Adj u v ∧ u < v))) →
      IsStronglyAntimagic G)) := by
  exact BAM.finish (BAM.lower BAM.even_pairs)
