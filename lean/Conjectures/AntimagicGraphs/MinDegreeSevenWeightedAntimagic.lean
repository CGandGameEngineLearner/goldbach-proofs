import Mathlib
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Finish
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Supply

/-!
Weighted antimagic labelings. This proof follows Kecai Deng and Xiaowei Yu,
Weighted antimagic labelings of graphs of minimum degree at least seven,
https://arxiv.org/abs/2612.08507, Sections 2–4.
The control graph argument uses deletion of nonseparating vertices,
and simultaneous residue choices are obtained via dual linear relations.
-/


theorem Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  let IsWeightedZeroAntimagicR : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∀ w : V → ℝ,
        ∃ f : (Sym2 V → ℕ),
          Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
          Function.Injective (fun v : V => w v + ∑ e ∈ G.incidenceFinset v, (f e : ℝ))
  let IsWeightedZeroAntimagicZ : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∀ w : V → ℤ,
        ∃ f : (Sym2 V → ℕ),
          Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
          Function.Injective (fun v : V => w v + ∑ e ∈ G.incidenceFinset v, (f e : ℤ))
  exact
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      7 ≤ G.minDegree → IsWeightedZeroAntimagicR G) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      7 ≤ G.minDegree → IsWeightedZeroAntimagicZ G) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      7 ≤ G.minDegree → IsAntimagic G)) := by
  exact WAM.finish (fun R hd hp hn w => R.supply hd hp hn w)
