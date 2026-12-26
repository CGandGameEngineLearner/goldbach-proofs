import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Apply
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Label
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Repair
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Cut

/-! Assemble the labeling and reduce real offsets to integer offsets. -/

namespace WAM

open Finset

theorem finish
    (supply : ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X} [Nonempty C.X]
      (R : C.Reserved p), (∀ v, 7 ≤ G.degree v) → C.designateOk p →
      (p = none → ¬(C.allCross ∧ Function.Surjective C.m)) →
      ∀ w : V → ℤ, ∃ (W : Finset C.X) (P : R.ctrl.Roots W), R.Demands w P.A P.B) :
    (by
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
  have hInt : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      7 ≤ G.minDegree → ∀ w : V → ℤ, CutWitness.Reserved.Goal G w := by
    intro V _ _ G _ hdeg w
    have hV : Nonempty V := by
      by_contra h
      have : IsEmpty V := not_nonempty_iff.mp h
      rw [G.minDegree_of_subsingleton] at hdeg
      omega
    have hd (v : V) : 7 ≤ G.degree v := hdeg.trans (G.minDegree_le_degree v)
    obtain ⟨C⟩ := exists_cut G hd
    have hX : Nonempty C.X := by
      obtain ⟨v⟩ := hV
      have h : v ∈ C.X ∪ C.Y := C.cover.symm ▸ mem_univ v
      rcases mem_union.mp h with hx|hy
      · exact ⟨⟨v, hx⟩⟩
      · obtain ⟨x, _⟩ := card_pos.mp ((show 0 < 4 by decide).trans_le (C.four ⟨v, hy⟩))
        exact ⟨x⟩
    let x := Classical.choice hX
    have hy : C.Y.Nonempty := ⟨C.m x, (C.m x).property⟩
    have hex : ∃ p : Option C.X, C.designateOk p ∧
        (p = none → ¬(C.allCross ∧ Function.Surjective C.m)) := by
      by_cases h : C.allCross ∧ Function.Surjective C.m
      · exact ⟨some x, fun _ => h, by simp⟩
      · exact ⟨none, fun hn => False.elim (hn rfl), fun _ => h⟩
    obtain ⟨p, hp, hp'⟩ := hex
    obtain ⟨R⟩ := C.reserve hd p hp
    obtain ⟨W, P, hD⟩ := supply R hd hp hp' w
    obtain ⟨adj, l, s, hs⟩ := R.apply_ready hd hy hp w P (R.ready_of_demands w P hD)
    exact R.realize hp w adj l s hs
  refine ⟨?_, hInt, ?_⟩
  · intro V _ _ G _ hd w
    obtain ⟨f, hf, hi⟩ := hInt V G hd (fun v => ⌊w v⌋)
    have he (v : V) : ⌊w v + ∑ e ∈ G.incidenceFinset v, (f e : ℝ)⌋ =
        ⌊w v⌋ + ∑ e ∈ G.incidenceFinset v, (f e : ℤ) := by
      rw [← Nat.cast_sum, Int.floor_add_natCast, Nat.cast_sum]
    refine ⟨f, hf, fun u v huv => hi ?_⟩
    exact (he u).symm.trans ((congrArg Int.floor huv).trans (he v))
  · intro V _ _ G _ hd
    obtain ⟨f, hf, hi⟩ := hInt V G hd (fun _ => 0)
    refine ⟨f, hf, fun u v huv => hi ?_⟩
    simpa only [zero_add, Nat.cast_sum] using congrArg (fun n : ℕ => (n : ℤ)) huv

end WAM
