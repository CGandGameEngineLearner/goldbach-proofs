import Conjectures.TriangleLogSaving.Nx06.BothSeparate
import Conjectures.TriangleLogSaving.Nx06.BothPairs
import Conjectures.TriangleLogSaving.Nx06.BothSweep
import Conjectures.TriangleLogSaving.Nx06.BothJoin
import Conjectures.TriangleLogSaving.Nx06.BothExpand
import Conjectures.TriangleLogSaving.Nx06.BothGraph

namespace XCut
open Finset

/-- Equal squared measurements imply equal signals. The set of differing
signed measurements must be a clique and have equal values within each
containment group. The null equations exclude every nonempty such set. -/
lemma recover (root : ∀ i ∈ I, goodRoot i = true) (w v : ℕ → ℝ)
    (hw : Good w) (hv : Good v)
    (hg : ∀ i ∈ I, sc w (r i) ^ 2 = sc v (r i) ^ 2) :
    ∀ x ∈ D, w x = v x := by
  classical
  by_contra hn
  let d := w - v
  let s := fun i => sc d (r i)
  let T := I.filter fun i => s i ≠ 0
  have ti : T ⊆ I := filter_subset ..
  have ts : ∀ i ∈ I, i ∈ T ↔ s i ≠ 0 := fun i hi => mem_filter.trans (and_iff_right hi)
  have ne : T.Nonempty := by
    by_contra emp
    have z : ∀ i ∈ I, sc d (r i) = 0 :=
      fun i hi => by_contra fun h => emp ⟨i,(ts i hi).mpr h⟩
    exact hn fun x hx => sub_eq_zero.mp (inject d z x hx)
  have co (i : ℕ) (hi : i ∈ T) (j : ℕ) (hj : j ∈ T) :=
    restrictActive w v hw hv hg hn pairDone sweepDone
      i (ti hi) ((ts i (ti hi)).mp hi) j (ti hj) ((ts j (ti hj)).mp hj)
  have gr : ∀ i ∈ T, ∀ j ∈ T, i < j → j ∈ nbr i := by
    intro i hi j hj lt
    exact (graphOK i (ti hi) j (ti hj) lt).resolve_right (co i hi j hj).1
  refine impossible T s ?_ ts (ann d) ti (groupRoot T ti ne gr root)
  intro i hi
  obtain ⟨mem,sub⟩ := repOK ti i hi
  exact ⟨mem,((co i hi _ mem).2 sub).1⟩

end XCut
