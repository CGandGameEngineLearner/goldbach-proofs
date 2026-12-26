import Mathlib
import Conjectures.TriangleLogSaving.Oj03.Blocking
import Conjectures.TriangleLogSaving.Oj03.Choice
import Conjectures.TriangleLogSaving.Oj03.Exact
import Conjectures.TriangleLogSaving.Oj03.Laws
import Conjectures.TriangleLogSaving.Oj03.Petals
import Conjectures.TriangleLogSaving.Oj03.Prices
import Conjectures.TriangleLogSaving.Oj03.Summing

namespace J
open Finset
open scoped Classical
def AllSheets : Prop := ∀ i ∈ G, ∃ book, sheet i book = true

theorem individual (hs : AllSheets)
    (f : ℕ → Finset ℕ) (hf : valid f) (hp : passes N (row f)) :
    ∀ i ∈ G, priced f i := by
  intro i hi
  obtain ⟨book,h⟩ := hs i hi
  apply sheet_price h f hf hi
  have he : deny = bad := by decide +kernel
  rw [he]
  exact blocked f hf hp i

theorem opt_count (hs : AllSheets) : (quads (row best)).card = 798 := by
  apply Nat.le_antisymm opt_upper
  have h := individual hs best valid_best best_pass
  have e : (∑ i ∈ G, total i (best i)) = 27461 := by decide +kernel
  have he : (∑ i ∈ G, total i (best i)) ≤ ∑ i ∈ G, (32 * tally best i + off i) :=
    sum_le_sum fun i hi => (h i hi).1
  rw [e, sum_add_distrib, ← mul_sum, show ∑ i ∈ G, off i = 1935 by decide +kernel] at he
  have ht := tallySum best
  omega

theorem optimal (hs : AllSheets) (f : ℕ → Finset ℕ)
    (hf : valid f) (hp : passes N (row f)) (hc : (quads (row f)).card ≤ 798) :
    ∀ i ∈ G, f i = best i :=
  J.unique f (owns f hf) (narrow f hf (owns f hf) hc (individual hs f hf hp))
end J
