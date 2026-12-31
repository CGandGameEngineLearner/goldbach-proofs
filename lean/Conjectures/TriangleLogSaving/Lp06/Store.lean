import Conjectures.TriangleLogSaving.Lp06.Pair0
import Conjectures.TriangleLogSaving.Lp06.Pair1
import Conjectures.TriangleLogSaving.Lp06.Pure0
import Conjectures.TriangleLogSaving.Lp06.Pure1
import Conjectures.TriangleLogSaving.Lp06.Pure2
import Conjectures.TriangleLogSaving.Lp06.Pure3
import Conjectures.TriangleLogSaving.Lp06.Pure4
import Conjectures.TriangleLogSaving.Lp06.Pure5
import Conjectures.TriangleLogSaving.Lp06.Pure6
import Conjectures.TriangleLogSaving.Lp06.Pure7
import Conjectures.TriangleLogSaving.Lp06.Pure8
import Conjectures.TriangleLogSaving.Lp06.Pure9
open Finset
namespace BandProof
namespace Reserve

theorem stockPair : ∃ S : Finset ℕ, S.card = 8192 ∧ ∀ j ∈ S, stone true j := by
  obtain ⟨_,S,hs,hx⟩ := (join Pair0.done Pair1.done)
  exact ⟨S,hs,fun i hi => (hx i hi).2.2⟩

theorem stockPure : ∃ S : Finset ℕ, S.card = 40960 ∧ ∀ j ∈ S, stone false j := by
  obtain ⟨_,S,hs,hx⟩ := (join (join (join (join (join (join (join (join (join Pure0.done Pure1.done) Pure2.done) Pure3.done) Pure4.done) Pure5.done) Pure6.done) Pure7.done) Pure8.done) Pure9.done)
  exact ⟨S,hs,fun i hi => (hx i hi).2.2⟩
end Reserve
end BandProof
