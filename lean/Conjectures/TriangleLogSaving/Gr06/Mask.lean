import Conjectures.TriangleLogSaving.Gr06.Sample
import Conjectures.TriangleLogSaving.Gr06.Budget

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairV

open scoped Topology

open Crown
open EngineV

-- The three overlapping pairs share six tests. They enter the rough product only once.
def dup : Finset K := {(6,3),(6,7),(7,3),(7,7),(7,8),(9,9)}
def rows : Finset K := univ \ dup
def score (k : K) := ∑ i : Fin 12, slope k (.coord i) * (10:ℤ)^i.val

private lemma chosenEq :
    chosen = univ.filter (fun k : K => k.2.val < 3 ∨ (k.1.val < 4 ∧ k.2.val = k.1.val+3)) := by
  ext k; simp [chosen,sharp]

theorem rowSizes : rows.card + chosen.card = 128 ∧ chosen ⊆ rows := by
  rw [chosenEq]
  decide +kernel

theorem separated : distinctRows rows slope := by
  have h : Set.InjOn score ↑rows := card_image_iff.mp (by decide +kernel)
  intro j hj k hk he
  by_contra! u
  exact he (h hj hk (sum_congr rfl fun i _ => by rw [u]))

private lemma copied (v : V) (k : K) (h : k ∈ dup) :
    ∃ j ∈ rows, groupOf j.1 = groupOf k.1 ∧ test j v = test k v := by
  simp only [dup,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(5,4),by decide, rfl, by simp [test,row,extra,groupOf,tag]⟩
  · exact ⟨(5,3),by decide, rfl, by simp [test,row,extra,groupOf,tag]⟩
  · exact ⟨(6,5),by decide, rfl, by simp [test,row,extra,groupOf,tag]; ring⟩
  · exact ⟨(5,5),by decide, rfl, by simp [test,row,extra,groupOf,tag]; ring⟩
  · exact ⟨(5,4),by decide, rfl, by simp [test,row,extra,groupOf,tag]; ring⟩
  · exact ⟨(8,6),by decide, rfl, by simp [test,row,extra,groupOf,tag]; ring⟩

theorem allrows (v : V) (k : K) :
    ∃ j ∈ rows, groupOf j.1 = groupOf k.1 ∧ test j v = test k v := by
  by_cases h : k ∈ dup
  · exact copied v k h
  exact ⟨k,mem_sdiff.mpr ⟨mem_univ _,h⟩,rfl,rfl⟩

def removed (i : Fin 7) (b : Bool) :=
   (towers i).filter fun k => b ∨ k.2.val < 3

theorem priceSize (i : Fin 7) (b : Bool) :
    128 ≤ ((rows \ removed i b).card + (chosen \ removed i b).card) +
      (if i.val < 4 then (if b then 14 else 6) else 39) := by
  rw [chosenEq]
  revert i b
  decide +kernel

theorem fixed (k : K) (h : ¬ k.2.val < 3) : slope k .roll = 0 := by
  revert k
  decide +kernel

end PairV
