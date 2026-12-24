import Conjectures.CenterManuscripts.GoelRationalPowers.R12Candidates

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat.Power

abbrev Data := Terms × ℕ
abbrev Return := ℕ × ℕ × List (Option Terms) × List ℕ

def width (t : Data) := 2*t.2
def measure (t : Data) := baseCost (mass t.1) t.2
def bound (t : Data) := width t * rootCut (measure t) t.2
def space (t : Data) := rootSize (collectCost (measure t)) t.2
def sample (t : Data) (b : Terms) := uniqueAt (measure t + powerCost (mass b) t.2)
def index (t : Data) (r m : ℕ) := width t*m+r
def agrees (t : Data) (r : ℕ) (b : Terms) :=
  allPos b && decide (seq t.1 (index t r (sample t b)) = (seq b (sample t b))^t.2)
def row (t : Data) (r : ℕ) := (candidates (space t)).find? (agrees t r)
def table (t : Data) := (List.range (width t)).map (row t)
def early (t : Data) := (List.range (bound t)).filter (fun n ↦ powerTest t.2 (seq t.1 n))
def solve (t : Data) : Return := (width t,bound t,table t,early t)

variable {t : Data} {r m : ℕ} {b : Terms}

theorem parts (hv : valid t.1) (hd : 2 ≤ t.2) (hr : r < width t) :
    RootSeries (measure t) t.2 (fun i ↦ seq t.1 (index t r i)) :=
  split_root le_rfl hv hd hr

theorem row_some (hv : valid t.1) (hd : 2 ≤ t.2) (hr : r < width t)
    (hs : row t r = some b) :
    valid b ∧ ∀ m, seq t.1 (index t r m) = (seq b m)^t.2 := by
  have h := List.find?_some hs
  simp only [agrees,Bool.and_eq_true,allPos_iff,decide_eq_true_eq] at h
  exact ⟨fun p hp ↦ (h.1 p hp).ne',
    fun m ↦ congrFun ((parts hv hd hr).series.eq_of_value (series_pow h.1.series t.2)
      (le_refl (sample t b)) h.2) m⟩

theorem row_none (hv : valid t.1) (hd : 2 ≤ t.2) (hr : r < width t)
    (hs : row t r = none) (m : ℕ) :
    index t r m ∈ early t ↔ ∃ x : ℚ, seq t.1 (index t r m) = x^t.2 := by
  have hp : 0 < t.2 := by omega
  rw [early,List.mem_filter,List.mem_range,powerTest_iff hp]
  refine ⟨And.right,fun h ↦ ⟨?_,h⟩⟩
  have hm : m < rootCut (measure t) t.2 := by
    by_contra! hn
    obtain ⟨x,hx⟩ := h
    obtain ⟨v,hv,eq⟩ := global_root (parts hv hd hr) hp hn hx
    obtain ⟨b,hb,pb,eb⟩ := has_candidate hv
    apply (List.find?_eq_none.mp hs) b hb
    rw [agrees,Bool.and_eq_true,allPos_iff,decide_eq_true_eq]
    exact ⟨pb,(eq _).trans (by rw [eb])⟩
  calc
    _ < width t * m + width t := Nat.add_lt_add_left hr _
    _ = width t * (m+1) := (Nat.mul_succ ..).symm
    _ ≤ _ := Nat.mul_le_mul_left (width t) hm

theorem solve_spec (t : Data) (hv : valid t.1) (hd : 2 ≤ t.2) :
    0 < (solve t).1 ∧ (solve t).2.2.1.length = (solve t).1 ∧
      (∀ n ∈ (solve t).2.2.2, n ≤ (solve t).2.1) ∧
      ∀ r < (solve t).1, match (solve t).2.2.1.getD r none with
        | some b => valid b ∧ ∀ m, seq t.1 ((solve t).1*m+r) = seq b m ^ t.2
        | none => ∀ m, ((solve t).1*m+r ∈ (solve t).2.2.2 ↔
            ∃ x : ℚ, seq t.1 ((solve t).1*m+r) = x^t.2) := by
  simp only [solve]
  refine ⟨by unfold width; omega,by simp [table],?_,?_⟩
  · exact fun n h ↦ (List.mem_range.mp (List.mem_filter.mp h).1).le
  · intro r hr
    rw [table,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hr]
    simp only [Option.map_some,Option.getD_some]
    cases e : row t r with
    | some b => exact row_some hv hd hr e
    | none => exact row_none hv hd hr e

end SparseRat.Power
