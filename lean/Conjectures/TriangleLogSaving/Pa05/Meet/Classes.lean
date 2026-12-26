import Conjectures.TriangleLogSaving.Pa05.Meet.Classes0
import Conjectures.TriangleLogSaving.Pa05.Meet.Classes2
import Conjectures.TriangleLogSaving.Pa05.Meet.Classes6
import Conjectures.TriangleLogSaving.Pa05.Meet.Classes10
import Conjectures.TriangleLogSaving.Pa05.Meet.Classes15
import Conjectures.TriangleLogSaving.Pa05.Meet.Classes21
import Conjectures.TriangleLogSaving.Pa05.Meet.Classes30

/- SPDX-License-Identifier: Apache-2.0
   All 861 unordered pairs pass one of the two tests. Each named
   exceptional pair has a common direction. The five explicit generic
   pairs have none. -/
namespace CollisionSpan
open XFour Finset
open PairChecks

lemma classification (k l : ℕ) (hk : k ∈ range 42) (hl : l ∈ range 42)
    (h : k < l) : classified k l := by
  rw [mem_range] at hk hl
  by_cases h0 : k < 2
  · exact group0 k (mem_Ico.mpr (by omega)) l (mem_Ico.mpr (by omega))
  by_cases h2 : k < 6
  · exact group2 k (mem_Ico.mpr (by omega)) l (mem_Ico.mpr (by omega))
  by_cases h6 : k < 10
  · exact group6 k (mem_Ico.mpr (by omega)) l (mem_Ico.mpr (by omega))
  by_cases h10 : k < 15
  · exact group10 k (mem_Ico.mpr (by omega)) l (mem_Ico.mpr (by omega))
  by_cases h15 : k < 21
  · exact group15 k (mem_Ico.mpr (by omega)) l (mem_Ico.mpr (by omega))
  by_cases h21 : k < 30
  · exact group21 k (mem_Ico.mpr (by omega)) l (mem_Ico.mpr (by omega))
  by_cases h30 : k < 42
  · exact group30 k (mem_Ico.mpr (by omega)) l (mem_Ico.mpr (by omega))
  omega

theorem classify_pair (k l : ℕ) (hk : k ∈ range 42) (hl : l ∈ range 42) (h : k < l) :
    (∀ n ∈ core, independentAt k l n) ∨ ∃ m, (k,l,m) ∈ cases5 := by
  rcases classification k l hk hl h with all|⟨⟨a,b,c⟩,inside,e,f⟩
  · exact Or.inl all
  · change a = k at e
    change b = l at f
    subst a
    subst b
    exact Or.inr ⟨c,inside⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
lemma exceptional_checked : ∀ p ∈ cases5, ∃ n ∈ core, ¬ independentAt p.1 p.2.1 n :=
  by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 50000000 in
lemma target_checked : ∀ p ∈ targets, ∀ n ∈ core, independentAt p.1 p.2.1 n :=
  by decide +kernel

theorem common_at (k l m : ℕ) (h : (k,l,m) ∈ cases5) :
    ∃ n ∈ core, ¬ independentAt k l n :=
  exceptional_checked (k,l,m) h

theorem demo (k l d : ℕ) (h : (k,l,d) ∈ targets) :
    ∀ n ∈ core, independentAt k l n :=
  target_checked (k,l,d) h

end CollisionSpan
