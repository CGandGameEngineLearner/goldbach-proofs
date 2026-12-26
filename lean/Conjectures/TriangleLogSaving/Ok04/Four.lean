import Mathlib
import Conjectures.TriangleLogSaving.Oh05.Base

/-!
Three disjoint choices of four rows suffice against two erasures.
In each choice one point belongs to every row, and each row has a private point.
As in the balancing argument for OK01, start with positive mass everywhere.
Raise the mass in each row to 30 at its private point, then increase the
common point until each row carries half of the total.
-/

namespace Summit.OK4
open Finset
open scoped Classical

private def A : Finset ℕ := {0,9,18,30}
private def B : Finset ℕ := {1,15,19,37}
private def C : Finset ℕ := {2,11,24,47}

private def massA (x : ℕ) : ℕ :=
  if x = 13 then 2 else if x = 5 then 2 else if x = 3 then 3 else
  if x = 126 then 26 else if x = 10 then 141 else 1

private def massB (x : ℕ) : ℕ :=
  if x = 0 then 10 else if x = 75 then 17 else if x = 1 then 6 else
  if x = 45 then 26 else if x = 95 then 167 else 1

private def massC (x : ℕ) : ℕ :=
  if x = 1 then 3 else if x = 0 then 5 else if x = 8 then 15 else
  if x = 112 then 26 else if x = 96 then 157 else 1

private lemma realize {E F : Finset ℕ} (w : ℕ → ℕ)
    (er : Disjoint E F) (size : F ∈ I.powersetCard 4) (pos : ∀ x ∈ D, 0 < w x)
    (bal : ∀ i ∈ F, (∑ x ∈ D, w x) = 2 * ∑ x ∈ row i, w x) :
    ∃ (J : Finset ℕ) (m : ℕ → ℝ), J ∈ I.powersetCard 4 ∧ Disjoint E J ∧
      (∀ x ∈ D, 0 < m x) ∧ ∀ i ∈ J, lin m i = 0 := by
  refine ⟨F,fun x => w x,size,er,fun x hx => ?_,fun i hi => ?_⟩
  · exact Nat.cast_pos.mpr (pos x hx)
  · rw [lin_eq _ ((mem_powersetCard.mp size).1 hi), sub_eq_zero]
    exact_mod_cast bal i hi

set_option maxRecDepth 8192 in
theorem four_available {E : Finset ℕ} (he : E ∈ I.powersetCard 2) :
    ∃ (F : Finset ℕ) (m : ℕ → ℝ), F ∈ I.powersetCard 4 ∧ Disjoint E F ∧
      (∀ x ∈ D, 0 < m x) ∧ ∀ i ∈ F, lin m i = 0 := by
  by_cases ha : Disjoint E A
  · exact realize massA ha (mem_powersetCard.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  by_cases hb : Disjoint E B
  · exact realize massB hb (mem_powersetCard.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  by_cases hc : Disjoint E C
  · exact realize massC hc (mem_powersetCard.mpr (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  obtain ⟨a,ha',aA⟩ := not_disjoint_iff.mp ha
  obtain ⟨b,hb',bB⟩ := not_disjoint_iff.mp hb
  obtain ⟨c,hc',cC⟩ := not_disjoint_iff.mp hc
  have ab : a ≠ b := fun e => disjoint_left.mp (by decide +kernel : Disjoint A B) aA (e ▸ bB)
  have ac : a ≠ c := fun e => disjoint_left.mp (by decide +kernel : Disjoint A C) aA (e ▸ cC)
  have bc : b ≠ c := fun e => disjoint_left.mp (by decide +kernel : Disjoint B C) bB (e ▸ cC)
  have sub : ({a,b,c} : Finset ℕ) ⊆ E := by simp [insert_subset_iff,ha',hb',hc']
  have bound := card_le_card sub
  rw [(mem_powersetCard.mp he).2] at bound
  simp [ab,ac,bc] at bound

end Summit.OK4
