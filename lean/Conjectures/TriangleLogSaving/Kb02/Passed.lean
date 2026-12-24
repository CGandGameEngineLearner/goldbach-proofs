import Conjectures.TriangleLogSaving.Kb02.Pass00
import Conjectures.TriangleLogSaving.Kb02.Pass01
import Conjectures.TriangleLogSaving.Kb02.Pass02
import Conjectures.TriangleLogSaving.Kb02.Pass03
import Conjectures.TriangleLogSaving.Kb02.Pass04
import Conjectures.TriangleLogSaving.Kb02.Pass05
import Conjectures.TriangleLogSaving.Kb02.Pass06
import Conjectures.TriangleLogSaving.Kb02.Pass07
import Conjectures.TriangleLogSaving.Kb02.Pass08
import Conjectures.TriangleLogSaving.Kb02.Pass09
import Conjectures.TriangleLogSaving.Kb02.Pass10
import Conjectures.TriangleLogSaving.Kb02.Pass11
import Conjectures.TriangleLogSaving.Kb02.Pass12
import Conjectures.TriangleLogSaving.Kb02.Pass13
/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's Jr06 in goldbach-proofs. The design, supports
and group labelling here pertain to the modified supports of Kb02. -/
namespace Extra
open Finset
open JRSeven (D)
lemma passRow {i : ℕ} (hi : i < 171) : pairRow i = true := by
  by_cases h0 : i < 7
  · have h : pairRow (0 + (i - 0)) = true := passRow00 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 14
  · have h : pairRow (7 + (i - 7)) = true := passRow01 ⟨i - 7, by omega⟩
    rwa [show 7 + (i - 7) = i by omega] at h
  by_cases h2 : i < 21
  · have h : pairRow (14 + (i - 14)) = true := passRow02 ⟨i - 14, by omega⟩
    rwa [show 14 + (i - 14) = i by omega] at h
  by_cases h3 : i < 29
  · have h : pairRow (21 + (i - 21)) = true := passRow03 ⟨i - 21, by omega⟩
    rwa [show 21 + (i - 21) = i by omega] at h
  by_cases h4 : i < 37
  · have h : pairRow (29 + (i - 29)) = true := passRow04 ⟨i - 29, by omega⟩
    rwa [show 29 + (i - 29) = i by omega] at h
  by_cases h5 : i < 45
  · have h : pairRow (37 + (i - 37)) = true := passRow05 ⟨i - 37, by omega⟩
    rwa [show 37 + (i - 37) = i by omega] at h
  by_cases h6 : i < 54
  · have h : pairRow (45 + (i - 45)) = true := passRow06 ⟨i - 45, by omega⟩
    rwa [show 45 + (i - 45) = i by omega] at h
  by_cases h7 : i < 64
  · have h : pairRow (54 + (i - 54)) = true := passRow07 ⟨i - 54, by omega⟩
    rwa [show 54 + (i - 54) = i by omega] at h
  by_cases h8 : i < 75
  · have h : pairRow (64 + (i - 64)) = true := passRow08 ⟨i - 64, by omega⟩
    rwa [show 64 + (i - 64) = i by omega] at h
  by_cases h9 : i < 86
  · have h : pairRow (75 + (i - 75)) = true := passRow09 ⟨i - 75, by omega⟩
    rwa [show 75 + (i - 75) = i by omega] at h
  by_cases h10 : i < 99
  · have h : pairRow (86 + (i - 86)) = true := passRow10 ⟨i - 86, by omega⟩
    rwa [show 86 + (i - 86) = i by omega] at h
  by_cases h11 : i < 115
  · have h : pairRow (99 + (i - 99)) = true := passRow11 ⟨i - 99, by omega⟩
    rwa [show 99 + (i - 99) = i by omega] at h
  by_cases h12 : i < 134
  · have h : pairRow (115 + (i - 115)) = true := passRow12 ⟨i - 115, by omega⟩
    rwa [show 115 + (i - 115) = i by omega] at h
  have h : pairRow (134 + (i - 134)) = true := passRow13 ⟨i - 134, by omega⟩
  rwa [show 134 + (i - 134) = i by omega] at h

noncomputable section
open scoped Classical
variable {e : ℕ} {m d : ℕ → ℝ}
lemma pair_bad (sc : Scene e m d) (hz : (∑ x ∈ D,d x) = 0)
    {x y : ℕ} (hd : diff d = {x,y}) (ne : x ≠ y) (hle : x ≤ y) : False := by
  have hx : x ∈ D := supp_in d (by simp [hd])
  have hy : y ∈ D := supp_in d (by simp [hd])
  have h := List.all_eq_true.mp (passRow (mem_range.mp hx)) y
    (List.mem_range.mpr (mem_range.mp hy))
  have lt : ¬ y ≤ x := (lt_of_le_of_ne hle ne).not_ge
  simp only [lt,decide_false,Bool.false_or] at h
  have hsub := quick_ok sc h (fun i hi =>
    iso_bal sc hz hi.1 hi.2.1 (by rw [hd];exact hi.2.2))
  have le := sc.size.trans (card_le_card hsub)
  rw [card_pair ne] at le
  omega
lemma many (h : Scene e m d) (hz : (∑ x ∈ D,d x) = 0) (ex : (diff d).Nonempty) :
    3 ≤ (diff d).card := by
  have lo := card_pos.mpr ex
  have neq : (diff d).card ≠ 1 := by
    intro one
    exact one_nonzero (Subset.rfl : D ⊆ D)
      (by rw [inter_eq_right.mpr (supp_in d),one]) hz
  by_contra lt
  obtain ⟨x,y,hn,hxy⟩ := card_eq_two.mp (show (diff d).card = 2 by omega)
  rcases le_total (x) (y) with hle|hle
  · exact pair_bad h hz hxy hn hle
  · rw [pair_comm] at hxy
    exact pair_bad h hz hxy (Ne.symm hn) hle

end
end Extra
