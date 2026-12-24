import Conjectures.TriangleLogSaving.Kb02.Safe00
import Conjectures.TriangleLogSaving.Kb02.Safe01
import Conjectures.TriangleLogSaving.Kb02.Safe02
import Conjectures.TriangleLogSaving.Kb02.Safe03
import Conjectures.TriangleLogSaving.Kb02.Safe04
import Conjectures.TriangleLogSaving.Kb02.Safe05
import Conjectures.TriangleLogSaving.Kb02.Safe06
import Conjectures.TriangleLogSaving.Kb02.Safe07
import Conjectures.TriangleLogSaving.Kb02.Safe08
import Conjectures.TriangleLogSaving.Kb02.Safe09
import Conjectures.TriangleLogSaving.Kb02.Safe10
import Conjectures.TriangleLogSaving.Kb02.Safe11
import Conjectures.TriangleLogSaving.Kb02.Safe12
import Conjectures.TriangleLogSaving.Kb02.Safe13
import Conjectures.TriangleLogSaving.Kb02.Safe14
import Conjectures.TriangleLogSaving.Kb02.Safe15
import Conjectures.TriangleLogSaving.Kb02.Safe16
/- SPDX-License-Identifier: Apache-2.0
Adapted from alkaid910's Jr06 in goldbach-proofs. The design, supports
and group labelling here pertain to the modified supports of Kb02. -/
namespace Extra
open Finset
open JRSeven (D)
lemma safe {i : ℕ} (hi : i < 38) : safeRow i = true := by
  by_cases h0 : i < 1
  · have h : safeRow (0 + (i - 0)) = true := safe00 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 2
  · have h : safeRow (1 + (i - 1)) = true := safe01 ⟨i - 1, by omega⟩
    rwa [show 1 + (i - 1) = i by omega] at h
  by_cases h2 : i < 3
  · have h : safeRow (2 + (i - 2)) = true := safe02 ⟨i - 2, by omega⟩
    rwa [show 2 + (i - 2) = i by omega] at h
  by_cases h3 : i < 4
  · have h : safeRow (3 + (i - 3)) = true := safe03 ⟨i - 3, by omega⟩
    rwa [show 3 + (i - 3) = i by omega] at h
  by_cases h4 : i < 5
  · have h : safeRow (4 + (i - 4)) = true := safe04 ⟨i - 4, by omega⟩
    rwa [show 4 + (i - 4) = i by omega] at h
  by_cases h5 : i < 6
  · have h : safeRow (5 + (i - 5)) = true := safe05 ⟨i - 5, by omega⟩
    rwa [show 5 + (i - 5) = i by omega] at h
  by_cases h6 : i < 7
  · have h : safeRow (6 + (i - 6)) = true := safe06 ⟨i - 6, by omega⟩
    rwa [show 6 + (i - 6) = i by omega] at h
  by_cases h7 : i < 11
  · have h : safeRow (7 + (i - 7)) = true := safe07 ⟨i - 7, by omega⟩
    rwa [show 7 + (i - 7) = i by omega] at h
  by_cases h8 : i < 14
  · have h : safeRow (11 + (i - 11)) = true := safe08 ⟨i - 11, by omega⟩
    rwa [show 11 + (i - 11) = i by omega] at h
  by_cases h9 : i < 15
  · have h : safeRow (14 + (i - 14)) = true := safe09 ⟨i - 14, by omega⟩
    rwa [show 14 + (i - 14) = i by omega] at h
  by_cases h10 : i < 16
  · have h : safeRow (15 + (i - 15)) = true := safe10 ⟨i - 15, by omega⟩
    rwa [show 15 + (i - 15) = i by omega] at h
  by_cases h11 : i < 17
  · have h : safeRow (16 + (i - 16)) = true := safe11 ⟨i - 16, by omega⟩
    rwa [show 16 + (i - 16) = i by omega] at h
  by_cases h12 : i < 19
  · have h : safeRow (17 + (i - 17)) = true := safe12 ⟨i - 17, by omega⟩
    rwa [show 17 + (i - 17) = i by omega] at h
  by_cases h13 : i < 20
  · have h : safeRow (19 + (i - 19)) = true := safe13 ⟨i - 19, by omega⟩
    rwa [show 19 + (i - 19) = i by omega] at h
  by_cases h14 : i < 21
  · have h : safeRow (20 + (i - 20)) = true := safe14 ⟨i - 20, by omega⟩
    rwa [show 20 + (i - 20) = i by omega] at h
  by_cases h15 : i < 27
  · have h : safeRow (21 + (i - 21)) = true := safe15 ⟨i - 21, by omega⟩
    rwa [show 21 + (i - 21) = i by omega] at h
  have h : safeRow (27 + (i - 27)) = true := safe16 ⟨i - 27, by omega⟩
  rwa [show 27 + (i - 27) = i by omega] at h
lemma local_clash {p q : ℕ} (hp : p < 38) (hq : q < 38) (hpq : p ≤ q)
    {A : Finset ℕ} (ha : A ⊆ R (block p) ∪ R (block q)) (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ I, R i ∩ (R (block p) ∪ R (block q)) = {x} → i = e) :
    Clash (R (block p) ∪ R (block q)) A e := by
  have h0 := List.all_eq_true.mp (safe hp) q (List.mem_range.mpr hq)
  have h1 : screen (board p q) = true := by
    simpa only [show ¬ q < p from hpq.not_gt,decide_false,Bool.false_or] using h0
  rw [← board_eq hp hq] at ha light ⊢
  exact screen_ok h1 ha hc e light

lemma clash {p q : ℕ} (hp : p < 38) (hq : q < 38)
    {A : Finset ℕ} (ha : A ⊆ R (block p) ∪ R (block q)) (hc : 1 < A.card) (e : ℕ)
    (light : ∀ x ∈ A, ∀ i ∈ I, R i ∩ (R (block p) ∪ R (block q)) = {x} → i = e) :
    Clash (R (block p) ∪ R (block q)) A e := by
  rcases le_total p q with h|h
  · exact local_clash hp hq h ha hc e light
  rw [union_comm] at ha light ⊢
  exact local_clash hq hp h ha hc e light

end Extra
