import Mathlib

open Finset

theorem Conjectures.PaperProblems.GiugaPrescribedNineBaseNextValues : ∀ n : ℕ, n ∈ ({690497, 51764479} : Finset ℕ) → ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧ (∀ x ∈ S, 1 < x) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧ n ∈ S := by
  intro n hn
  simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl <;>
    refine ⟨{3, 4, 5, 7, 17, 113, 163, 690497, 51764479}, 1, by norm_num, ?_, ?_, by simp⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · norm_num [Finset.sum_insert, Finset.prod_insert]
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · norm_num [Finset.sum_insert, Finset.prod_insert]

