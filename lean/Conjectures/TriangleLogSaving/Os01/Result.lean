import Conjectures.TriangleLogSaving.Os01.Upper
import Conjectures.TriangleLogSaving.Os01.Lower

namespace OS01
open Finset OL.Law
open scoped Classical

lemma bound {F : Finset (Finset ℕ)} (sub : F ⊆ laws)
    {M : Finset (Finset ℕ)} (hm : accepts F M)
    {W : Finset ℕ} (hw : W ∈ F) (ho : Odd (W ∩ r 30).card) :
    9 ≤ M.card ∧ (12 ∈ W → 10 ≤ M.card) := by
  obtain ⟨j,hj,eq⟩ := Coord.classify (sub hw)
  have ht := (odd_test (sub hw)).mp ho
  rw [eq] at ht
  obtain ⟨hi,hh⟩ := pick_odd j hj ht
  have h : (if j ∈ highIDs then 10 else 9) ≤ M.card := by
    apply lower_case hm.1 hm.2.1 hi
    intro C hc
    rw [← eq]
    exact (dot_even (sub hw) C).mpr (hm.2.2 C hc W hw)
  constructor
  · split at h <;> omega
  · intro h₁
    have h₂ := (mem_mark W 12).mpr h₁
    rw [eq] at h₂
    rwa [ite_eq_left (hh.mp h₂)] at h

theorem result (F : Finset (Finset ℕ)) (sub : F ⊆ laws) (_h0 : ∅ ∈ F)
    (cl : ∀ X ∈ F, ∀ Y ∈ F, (X \ Y) ∪ (Y \ X) ∈ F) :
    sharp (accepts F) (if high F then 10 else if mid F then 9 else 6) := by
  split
  next h =>
    refine ⟨upper sub (by decide) (by intro e; omega) (by intro e; omega), ?_⟩
    obtain ⟨W,hw,ho,hm⟩ := h
    exact fun _ hM => (bound sub hM hw ho).2 hm
  next h =>
    split
    next m =>
      refine ⟨upper sub (by decide) (by intro e; omega) (fun _ => avoid sub cl h m), ?_⟩
      obtain ⟨W,hw,ho⟩ := m
      exact fun _ hM => (bound sub hM hw ho).1
    next m =>
      refine ⟨upper sub (by decide) (fun _ => m) (by intro e; omega), ?_⟩
      exact fun _ hM => lower_low hM.1 hM.2.1

end OS01
