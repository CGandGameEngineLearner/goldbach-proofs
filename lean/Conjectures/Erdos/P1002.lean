import Kwon1002.FormalConjectures

/-!
# Erdős Problem 1002

This file closes the desk task for Erdős problem 1002 by importing the complete Lean
development of Sangyoon Kwon's proof, included with this pull request under `Kwon1002/`
and `Erdos1002/`.

Provenance: the development is adapted from the public repository
`ronut01/erdos1002-lean` (Apache-2.0), which formalises Kwon's manuscript. Its
`Challenge.lean` copies the Formal Conjectures statement verbatim, and
`Kwon1002.FormalConjectures.erdos_1002` proves that statement. The frozen desk
statement is that same Formal Conjectures statement, so the imported theorem is
used directly.

The single-file size limit for the automated submission channel does not apply to
this pull request, which is submitted for maintainer review.
-/

theorem Conjectures.Erdos.P1002 :
    (letI := Classical.propDecidable;
    open Real Set Filter Finset MeasureTheory Topology in
    ∃ g : ℝ → ℝ, Monotone g ∧
    Tendsto g atBot (𝓝 0) ∧
    Tendsto g atTop (𝓝 1) ∧
    letI f :=  fun (α : ℝ) (n : ℕ) ↦
      (1 / log n) * ∑ k ∈ Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * k))
    ∀ c : ℝ, Tendsto (fun (n : ℕ) ↦ (volume { α | α ∈ Ioo (0 : ℝ) 1 ∧ f α n ≤ c }).toReal)
      atTop (𝓝 (g c))) := by
  exact Kwon1002.FormalConjectures.erdos_1002
