import Mathlib

/-
MIT License

Copyright (c) 2026 David Silver

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Source: David H. Silver, The lonely runner conjecture holds for up to twenty runners:
proofs, subproblems, barriers, and formalizations, MIT repository
https://github.com/silverdavi/lonely-runner
pinned commit fd974da2ae3005e88234f4a756561be865078f41.
This is an attributed adaptation of the unconditional k<=6 moving-runner
proof, not a new mathematical bound. The original library uses prior mathematical
results and finite-case methods of the lonely runner literature; see its source
and cited works. The proof of seven total runners is originally due to J. Barajas
and O. Serra, Electronic Journal of Combinatorics 15(1), R48 (2008),
doi:10.37236/772. Upstream formal certificate design and exact arithmetic
proof are by David Silver. This submission only adapts those permitted
sources to the requested presentation and proves the representation/time shift.
Port modifications: ordinary imports, distinct namespace, scoped resource
settings, one true prime proof per module, and splitting large certificate
trees into named constructor subtrees. All original tree expressions
are restored byte-identically when the named subtrees are substituted,
and every original prime checker remains fully verified in the kernel.
The original MIT permission and disclaimer are retained here; punctuation
in the prose quotation marks is typeset. No endorsement is asserted.
-/

namespace LRSevenPort.LonelyRunner

 
noncomputable def dist1 (x : ℝ) : ℝ := |x - round x|

theorem dist1_nonneg (x : ℝ) : 0 ≤ dist1 x := abs_nonneg _

 
theorem dist1_le_abs_sub_int (x : ℝ) (z : ℤ) : dist1 x ≤ |x - z| := round_le x z

 
theorem dist1_add_int (x : ℝ) (n : ℤ) : dist1 (x + n) = dist1 x := by
  unfold dist1
  apply le_antisymm
  · calc |x + (n : ℝ) - round (x + (n : ℝ))|
        ≤ |x + (n : ℝ) - ((round x + n : ℤ) : ℝ)| := round_le _ _
      _ = |x - round x| := by congr 1; push_cast; ring
  · calc |x - round x|
        ≤ |x - ((round (x + (n : ℝ)) - n : ℤ) : ℝ)| := round_le _ _
      _ = |x + (n : ℝ) - round (x + (n : ℝ))| := by congr 1; push_cast; ring

 
theorem dist1_neg (x : ℝ) : dist1 (-x) = dist1 x := by
  unfold dist1
  apply le_antisymm
  · calc |-x - round (-x)| ≤ |-x - ((-round x : ℤ) : ℝ)| := round_le _ _
      _ = |x - round x| := by
        rw [show -x - ((-round x : ℤ) : ℝ) = -(x - (round x : ℝ)) by push_cast; ring, abs_neg]
  · calc |x - round x| ≤ |x - ((-round (-x) : ℤ) : ℝ)| := round_le _ _
      _ = |-x - round (-x)| := by
        rw [show x - ((-round (-x) : ℤ) : ℝ) = -(-x - (round (-x) : ℝ)) by push_cast; ring, abs_neg]

 
def HasLR {K : ℕ} (v : Fin K → ℕ) : Prop :=
  ∃ t : ℝ, ∀ i, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (v i : ℝ))

 
def IsCounterexample {K : ℕ} (v : Fin K → ℕ) : Prop :=
  (∀ i, 0 < v i) ∧ ¬ HasLR v

 
def IsPrimitive {K : ℕ} (v : Fin K → ℕ) : Prop :=
  ∀ n : ℕ, (∀ i, n ∣ v i) → n = 1

 
def LRC (m : ℕ) : Prop :=
  ∀ s : Finset ℕ, s.card = m → (∀ a ∈ s, 0 < a) →
    ∃ t : ℝ, ∀ a ∈ s, 1 / ((m : ℝ) + 1) ≤ dist1 (t * (a : ℝ))

 
def HypH (K : ℕ) : Prop := ∀ m, m < K → LRC m

end LRSevenPort.LonelyRunner
