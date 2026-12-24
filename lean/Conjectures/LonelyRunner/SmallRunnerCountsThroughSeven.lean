import Mathlib
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.LRC6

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


open LRSevenPort.LonelyRunner

private theorem dist_le_frac_min (x : ℝ) :
    dist1 x ≤ min (Int.fract x) (1-Int.fract x) := by
  apply le_min
  · have h := dist1_le_abs_sub_int x ⌊x⌋
    change dist1 x ≤ |Int.fract x| at h
    rwa [abs_of_nonneg (Int.fract_nonneg x)] at h
  · have h := dist1_le_abs_sub_int x (⌊x⌋+1)
    push_cast at h
    have he : x-(↑⌊x⌋+1) = -(1-Int.fract x) := by unfold Int.fract; ring
    rw [he,abs_neg,abs_of_nonneg (sub_nonneg.mpr (Int.fract_lt_one x).le)] at h
    exact h

theorem Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  let PrimIntLRC : ℕ → Prop := fun M =>
    ∀ w : Fin (M - 1) → ℕ, StrictMono w → (∀ k : Fin (M - 1), 0 < w k) →
      Finset.univ.gcd w = 1 →
      ∃ t : ℝ, 0 < t ∧ ∀ k : Fin (M - 1), 1 / (M : ℝ) ≤ ρ ((w k : ℝ) * t)
  exact ∀ M : ℕ, 2 ≤ M → M ≤ 7 → PrimIntLRC M) := by
  classical
  dsimp only
  intro M hM hM7 w hw hp _hg
  let s := Finset.univ.image w
  have hcard : s.card=M-1 := by
    unfold s
    rw [Finset.card_image_of_injective _ hw.injective]
    simp
  have hp' : ∀ a∈s, 0<a := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact hp i
  obtain ⟨t,ht⟩ := hypH_seven (M-1) (by omega) s hcard hp'
  let n : ℤ := ⌈-t⌉+1
  have hn : 0 < t+(n:ℝ) := by
    have hh := Int.le_ceil (-t)
    dsimp [n]
    push_cast
    linarith
  refine ⟨t+(n:ℝ),hn,?_⟩
  intro k
  have htk := ht (w k) (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
  have hM' : ((M-1:ℕ):ℝ)+1=(M:ℝ) := by exact_mod_cast Nat.sub_add_cancel (show 1≤M by omega)
  rw [hM'] at htk
  have hshift : (w k:ℝ)*(t+(n:ℝ)) = t*(w k:ℝ)+((n*(w k:ℤ):ℤ):ℝ) := by push_cast; ring
  apply le_trans htk
  rw [hshift]
  have hperiod := dist1_add_int (t*(w k:ℝ)) (n*(w k:ℤ))
  exact hperiod.ge.trans (dist_le_frac_min _)
