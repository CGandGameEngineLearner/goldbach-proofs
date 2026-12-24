import Mathlib
import Conjectures.LonelyRunner.SmallRunnerCountsThroughSeven.Port.Search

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

namespace LRSevenPort.LonelyRunner.Search

variable {X : Type*} [DecidableEq X]


 
theorem sum_sublist_le_take (l : List ℕ) :
    ∀ (l' : List ℕ) (s : ℕ), l.Pairwise (· ≥ ·) → l'.Sublist l → l'.length ≤ s →
      l'.sum ≤ (l.take s).sum := by
  induction l with
  | nil =>
    intro l' s _ hsub _
    rw [List.sublist_nil] at hsub
    rw [hsub]
    simp
  | cons a t ih =>
    intro l' s hsort hsub hlen
    cases l' with
    | nil => simp
    | cons b l'' =>
      cases s with
      | zero => simp at hlen
      | succ s =>
        have hlen' : l''.length ≤ s := by simpa using hlen
        have ht : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hsort).2
        have hab : b ≤ a ∧ l''.Sublist t := by
          cases hsub with
          | cons _ h =>
            exact ⟨(List.pairwise_cons.mp hsort).1 b (h.subset (by simp)),
              (List.sublist_cons_self b l'').trans h⟩
          | cons_cons _ h => exact ⟨le_refl _, h⟩
        obtain ⟨hba, hsubt⟩ := hab
        have hrec := ih l'' s ht hsubt hlen'
        simp only [List.take_succ_cons, List.sum_cons]
        omega

 
def topSum (f : X → ℕ) (R : Finset X) (s : ℕ) : ℕ :=
  (((R.val.map f).sort (· ≥ ·)).take s).sum

 
theorem isTop_topSum (f : X → ℕ) (R : Finset X) (s : ℕ) : IsTop f R s (topSum f R s) := by
  intro Y hY hcard
  unfold topSum
  have hsorted : ((R.val.map f).sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hle : Y.val.map f ≤ R.val.map f := Multiset.map_le_map (Finset.val_le_iff.mpr hY)
  have hle' : (((Y.val.map f).toList : List ℕ) : Multiset ℕ)
      ≤ (((R.val.map f).sort (· ≥ ·) : List ℕ) : Multiset ℕ) := by
    rw [Multiset.coe_toList, Multiset.sort_eq]
    exact hle
  obtain ⟨l, hperm, hsub⟩ := Multiset.coe_le.mp hle'
  have hsum : ∑ y ∈ Y, f y = l.sum := by
    rw [hperm.sum_eq, Multiset.sum_toList]
    rfl
  have hlen : l.length ≤ s := by
    rw [hperm.length_eq, Multiset.length_toList, Multiset.card_map]
    exact hcard
  rw [hsum]
  exact sum_sublist_le_take _ l s hsorted hsub hlen

 
theorem prune_B_topSum {T : Type*} [DecidableEq T] [Fintype T] {A : X → Finset T} {K : ℕ}
    {S R : Finset X} (w : T → ℕ)
    (hfail : topSum (gain A w (uncov A S)) R (K - S.card) < ∑ t ∈ uncov A S, w t) :
    ∀ C, ¬ InE A K S R C :=
  prune_B w _ (isTop_topSum _ R _) hfail

theorem prune_E_topSum {T : Type*} [DecidableEq T] [Fintype T] {A : X → Finset T} {K : ℕ}
    {S R : Finset X} (w : T → ℕ) (x : X)
    (hfail : gain A w (uncov A S) x + topSum (gain A w (uncov A S)) R (K - S.card - 1)
      < ∑ t ∈ uncov A S, w t) :
    ∀ C, InE A K S R C → C \ S ⊆ R.erase x :=
  prune_E w x _ (isTop_topSum _ R _) hfail

end LRSevenPort.LonelyRunner.Search
