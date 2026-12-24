import Mathlib
import Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867.Part033

/-
Refutation of Conjectures.MathEncyclopedia.SelfridgeFibonacciTest adapted from the
Mikhail Ivanov formal Baillie-PSW proof (ivanovmp/bpsw-refutation-lean, commit
abe71f253aeb301fbc12f47b8e624fccdc6270bc, DOI 10.5281/zenodo.25456332),
reusing Conjectures.ArxivProblems.HoweOrderTwo.Part004.

MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

theorem Conjectures.Cuts.Refute6c680ab9592b8aa72db0d867 : ¬ (by
  classical
  exact
    ∀ p : ℕ, Odd p → (Nat.ModEq 5 p 2 ∨ Nat.ModEq 5 p 3) → Nat.ModEq p (2^(p-1)) 1 → Nat.ModEq p (p+1).fib 0 → p.Prime) := by
  classical
  obtain ⟨N, _, _, _, _, _, _, hN⟩ := BPSW.Variants.full_with_large_prime_divisor 0
  exact (BPSW.NegFifteenFullNeighbours.not_correct_ss_ww_of_exists_full_neighbours ⟨N, hN⟩).1
