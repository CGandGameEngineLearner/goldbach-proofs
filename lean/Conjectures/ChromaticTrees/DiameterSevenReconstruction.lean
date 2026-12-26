import Conjectures.ChromaticTrees.DiameterSevenReconstruction.Reconstruction

/-
Shuhao Yan (@top-ace), Nankai University, 2026
Trees of diameter seven are determined by their chromatic symmetric functions
Version 2.0.0, https://doi.org/10.5281/zenodo.25654164
https://github.com/top-ace/stanley-tree-diameter7/tree/v2.0.0/lean

This adaptation groups the modules used by D7.diameter_seven and
specializes that result to the finite palettes of the frozen statement.
The source sections are labelled with their original module names.
The MIT grant below applies to this proof bundle except for the
EdgeSplit helper, which retains the Apache License, Version 2.0.
The complete Apache license is in the repository's LICENSE file.

MIT License

Copyright (c) 2026 Shuhao Yan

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
-/

theorem Conjectures.ChromaticTrees.DiameterSevenReconstruction : (by
  classical
  let chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
    ∑ c : (Fin n → Fin k),
      if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, MvPolynomial.X (c v) else 0
  let OrdinaryCSFEq {n m : ℕ} (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) : Prop :=
    ∀ k : ℕ, chromSymPoly T k = chromSymPoly T' k
  exact ∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
    T.IsTree → T'.IsTree → T.diam = 7 → OrdinaryCSFEq T T' → Nonempty (T ≃g T')) := by
  classical
  intro chromSymPoly OrdinaryCSFEq n m T U hT hU hd e
  dsimp only [OrdinaryCSFEq, chromSymPoly] at e
  apply D7.diameter_seven hT hU hd
  intro k
  unfold D7.chromatic D7.Colours.proper
  convert e k using 1 <;> refine Finset.sum_congr (by ext c; simp) ?_ <;> intro f _ <;>
    split <;> rfl
