import Mathlib
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.Main

/-
Port of the Houlberg–Xiang directed-triangle proof, tag v1.0.1,
https://github.com/joangorting/ainders-caccetta-haggkvist-96a-palomar
commit 8e45dce68bef02c196f1c9ee8a7b311cd7a301df.
The theorem and its certificate are the work of Anders Houlberg and Chucheng Xiang,
not new bounds claimed by this submission. The adaptation weakens the certified
16933/50000 threshold to the requested 3465/10000; it changes graph representation
by reindexing and by separating the case of directed two-cycles.
Adapted order-6 basis indexing and certificate structures/tables by Chucheng Xiang:
Improved Out-Degree Density Thresholds for the Caccetta–Häggkvist Conjecture via
Exact-Rational Order-6 Flag Algebra Certificates (December 1, 2026),
doi:10.5281/zenodo.24792731, aiXiv:2612.01073,
https://github.com/xccElephant/caccetta-haggkvist-f6
commit 9e7d378a9abc53816c71663adf40506f0a810d36.
Paper, F6 basis graph data and exact-rational certificates licensed CC-BY-4.0:
https://creativecommons.org/licenses/by/4.0/ ; verification scripts MIT.
Chucheng Xiang has not been contacted and does not endorse the formalization
or its modifications. Provided as-is without warranties.
Houlberg formalized the finite pullback argument, exhaustive coverage and
factored exact integer certificate (43 PSD blocks) in the original project.
Port modifications: ordinary imported modules instead of module-mode declarations,
no compiler-specific inlining directives, local resource options, certificate
modules combined or divided only on complete declaration boundaries,
unique namespace, and direct frozen-statement adapter. Mathematical certificates
and all checking steps are retained and reverified. Original sources and notices
remain available at the pinned upstream repository.

MIT License

Copyright (c) 2026 Anders Houlberg
Copyright (c) 2026 Chucheng Xiang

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


theorem Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    ∀ A r, Prem A r → 3465 * Fintype.card V ≤ 10000 * r → Cycle A 2 ∨ Cycle A 3) := by
  classical
  intro V _ _
  dsimp only
  intro A r hPrem hDensity
  obtain ⟨hr,hloop,hdeg⟩ := hPrem
  by_cases htwo : ∃ u v, A u v ∧ A v u
  · obtain ⟨u,v,huv,hvu⟩ := htwo
    have hne : u ≠ v := by intro h; subst v; exact hloop u huv
    left
    refine ⟨![u,v],?_,?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i
      · exact huv
      · exact hvu
  · right
    let n := Fintype.card V
    let e := Fintype.equivFin V
    let E : Fin n → Fin n → Prop := fun u v=> A (e.symm u) (e.symm v)
    have hn : 0<n := Fintype.card_pos
    have hE : ∀ u v, E u v → ¬ E v u := by
      intro u v h h'
      exact htwo ⟨e.symm u,e.symm v,h,h'⟩
    have hD : ∀ u, (16933/50000:ℝ)*(n:ℝ) ≤ ({v : Fin n | E u v}.ncard:ℝ) := by
      intro u
      let S := (Finset.univ : Finset V).filter (A (e.symm u))
      have hSet : {v : Fin n | E u v} = ↑(S.map e.toEmbedding) := by
        ext y
        simp [S,E]
      rw [hSet,Set.ncard_coe_finset,Finset.card_map]
      have hd : r ≤ S.card := hdeg (e.symm u)
      have hd' : (r:ℝ)≤S.card := by exact_mod_cast hd
      have hh : (3465:ℝ)*(n:ℝ) ≤ 10000*(r:ℝ) := by exact_mod_cast hDensity
      nlinarith [show 0≤(n:ℝ) by positivity]
    obtain ⟨u,v,w,huv,hvw,hwu⟩ := HknPort.CH96a.exists_directed_triangle_proof n hn E hE hD
    have huv' : e.symm u ≠ e.symm v := by
      intro h
      have he : A (e.symm u) (e.symm v) := huv
      rw [← h] at he
      exact hloop _ he
    have hvw' : e.symm v ≠ e.symm w := by
      intro h
      have he : A (e.symm v) (e.symm w) := hvw
      rw [← h] at he
      exact hloop _ he
    have hwu' : e.symm w ≠ e.symm u := by
      intro h
      have he : A (e.symm w) (e.symm u) := hwu
      rw [← h] at he
      exact hloop _ he
    refine ⟨![e.symm u,e.symm v,e.symm w],?_,?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i
      · exact huv
      · exact hvw
      · exact hwu
