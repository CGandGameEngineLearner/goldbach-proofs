import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.MainCore
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertData.F6EvalAll
import Mathlib.Tactic.NormNum

/-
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

Source: Houlberg–Xiang v1.0.1, commit 8e45dce68bef02c196f1c9ee8a7b311cd7a301df.
https://github.com/joangorting/ainders-caccetta-haggkvist-96a-palomar
Basis/certificate adaptations attributed to Chucheng Xiang, CC-BY-4.0:
https://github.com/xccElephant/caccetta-haggkvist-f6
commit 9e7d378a9abc53816c71663adf40506f0a810d36.
https://creativecommons.org/licenses/by/4.0/ . No endorsement.
Full provenance and port modification disclosure in the entry theorem.
-/

namespace HknPort.CH96a


 
theorem exists_directed_triangle_proof (n : ℕ) (hn : 0 < n) (E : Fin n → Fin n → Prop)
    (hE : ∀ u v, E u v → ¬ E v u)
    (hdeg : ∀ v, (16933 / 50000 : ℝ) * (n : ℝ) ≤ ({w : Fin n | E v w}.ncard : ℝ)) :
    ∃ u v w, E u v ∧ E v w ∧ E w u :=
  exists_directed_triangle_of_F6_cert CertData.all_F6_strict_neg n hn E hE hdeg

 
theorem C96_le_proof : C96 ≤ 16933 / 50000 :=
  C96_le_of_finite exists_directed_triangle_proof

 
theorem C96_lt_3387_proof : C96 < 3387 / 10000 :=
  lt_of_le_of_lt C96_le_proof (by norm_num)

end HknPort.CH96a
