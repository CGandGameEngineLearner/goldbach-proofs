import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.BasisData
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.BasisF6Part2
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.Coverage.CovCore
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.Coverage.CovSmall
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.Coverage.CovF6Pack0
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.Coverage.CovF6Pack1
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.Coverage.CovF6Pack2
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.Coverage.CovF6Pack3
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.Coverage.CovF6Pack4
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.Coverage.CovF6Pack5
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.Coverage.CovF6Pack6
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.Coverage.CovF6Pack7
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.Coverage.CovF6Pack8
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.Coverage.CovF6Pack9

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

namespace HknPort.CH96a.Coverage

open HknPort.CH96a.BasisData


 
theorem exists_iso_F6 : ∀ R : Fin 6 → Fin 6 → Bool, IsC3Free R →
    ∃ j : Fin 6583, Iso R (fun u v => (getF6 j.val).edge u.val v.val) :=
  coverage_step (k := 5) (M := 317) (N := 6583) (by omega) getF5 getF6 cov_F5 fun i => by
    if hs0 : i.val < 15 then exact covF6_shard_0 i (by omega) hs0 else
    if hs1 : i.val < 31 then exact covF6_shard_1 i (by omega) hs1 else
    if hs2 : i.val < 47 then exact covF6_shard_2 i (by omega) hs2 else
    if hs3 : i.val < 63 then exact covF6_shard_3 i (by omega) hs3 else
    if hs4 : i.val < 79 then exact covF6_shard_4 i (by omega) hs4 else
    if hs5 : i.val < 95 then exact covF6_shard_5 i (by omega) hs5 else
    if hs6 : i.val < 110 then exact covF6_shard_6 i (by omega) hs6 else
    if hs7 : i.val < 126 then exact covF6_shard_7 i (by omega) hs7 else
    if hs8 : i.val < 142 then exact covF6_shard_8 i (by omega) hs8 else
    if hs9 : i.val < 158 then exact covF6_shard_9 i (by omega) hs9 else
    if hs10 : i.val < 174 then exact covF6_shard_10 i (by omega) hs10 else
    if hs11 : i.val < 190 then exact covF6_shard_11 i (by omega) hs11 else
    if hs12 : i.val < 206 then exact covF6_shard_12 i (by omega) hs12 else
    if hs13 : i.val < 221 then exact covF6_shard_13 i (by omega) hs13 else
    if hs14 : i.val < 237 then exact covF6_shard_14 i (by omega) hs14 else
    if hs15 : i.val < 253 then exact covF6_shard_15 i (by omega) hs15 else
    if hs16 : i.val < 269 then exact covF6_shard_16 i (by omega) hs16 else
    if hs17 : i.val < 285 then exact covF6_shard_17 i (by omega) hs17 else
    if hs18 : i.val < 301 then exact covF6_shard_18 i (by omega) hs18 else
    exact covF6_shard_19 i (by omega) i.isLt

end HknPort.CH96a.Coverage
