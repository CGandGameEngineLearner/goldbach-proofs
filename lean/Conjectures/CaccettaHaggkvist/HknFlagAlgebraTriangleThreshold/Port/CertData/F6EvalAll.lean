import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertData.F6EvalPack0
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertData.F6EvalPack1
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertData.F6EvalPack2
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertData.F6EvalPack3
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertData.F6EvalPack4
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertData.F6EvalPack5
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertData.F6EvalPack6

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

namespace HknPort.CH96a.CertData


 
theorem all_F6_strict_neg (j : Fin 6583) :
    ∃ dw, checkDelWit6 (BasisData.getF6 j.val) dw = true ∧
      (evalF6Graph (BasisData.getF6 j.val) dw).checkStrictNeg = true := by
  if hs0 : j.val < 164 then exact f6Eval_shard_0 j (by omega) hs0 else
  if hs1 : j.val < 329 then exact f6Eval_shard_1 j (by omega) hs1 else
  if hs2 : j.val < 493 then exact f6Eval_shard_2 j (by omega) hs2 else
  if hs3 : j.val < 658 then exact f6Eval_shard_3 j (by omega) hs3 else
  if hs4 : j.val < 822 then exact f6Eval_shard_4 j (by omega) hs4 else
  if hs5 : j.val < 987 then exact f6Eval_shard_5 j (by omega) hs5 else
  if hs6 : j.val < 1152 then exact f6Eval_shard_6 j (by omega) hs6 else
  if hs7 : j.val < 1316 then exact f6Eval_shard_7 j (by omega) hs7 else
  if hs8 : j.val < 1481 then exact f6Eval_shard_8 j (by omega) hs8 else
  if hs9 : j.val < 1645 then exact f6Eval_shard_9 j (by omega) hs9 else
  if hs10 : j.val < 1810 then exact f6Eval_shard_10 j (by omega) hs10 else
  if hs11 : j.val < 1974 then exact f6Eval_shard_11 j (by omega) hs11 else
  if hs12 : j.val < 2139 then exact f6Eval_shard_12 j (by omega) hs12 else
  if hs13 : j.val < 2304 then exact f6Eval_shard_13 j (by omega) hs13 else
  if hs14 : j.val < 2468 then exact f6Eval_shard_14 j (by omega) hs14 else
  if hs15 : j.val < 2633 then exact f6Eval_shard_15 j (by omega) hs15 else
  if hs16 : j.val < 2797 then exact f6Eval_shard_16 j (by omega) hs16 else
  if hs17 : j.val < 2962 then exact f6Eval_shard_17 j (by omega) hs17 else
  if hs18 : j.val < 3126 then exact f6Eval_shard_18 j (by omega) hs18 else
  if hs19 : j.val < 3291 then exact f6Eval_shard_19 j (by omega) hs19 else
  if hs20 : j.val < 3456 then exact f6Eval_shard_20 j (by omega) hs20 else
  if hs21 : j.val < 3620 then exact f6Eval_shard_21 j (by omega) hs21 else
  if hs22 : j.val < 3785 then exact f6Eval_shard_22 j (by omega) hs22 else
  if hs23 : j.val < 3949 then exact f6Eval_shard_23 j (by omega) hs23 else
  if hs24 : j.val < 4114 then exact f6Eval_shard_24 j (by omega) hs24 else
  if hs25 : j.val < 4278 then exact f6Eval_shard_25 j (by omega) hs25 else
  if hs26 : j.val < 4443 then exact f6Eval_shard_26 j (by omega) hs26 else
  if hs27 : j.val < 4608 then exact f6Eval_shard_27 j (by omega) hs27 else
  if hs28 : j.val < 4772 then exact f6Eval_shard_28 j (by omega) hs28 else
  if hs29 : j.val < 4937 then exact f6Eval_shard_29 j (by omega) hs29 else
  if hs30 : j.val < 5101 then exact f6Eval_shard_30 j (by omega) hs30 else
  if hs31 : j.val < 5266 then exact f6Eval_shard_31 j (by omega) hs31 else
  if hs32 : j.val < 5430 then exact f6Eval_shard_32 j (by omega) hs32 else
  if hs33 : j.val < 5595 then exact f6Eval_shard_33 j (by omega) hs33 else
  if hs34 : j.val < 5760 then exact f6Eval_shard_34 j (by omega) hs34 else
  if hs35 : j.val < 5924 then exact f6Eval_shard_35 j (by omega) hs35 else
  if hs36 : j.val < 6089 then exact f6Eval_shard_36 j (by omega) hs36 else
  if hs37 : j.val < 6253 then exact f6Eval_shard_37 j (by omega) hs37 else
  if hs38 : j.val < 6418 then exact f6Eval_shard_38 j (by omega) hs38 else
  exact f6Eval_shard_39 j (by omega) j.isLt

end HknPort.CH96a.CertData
