import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertData.F6EvalCore
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.FinitePullback
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.PermPartitions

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

open HknPort.CH96a.CertData


 
noncomputable def f5Rep (G : Fin 5 → Fin 5 → Bool) : Option (Fin 317 × Equiv.Perm (Fin 5)) :=
  by
    classical
    exact if h : ∃ h5 : Fin 317, ∃ τ : Equiv.Perm (Fin 5),
        ∀ u v : Fin 5, G u v = (getF5G h5.val).toRel (τ u).castSucc (τ v).castSucc
      then some (Classical.choose h, Classical.choose (Classical.choose_spec h))
      else none

 
noncomputable def wLam5 (G : Fin 5 → Fin 5 → Bool) : SVal × Nat :=
  match f5Rep G with
  | some (h5, τ) => lookupF5Lam (R8Tree.get3 [] F5LamTree h5.val) (τ 0).val
  | none => (SVal.zero, 0)

 
noncomputable def wBeta5 (G : Fin 5 → Fin 5 → Bool) : Nat :=
  match f5Rep G with
  | some (h5, τ) => lookupF5Beta (R8Tree.get3 [] F5BetaTree h5.val) (τ 0).val (τ 1).val
  | none => 0

 
noncomputable def wT3_5 (G : Fin 5 → Fin 5 → Bool) : Nat :=
  match f5Rep G with
  | some (h5, τ) => (lookupF5T3 (R8Tree.get3 [] F5T3Tree h5.val) (τ 0).val (τ 1).val (τ 2).val).2.1
  | none => 0

 
def sinkWeight (m d : ℕ) (anyIn allOut : Bool) : ℤ :=
  (if !anyIn && !allOut then (m : ℤ) else 0) - (if !allOut then (d : ℤ) else 0)


 
def rawF5AndG2Chi (m d : ℕ) (H : Fin 6 → Fin 6 → Bool) : ℤ :=
  let g := G6.ofRel H
  let base5 := evalAB m d (evalRaw5At g 0 1 2 3 4)
  let chiLam4 : ℤ :=
    if H 0 4 && H 0 5 && !H 4 5 && !H 5 4 then
      (m : ℤ) * ((R8Tree.get4 (0 : Nat) G2Lam4Tree (g.code4 0 1 2 3) : Nat) : ℤ)
    else 0
  let chiBeta4 : ℤ :=
    if H 1 0 && H 0 4 && H 0 5 && H 1 4 && H 1 5 && !H 4 5 && !H 5 4 then
      (m : ℤ) * ((R8Tree.get3 (0 : Nat) G2Beta4Tree (R8Tree.get3 0 F4BetaIdxTree (g.code4_2 0 1 2 3)) : Nat) : ℤ)
    else 0
  let c012 := g.code3 0 1 2
  let chiT3 : ℤ :=
    if (c012 == 12 || c012 == 13) &&
       H 0 4 && H 1 4 && H 2 4 && H 0 5 && H 1 5 && H 2 5 && !H 4 5 && !H 5 4 then
      let c4 := g.code4_3 0 1 2 3
      let w := if c012 == 12 then R8Tree.get2 0 G2T3_2Tree (R8Tree.get2 0 T3FlagIdxTree_2 c4)
               else R8Tree.get2 0 G2T3_5Tree (R8Tree.get2 0 T3FlagIdxTree_5 c4)
      (m : ℤ) * (w : ℤ)
    else 0
  base5 + chiLam4 + chiBeta4 + chiT3

 
noncomputable def rawF5Edge6 (m d : ℕ) (H : Fin 6 → Fin 6 → Bool) : ℤ :=
  let G5H : Fin 5 → Fin 5 → Bool := fun u v => H u.castSucc v.castSucc
  let g := G6.ofRel H
  
  let (bv, yLam) := wLam5 G5H
  let termOutReg : ℤ := bv.toInt * ((if H 0 5 then (m : ℤ) else 0) - (d : ℤ))
  let termLam5 : ℤ := (yLam : ℤ) * sinkWeight m d (H 5 0) (H 0 5)
  
  let yBeta := wBeta5 G5H
  let termBeta5 : ℤ := (yBeta : ℤ) * sinkWeight m d (H 5 0 || H 5 1) (H 0 5 && H 1 5)
  
  let yT3 := wT3_5 G5H
  let termT3_5 : ℤ := (yT3 : ℤ) * sinkWeight m d (H 5 0 || H 5 1 || H 5 2) (H 0 5 && H 1 5 && H 2 5)
  
  let termP5 : ℤ :=
    if H 1 0 && H 2 0 && H 3 0 && H 4 0 then
      let yw := R8Tree.get4 0 YP5CodeTree (g.code4 1 2 3 4)
      (yw : ℤ) * sinkWeight m d
        (H 5 0 || H 5 1 || H 5 2 || H 5 3 || H 5 4)
        (H 0 5 && H 1 5 && H 2 5 && H 3 5 && H 4 5)
    else 0
  termOutReg + termLam5 + termBeta5 + termT3_5 + termP5

 
def rawE33 (m : ℕ) (H : Fin 6 → Fin 6 → Bool) : ℤ :=
  let g := G6.ofRel H
  let i1 := R8Tree.get2 0 F3IdxTree (g.code3 0 1 2)
  let i2 := R8Tree.get2 0 F3IdxTree (g.code3 3 4 5)
  (m : ℤ) * (PSD.Qfn_e33 i1 i2).toInt

 
def rawBetaNe44 (m : ℕ) (H : Fin 6 → Fin 6 → Bool) : ℤ :=
  let g := G6.ofRel H
  if H 1 0 then
    let i1 := R8Tree.get3 0 F4BetaIdxTree (g.code4_2 0 1 2 3)
    let i2 := R8Tree.get3 0 F4BetaIdxTree (g.code4_2 0 1 4 5)
    (m : ℤ) * (PSD.Qfn_beta44 i1 i2).toInt
  else if !H 0 1 then
    let i1 := R8Tree.get3 0 F4NeIdxTree (g.code4_2 0 1 2 3)
    let i2 := R8Tree.get3 0 F4NeIdxTree (g.code4_2 0 1 4 5)
    (m : ℤ) * (PSD.Qfn_ne44 i1 i2).toInt
  else 0

 
def rawWSOS (m d : ℕ) (H : Fin 6 → Fin 6 → Bool) : ℤ :=
  let g := G6.ofRel H
  let c012 := g.code3 0 1 2
  let sw3 := sinkWeight m d (H 5 0 || H 5 1 || H 5 2) (H 0 5 && H 1 5 && H 2 5)
  let sw02 := sinkWeight m d (H 5 0 || H 5 2) (H 0 5 && H 2 5)
  let sw21 := sinkWeight m d (H 5 2 || H 5 1) (H 2 5 && H 1 5)
  let sw20 := sinkWeight m d (H 5 2 || H 5 0) (H 2 5 && H 0 5)
  if c012 == 12 then
    let i3 := R8Tree.get2 0 T3FlagIdxTree_2 (g.code4_3 0 1 2 3)
    let i4 := R8Tree.get2 0 T3FlagIdxTree_2 (g.code4_3 0 1 2 4)
    (PSD.Qfn_wsos_t3_2_fsig i3 i4).toInt * sw3 +
      (PSD.Qfn_wsos_t3_2_fbeta_0to2 i3 i4).toInt * sw02
  else if c012 == 21 then
    let i3 := R8Tree.get2 0 T3FlagIdxTree_3 (g.code4_3 0 1 2 3)
    let i4 := R8Tree.get2 0 T3FlagIdxTree_3 (g.code4_3 0 1 2 4)
    (PSD.Qfn_wsos_t3_3_fbeta_0to2 i3 i4).toInt * sw02 +
      (PSD.Qfn_wsos_t3_3_fbeta_2to1 i3 i4).toInt * sw21
  else if c012 == 24 then
    let i3 := R8Tree.get2 0 T3FlagIdxTree_4 (g.code4_3 0 1 2 3)
    let i4 := R8Tree.get2 0 T3FlagIdxTree_4 (g.code4_3 0 1 2 4)
    (PSD.Qfn_wsos_t3_4_fbeta_2to0 i3 i4).toInt * sw20
  else if c012 == 13 then
    let i3 := R8Tree.get2 0 T3FlagIdxTree_5 (g.code4_3 0 1 2 3)
    let i4 := R8Tree.get2 0 T3FlagIdxTree_5 (g.code4_3 0 1 2 4)
    (PSD.Qfn_wsos_t3_5_fsig i3 i4).toInt * sw3 +
      (PSD.Qfn_wsos_t3_5_fbeta_0to2 i3 i4).toInt * sw02
  else 0

 
def rawSinkT4Extra (m d : ℕ) (H : Fin 6 → Fin 6 → Bool) (i4 : Nat)
    (yTree : R8Tree Nat) (g3 : Nat × Nat × Nat) : ℤ :=
  let in4 := H 4 0 || H 4 1 || H 4 2 || H 4 3
  let out4 := H 0 4 && H 1 4 && H 2 4 && H 3 4
  let in5 := H 5 0 || H 5 1 || H 5 2 || H 5 3
  let out5 := H 0 5 && H 1 5 && H 2 5 && H 3 5
  let yv := R8Tree.get3 0 yTree i4
  let linTerm : ℤ := (yv : ℤ) * sinkWeight m d in5 out5
  let (pi, wi, mui) := g3
  let coneTerm : ℤ :=
    (pi : ℤ) * (m : ℤ) +
    (if out4 && out5 && !H 4 5 && !H 5 4 then (wi : ℤ) * (m : ℤ) else 0) +
    (mui : ℤ) * ((if !in4 && !out4 then (m : ℤ) else 0) - (d : ℤ))
  linTerm + coneTerm


 
def rawT4 (m d : ℕ) (H : Fin 6 → Fin 6 → Bool) : ℤ :=
  let g := G6.ofRel H
  match matchSig4 (g.code4 0 1 2 3) with
  | none => 0
  | some t =>
    let i4 := getT4FlagIdx t (g.code5_4 0 1 2 3 4)
    let i5 := getT4FlagIdx t (g.code5_4 0 1 2 3 5)
    let sosTerm : ℤ := (m : ℤ) * (getQt4 t i4 i5).toInt
    let extra : ℤ :=
      if t == 6 then rawSinkT4Extra m d H i4 T4SinkY6Tree_6 g3Cone_6
      else if t == 12 then rawSinkT4Extra m d H i4 T4SinkY6Tree_12 g3Cone_12
      else if t == 22 then rawSinkT4Extra m d H i4 T4SinkY6Tree_22 g3Cone_22
      else if t == 24 then rawSinkT4Extra m d H i4 T4SinkY6Tree_24 g3Cone_24
      else if t == 27 then rawSinkT4Extra m d H i4 T4SinkY6Tree_27 g3Cone_27
      else if t == 31 then rawSinkT4Extra m d H i4 T4SinkY6Tree_31 g3Cone_31
      else 0
    sosTerm + extra

 
noncomputable def certRaw (m d : ℕ) (H : Fin 6 → Fin 6 → Bool) : ℤ :=
  rawF5AndG2Chi m d H + rawF5Edge6 m d H + rawE33 m H +
    rawBetaNe44 m H + rawWSOS m d H + rawT4 m d H

 
noncomputable def certSym (m d : ℕ) (H : Fin 6 → Fin 6 → Bool) : ℤ :=
  ∑ π : Equiv.Perm (Fin 6), certRaw m d (fun u v => H (π u) (π v))

end HknPort.CH96a
