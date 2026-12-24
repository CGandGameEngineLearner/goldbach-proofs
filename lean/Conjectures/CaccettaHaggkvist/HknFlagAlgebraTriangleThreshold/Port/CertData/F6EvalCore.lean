import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.BasisF6Part2
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertData.F5CheckCore
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.PSD.PSDAll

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


 
structure DelWit6 where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  w5 : Nat
  deriving DecidableEq

def pow2_6 (v : Nat) : Nat :=
  match v with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | _ => 0

 
def matchesF5OnG6 (g5 h : G6) (v0 v1 v2 v3 v4 : Nat) : Bool :=
  let vs (i : Nat) := match i with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | _ => v4
  let chk (i j : Nat) := (g5.edge i j == h.edge (vs i) (vs j))
  chk 0 1 && chk 0 2 && chk 0 3 && chk 0 4 &&
  chk 1 0 && chk 1 2 && chk 1 3 && chk 1 4 &&
  chk 2 0 && chk 2 1 && chk 2 3 && chk 2 4 &&
  chk 3 0 && chk 3 1 && chk 3 2 && chk 3 4 &&
  chk 4 0 && chk 4 1 && chk 4 2 && chk 4 3 &&
  chk 0 0 && chk 1 1 && chk 2 2 && chk 3 3 && chk 4 4

def checkDelWit1 (h : G6) (ex w : Nat) : Bool :=
  let h5 := w % 512
  let x1 := w / 512; let v0 := x1 % 8
  let x2 := x1 / 8;  let v1 := x2 % 8
  let x3 := x2 / 8;  let v2 := x3 % 8
  let x4 := x3 / 8;  let v3 := x4 % 8
  let v4 := (x4 / 8) % 8
  Nat.blt h5 317 &&
  Nat.blt v0 6 && Nat.blt v1 6 && Nat.blt v2 6 && Nat.blt v3 6 && Nat.blt v4 6 &&
  (pow2_6 v0 + pow2_6 v1 + pow2_6 v2 + pow2_6 v3 + pow2_6 v4 + pow2_6 ex == 63) &&
  matchesF5OnG6 (getF5G h5) h v0 v1 v2 v3 v4

def checkDelWit6 (h : G6) (dw : DelWit6) : Bool :=
  checkDelWit1 h 0 dw.w0 && checkDelWit1 h 1 dw.w1 && checkDelWit1 h 2 dw.w2 &&
  checkDelWit1 h 3 dw.w3 && checkDelWit1 h 4 dw.w4 && checkDelWit1 h 5 dw.w5

def pick3 (x0 x1 x2 i : Nat) : Nat :=
  match i with | 0 => x0 | 1 => x1 | _ => x2

def pick4 (x0 x1 x2 x3 i : Nat) : Nat :=
  match i with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3

def pick5 (v0 v1 v2 v3 v4 i : Nat) : Nat :=
  match i with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | _ => v4

 
def addSinkWeighted (acc : ABVal) (q : SVal) (anyIn allOut : Bool) : ABVal :=
  if !anyIn then
    if !allOut then (acc.addA q).addB q.neg'
    else acc
  else
    acc.addB q.neg'

 
def evalDel1 (h : G6) (ex w : Nat) (acc : ABVal) : ABVal :=
  let h5 := w % 512
  let x1 := w / 512; let v0 := x1 % 8
  let x2 := x1 / 8;  let v1 := x2 % 8
  let x3 := x2 / 8;  let v2 := x3 % 8
  let x4 := x3 / 8;  let v3 := x4 % 8
  let v4 := (x4 / 8) % 8
  let acc := (acc.addA (R8Tree.get3 ⟨0,0⟩ A5Tree h5)).addB (R8Tree.get3 ⟨0,0⟩ B5Tree h5)
  
  let acc := (R8Tree.get3 [] F5LamTree h5).foldl (fun a (r, bv, yv) =>
    let vr := pick5 v0 v1 v2 v3 v4 r
    let b24 := bv.scale 24
    let y24 := 24 * yv
    if h.edge vr ex then (a.addA b24).addB b24.neg'
    else if h.edge ex vr then (a.addB b24.neg').addBneg y24
    else ((a.addApos y24).addB b24.neg').addBneg y24) acc
  
  let acc := (R8Tree.get3 [] F5BetaTree h5).foldl (fun a (r0, r1, yv) =>
    let u0 := pick5 v0 v1 v2 v3 v4 r0
    let u1 := pick5 v0 v1 v2 v3 v4 r1
    let y6 := 6 * yv
    let inEx := h.edge ex u0 || h.edge ex u1
    let outAll := h.edge u0 ex && h.edge u1 ex
    if !inEx then (if !outAll then (a.addApos y6).addBneg y6 else a)
    else a.addBneg y6) acc
  
  let acc := (R8Tree.get3 [] F5T3Tree h5).foldl (fun a (t, r0, r1, r2, yv, ic) =>
    let u0 := pick5 v0 v1 v2 v3 v4 r0
    let u1 := pick5 v0 v1 v2 v3 v4 r1
    let u2 := pick5 v0 v1 v2 v3 v4 r2
    let a :=
      if yv == 0 then a
      else
        let y2 := 2 * yv
        let inEx := h.edge ex u0 || h.edge ex u1 || h.edge ex u2
        let outAll := h.edge u0 ex && h.edge u1 ex && h.edge u2 ex
        if !inEx then (if !outAll then (a.addApos y2).addBneg y2 else a)
        else a.addBneg y2
    if ic then
      let c := h.code4_3 u0 u1 u2 ex
      let wi := if t == 2 then R8Tree.get2 0 G2T3_2Tree (R8Tree.get2 0 T3FlagIdxTree_2 c)
                else R8Tree.get2 0 G2T3_5Tree (R8Tree.get2 0 T3FlagIdxTree_5 c)
      a.addApos (2 * wi)
    else a) acc
  
  (R8Tree.get3 [] F5P5Tree h5).foldl (fun a (_sv, yw) =>
    let inEx := h.edge ex v0 || h.edge ex v1 || h.edge ex v2 || h.edge ex v3 || h.edge ex v4
    let outAll := h.edge v0 ex && h.edge v1 ex && h.edge v2 ex && h.edge v3 ex && h.edge v4 ex
    if !inEx then (if !outAll then (a.addApos yw).addBneg yw else a)
    else a.addBneg yw) acc


def e33HalfSplits : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(0,1,2,3,4,5), (0,1,3,2,4,5), (0,1,4,2,3,5), (0,1,5,2,3,4), (0,2,3,1,4,5), (0,2,4,1,3,5), (0,2,5,1,3,4), (0,3,4,1,2,5), (0,3,5,1,2,4), (0,4,5,1,2,3)]
def e33Splits : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(0,1,2,3,4,5), (0,1,3,2,4,5), (0,1,4,2,3,5), (0,1,5,2,3,4), (0,2,3,1,4,5), (0,2,4,1,3,5), (0,2,5,1,3,4), (0,3,4,1,2,5), (0,3,5,1,2,4), (0,4,5,1,2,3), (1,2,3,0,4,5), (1,2,4,0,3,5), (1,2,5,0,3,4), (1,3,4,0,2,5), (1,3,5,0,2,4), (1,4,5,0,2,3), (2,3,4,0,1,5), (2,3,5,0,1,4), (2,4,5,0,1,3), (3,4,5,0,1,2)]
def lam43List_0 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(0,1,2,3,4,5), (0,1,2,4,3,5), (0,1,2,5,3,4), (0,1,3,4,2,5), (0,1,3,5,2,4), (0,1,4,5,2,3), (0,2,3,4,1,5), (0,2,3,5,1,4), (0,2,4,5,1,3), (0,3,4,5,1,2), (1,0,2,3,4,5), (1,0,2,4,3,5), (1,0,2,5,3,4), (1,0,3,4,2,5), (1,0,3,5,2,4), (1,0,4,5,2,3), (1,2,3,4,0,5), (1,2,3,5,0,4), (1,2,4,5,0,3), (1,3,4,5,0,2), (2,0,1,3,4,5), (2,0,1,4,3,5), (2,0,1,5,3,4), (2,0,3,4,1,5), (2,0,3,5,1,4), (2,0,4,5,1,3), (2,1,3,4,0,5), (2,1,3,5,0,4), (2,1,4,5,0,3), (2,3,4,5,0,1)]
def lam43List_1 : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(3,0,1,2,4,5), (3,0,1,4,2,5), (3,0,1,5,2,4), (3,0,2,4,1,5), (3,0,2,5,1,4), (3,0,4,5,1,2), (3,1,2,4,0,5), (3,1,2,5,0,4), (3,1,4,5,0,2), (3,2,4,5,0,1), (4,0,1,2,3,5), (4,0,1,3,2,5), (4,0,1,5,2,3), (4,0,2,3,1,5), (4,0,2,5,1,3), (4,0,3,5,1,2), (4,1,2,3,0,5), (4,1,2,5,0,3), (4,1,3,5,0,2), (4,2,3,5,0,1), (5,0,1,2,3,4), (5,0,1,3,2,4), (5,0,1,4,2,3), (5,0,2,3,1,4), (5,0,2,4,1,3), (5,0,3,4,1,2), (5,1,2,3,0,4), (5,1,2,4,0,3), (5,1,3,4,0,2), (5,2,3,4,0,1)]
def ord2Pairs : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(0,1,2,3,4,5), (0,2,1,3,4,5), (0,3,1,2,4,5), (0,4,1,2,3,5), (0,5,1,2,3,4), (1,0,2,3,4,5), (1,2,0,3,4,5), (1,3,0,2,4,5), (1,4,0,2,3,5), (1,5,0,2,3,4), (2,0,1,3,4,5), (2,1,0,3,4,5), (2,3,0,1,4,5), (2,4,0,1,3,5), (2,5,0,1,3,4), (3,0,1,2,4,5), (3,1,0,2,4,5), (3,2,0,1,4,5), (3,4,0,1,2,5), (3,5,0,1,2,4), (4,0,1,2,3,5), (4,1,0,2,3,5), (4,2,0,1,3,5), (4,3,0,1,2,5), (4,5,0,1,2,3), (5,0,1,2,3,4), (5,1,0,2,3,4), (5,2,0,1,3,4), (5,3,0,1,2,4), (5,4,0,1,2,3)]
def sub4Splits : List (Nat × Nat × Nat × Nat × Nat × Nat) := [(0,1,2,3,4,5), (0,1,2,4,3,5), (0,1,2,5,3,4), (0,1,3,4,2,5), (0,1,3,5,2,4), (0,1,4,5,2,3), (0,2,3,4,1,5), (0,2,3,5,1,4), (0,2,4,5,1,3), (0,3,4,5,1,2), (1,2,3,4,0,5), (1,2,3,5,0,4), (1,2,4,5,0,3), (1,3,4,5,0,2), (2,3,4,5,0,1)]

 
def getT4FlagIdx (t c : Nat) : Nat :=
  if Nat.blt t 16 then
    if Nat.blt t 8 then
      if Nat.blt t 4 then
        if Nat.blt t 2 then
          (if Nat.beq t 0 then R8Tree.get3 0 T4FlagIdxTree_0 c else R8Tree.get3 0 T4FlagIdxTree_1 c)
        else
          (if Nat.beq t 2 then R8Tree.get3 0 T4FlagIdxTree_2 c else R8Tree.get3 0 T4FlagIdxTree_3 c)
      else
        if Nat.blt t 6 then
          (if Nat.beq t 4 then R8Tree.get3 0 T4FlagIdxTree_4 c else R8Tree.get3 0 T4FlagIdxTree_5 c)
        else
          (if Nat.beq t 6 then R8Tree.get3 0 T4FlagIdxTree_6 c else R8Tree.get3 0 T4FlagIdxTree_7 c)
    else
      if Nat.blt t 12 then
        if Nat.blt t 10 then
          (if Nat.beq t 8 then R8Tree.get3 0 T4FlagIdxTree_8 c else R8Tree.get3 0 T4FlagIdxTree_9 c)
        else
          (if Nat.beq t 10 then R8Tree.get3 0 T4FlagIdxTree_10 c else R8Tree.get3 0 T4FlagIdxTree_11 c)
      else
        if Nat.blt t 14 then
          (if Nat.beq t 12 then R8Tree.get3 0 T4FlagIdxTree_12 c else R8Tree.get3 0 T4FlagIdxTree_13 c)
        else
          (if Nat.beq t 14 then R8Tree.get3 0 T4FlagIdxTree_14 c else R8Tree.get3 0 T4FlagIdxTree_15 c)
  else
    if Nat.blt t 24 then
      if Nat.blt t 20 then
        if Nat.blt t 18 then
          (if Nat.beq t 16 then R8Tree.get3 0 T4FlagIdxTree_16 c else R8Tree.get3 0 T4FlagIdxTree_17 c)
        else
          (if Nat.beq t 18 then R8Tree.get3 0 T4FlagIdxTree_18 c else R8Tree.get3 0 T4FlagIdxTree_19 c)
      else
        if Nat.blt t 22 then
          (if Nat.beq t 20 then R8Tree.get3 0 T4FlagIdxTree_20 c else R8Tree.get3 0 T4FlagIdxTree_21 c)
        else
          (if Nat.beq t 22 then R8Tree.get3 0 T4FlagIdxTree_22 c else R8Tree.get3 0 T4FlagIdxTree_23 c)
    else
      if Nat.blt t 28 then
        if Nat.blt t 26 then
          (if Nat.beq t 24 then R8Tree.get3 0 T4FlagIdxTree_24 c else R8Tree.get3 0 T4FlagIdxTree_25 c)
        else
          (if Nat.beq t 26 then R8Tree.get3 0 T4FlagIdxTree_26 c else R8Tree.get3 0 T4FlagIdxTree_27 c)
      else
        if Nat.blt t 30 then
          (if Nat.beq t 28 then R8Tree.get3 0 T4FlagIdxTree_28 c else R8Tree.get3 0 T4FlagIdxTree_29 c)
        else
          (if Nat.beq t 30 then R8Tree.get3 0 T4FlagIdxTree_30 c else R8Tree.get3 0 T4FlagIdxTree_31 c)

 
def getQt4 (t i j : Nat) : SVal :=
  if Nat.blt t 16 then
    if Nat.blt t 8 then
      if Nat.blt t 4 then
        if Nat.blt t 2 then
          (if Nat.beq t 0 then PSD.Qfn_t4_0 i j else PSD.Qfn_t4_1 i j)
        else
          (if Nat.beq t 2 then PSD.Qfn_t4_2 i j else PSD.Qfn_t4_3 i j)
      else
        if Nat.blt t 6 then
          (if Nat.beq t 4 then PSD.Qfn_t4_4 i j else PSD.Qfn_t4_5 i j)
        else
          (if Nat.beq t 6 then PSD.Qfn_t4_6 i j else PSD.Qfn_t4_7 i j)
    else
      if Nat.blt t 12 then
        if Nat.blt t 10 then
          (if Nat.beq t 8 then PSD.Qfn_t4_8 i j else PSD.Qfn_t4_9 i j)
        else
          (if Nat.beq t 10 then PSD.Qfn_t4_10 i j else PSD.Qfn_t4_11 i j)
      else
        if Nat.blt t 14 then
          (if Nat.beq t 12 then PSD.Qfn_t4_12 i j else PSD.Qfn_t4_13 i j)
        else
          (if Nat.beq t 14 then PSD.Qfn_t4_14 i j else PSD.Qfn_t4_15 i j)
  else
    if Nat.blt t 24 then
      if Nat.blt t 20 then
        if Nat.blt t 18 then
          (if Nat.beq t 16 then PSD.Qfn_t4_16 i j else PSD.Qfn_t4_17 i j)
        else
          (if Nat.beq t 18 then PSD.Qfn_t4_18 i j else PSD.Qfn_t4_19 i j)
      else
        if Nat.blt t 22 then
          (if Nat.beq t 20 then PSD.Qfn_t4_20 i j else PSD.Qfn_t4_21 i j)
        else
          (if Nat.beq t 22 then PSD.Qfn_t4_22 i j else PSD.Qfn_t4_23 i j)
    else
      if Nat.blt t 28 then
        if Nat.blt t 26 then
          (if Nat.beq t 24 then PSD.Qfn_t4_24 i j else PSD.Qfn_t4_25 i j)
        else
          (if Nat.beq t 26 then PSD.Qfn_t4_26 i j else PSD.Qfn_t4_27 i j)
      else
        if Nat.blt t 30 then
          (if Nat.beq t 28 then PSD.Qfn_t4_28 i j else PSD.Qfn_t4_29 i j)
        else
          (if Nat.beq t 30 then PSD.Qfn_t4_30 i j else PSD.Qfn_t4_31 i j)

def evalBetaNeSplit (h : G6) (r0 r1 a b c d : Nat) (isBeta : Bool) (acc : ABVal) : ABVal :=
  if isBeta then
    let i1 := R8Tree.get3 0 F4BetaIdxTree (h.code4_2 r0 r1 a b)
    let i2 := R8Tree.get3 0 F4BetaIdxTree (h.code4_2 r0 r1 c d)
    let acc := acc.addA ((PSD.Qfn_beta44 i1 i2).scale 8)
    let acc := if i1 == idxChibarBeta then acc.addApos (4 * R8Tree.get3 0 G2Beta4Tree i2) else acc
    if i2 == idxChibarBeta then acc.addApos (4 * R8Tree.get3 0 G2Beta4Tree i1) else acc
  else
    let i1 := R8Tree.get3 0 F4NeIdxTree (h.code4_2 r0 r1 a b)
    let i2 := R8Tree.get3 0 F4NeIdxTree (h.code4_2 r0 r1 c d)
    acc.addA ((PSD.Qfn_ne44 i1 i2).scale 8)

def evalWSOSBlock3 (h : G6) (r0 r1 r2 a b c ia ib ic : Nat) (Q : Nat → Nat → SVal) (acc : ABVal) : ABVal :=
  let step (q : SVal) (w : Nat) (st : ABVal) : ABVal :=
    let anyIn := h.edge w r0 || h.edge w r1 || h.edge w r2
    let allOut := h.edge r0 w && h.edge r1 w && h.edge r2 w
    addSinkWeighted st q anyIn allOut
  let acc := step ((Q ia ib).scale 2) c acc
  let acc := step ((Q ia ic).scale 2) b acc
  step ((Q ib ic).scale 2) a acc

def evalWSOSBlock2 (h : G6) (u v a b c ia ib ic : Nat) (Q : Nat → Nat → SVal) (acc : ABVal) : ABVal :=
  let step (q : SVal) (w : Nat) (st : ABVal) : ABVal :=
    let anyIn := h.edge w u || h.edge w v
    let allOut := h.edge u w && h.edge v w
    addSinkWeighted st q anyIn allOut
  let acc := step ((Q ia ib).scale 2) c acc
  let acc := step ((Q ia ic).scale 2) b acc
  step ((Q ib ic).scale 2) a acc

def evalSinkT4 (h : G6) (r0 r1 r2 r3 a b i1 i2 : Nat)
    (yTree : R8Tree Nat) (g3 : Nat × Nat × Nat) (acc : ABVal) : ABVal :=
  let inA := h.edge a r0 || h.edge a r1 || h.edge a r2 || h.edge a r3
  let outA := h.edge r0 a && h.edge r1 a && h.edge r2 a && h.edge r3 a
  let inB := h.edge b r0 || h.edge b r1 || h.edge b r2 || h.edge b r3
  let outB := h.edge r0 b && h.edge r1 b && h.edge r2 b && h.edge r3 b
  let y1 := R8Tree.get3 0 yTree i1
  let acc :=
    if y1 == 0 then acc
    else if !inB then (if !outB then (acc.addApos y1).addBneg y1 else acc)
    else acc.addBneg y1
  let y2 := R8Tree.get3 0 yTree i2
  let acc :=
    if y2 == 0 then acc
    else if !inA then (if !outA then (acc.addApos y2).addBneg y2 else acc)
    else acc.addBneg y2
  let (pi, wi, mui) := g3
  let acc := (acc.addApos (2 * pi)).addBneg (2 * mui)
  let acc := if !inA && !outA then acc.addApos mui else acc
  let acc := if !inB && !outB then acc.addApos mui else acc
  if outA && outB && !h.edge a b && !h.edge b a then acc.addApos (2 * wi) else acc

 
def evalF6Graph (h : G6) (dw : DelWit6) : ABVal :=
  
  let acc := evalDel1 h 0 dw.w0 ABVal.zero
  let acc := evalDel1 h 1 dw.w1 acc
  let acc := evalDel1 h 2 dw.w2 acc
  let acc := evalDel1 h 3 dw.w3 acc
  let acc := evalDel1 h 4 dw.w4 acc
  let acc := evalDel1 h 5 dw.w5 acc
  
  let acc := e33HalfSplits.foldl (fun st (a, b, c, d, e, f) =>
    let i1 := R8Tree.get2 0 F3IdxTree (h.code3 a b c)
    let i2 := R8Tree.get2 0 F3IdxTree (h.code3 d e f)
    st.addA ((PSD.Qfn_e33 i1 i2).scale 72)) acc
  
  let stepLam (st : ABVal) (q : Nat × Nat × Nat × Nat × Nat × Nat) : ABVal :=
    let (r, a, b, c, x, y) := q
    if h.edge r x && h.edge r y && !h.edge x y && !h.edge y x then
      st.addApos (12 * R8Tree.get4 0 G2Lam4Tree (h.code4 r a b c))
    else st
  let acc := lam43List_0.foldl stepLam acc
  let acc := lam43List_1.foldl stepLam acc
  
  let acc := ord2Pairs.foldl (fun st (r0, r1, x0, x1, x2, x3) =>
    let isBeta := h.edge r1 r0
    if isBeta || !h.edge r0 r1 then
      let st := evalBetaNeSplit h r0 r1 x0 x1 x2 x3 isBeta st
      let st := evalBetaNeSplit h r0 r1 x0 x2 x1 x3 isBeta st
      evalBetaNeSplit h r0 r1 x0 x3 x1 x2 isBeta st
    else st) acc
  
  let acc := e33Splits.foldl (fun st (x0, x1, x2, a, b, c) =>
    (R8Tree.get2 [] T3MatchTree (h.code3 x0 x1 x2)).foldl (fun st' m =>
      let t := m % 8
      let r0 := pick3 x0 x1 x2 ((m / 8) % 8)
      let r1 := pick3 x0 x1 x2 ((m / 64) % 8)
      let r2 := pick3 x0 x1 x2 ((m / 512) % 8)
      if t == 2 then
        let ia := R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 a)
        let ib := R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 b)
        let ic := R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 c)
        let st' := evalWSOSBlock3 h r0 r1 r2 a b c ia ib ic PSD.Qfn_wsos_t3_2_fsig st'
        evalWSOSBlock2 h r0 r2 a b c ia ib ic PSD.Qfn_wsos_t3_2_fbeta_0to2 st'
      else if t == 3 then
        let ia := R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 a)
        let ib := R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 b)
        let ic := R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 c)
        let st' := evalWSOSBlock2 h r0 r2 a b c ia ib ic PSD.Qfn_wsos_t3_3_fbeta_0to2 st'
        evalWSOSBlock2 h r2 r1 a b c ia ib ic PSD.Qfn_wsos_t3_3_fbeta_2to1 st'
      else if t == 4 then
        let ia := R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 a)
        let ib := R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 b)
        let ic := R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 c)
        evalWSOSBlock2 h r2 r0 a b c ia ib ic PSD.Qfn_wsos_t3_4_fbeta_2to0 st'
      else
        let ia := R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 a)
        let ib := R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 b)
        let ic := R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 c)
        let st' := evalWSOSBlock3 h r0 r1 r2 a b c ia ib ic PSD.Qfn_wsos_t3_5_fsig st'
        evalWSOSBlock2 h r0 r2 a b c ia ib ic PSD.Qfn_wsos_t3_5_fbeta_0to2 st') st) acc
  
  sub4Splits.foldl (fun st (x0, x1, x2, x3, a, b) =>
    (R8Tree.get4 [] T4MatchTree (h.code4 x0 x1 x2 x3)).foldl (fun st' m =>
      let t := m % 64
      let q := m / 64
      let r0 := pick4 x0 x1 x2 x3 (q % 4)
      let r1 := pick4 x0 x1 x2 x3 ((q / 4) % 4)
      let r2 := pick4 x0 x1 x2 x3 ((q / 16) % 4)
      let r3 := pick4 x0 x1 x2 x3 ((q / 64) % 4)
      let i1 := getT4FlagIdx t (h.code5_4 r0 r1 r2 r3 a)
      let i2 := getT4FlagIdx t (h.code5_4 r0 r1 r2 r3 b)
      let st' := st'.addA ((getQt4 t i1 i2).scale 2)
      if t == 6 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_6 g3Cone_6 st'
      else if t == 12 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_12 g3Cone_12 st'
      else if t == 22 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_22 g3Cone_22 st'
      else if t == 24 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_24 g3Cone_24 st'
      else if t == 27 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_27 g3Cone_27 st'
      else if t == 31 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_31 g3Cone_31 st'
      else st') st) acc


 
def checkF6One (idx : Nat) (dw : DelWit6) : Bool :=
  let h := BasisData.getF6 idx
  checkDelWit6 h dw && (evalF6Graph h dw).checkStrictNeg

def checkF6List (idx : Nat) : List DelWit6 → Bool
  | [] => true
  | dw :: rest => checkF6One idx dw && checkF6List (idx + 1) rest

theorem checkF6List_sound {idx : Nat} {l : List DelWit6} (h : checkF6List idx l = true) :
    ∀ k, k < l.length → ∃ dw, checkDelWit6 (BasisData.getF6 (idx + k)) dw = true ∧
      (evalF6Graph (BasisData.getF6 (idx + k)) dw).checkStrictNeg = true := by
  induction l generalizing idx with
  | nil => intro k hk; cases hk
  | cons dw rest ih =>
    simp only [checkF6List, checkF6One, Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero =>
      exact ⟨dw, h.1.1, h.1.2⟩
    | succ k' =>
      have hk' : k' < rest.length := by simpa [List.length] using hk
      have hrec := ih h.2 k' hk'
      have hidx : idx + 1 + k' = idx + (k' + 1) := by omega
      rwa [hidx] at hrec

theorem checkF6List_sound_off {lo idx : Nat} {l : List DelWit6} (h : checkF6List lo l = true)
    (hlo : lo ≤ idx) (hhi : idx < lo + l.length) :
    ∃ dw, checkDelWit6 (BasisData.getF6 idx) dw = true ∧
      (evalF6Graph (BasisData.getF6 idx) dw).checkStrictNeg = true := by
  have hk : idx - lo < l.length := by omega
  have hres := checkF6List_sound h (idx - lo) hk
  have heq : lo + (idx - lo) = idx := by omega
  rwa [heq] at hres

end HknPort.CH96a.CertData
