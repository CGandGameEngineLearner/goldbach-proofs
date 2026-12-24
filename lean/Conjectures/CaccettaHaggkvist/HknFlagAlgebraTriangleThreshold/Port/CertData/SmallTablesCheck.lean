import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertData.F5TablesPart3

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


 
set_option maxRecDepth 8192 in
def g6OfCode3 (c : Nat) : G6 :=
  let t01 := c % 3
  let t02 := (c / 3) % 3
  let t12 := (c / 9) % 3
  let r0 := (if t01 == 1 then 2 else 0) + (if t02 == 1 then 4 else 0)
  let r1 := (if t01 == 2 then 1 else 0) + (if t12 == 1 then 4 else 0)
  let r2 := (if t02 == 2 then 1 else 0) + (if t12 == 2 then 2 else 0)
  ⟨r0, r1, r2, 0, 0, 0⟩

 
set_option maxRecDepth 8192 in
def g6OfCode4 (c : Nat) : G6 :=
  let t01 := c % 3; let x1 := c / 3
  let t02 := x1 % 3; let x2 := x1 / 3
  let t03 := x2 % 3; let x3 := x2 / 3
  let t12 := x3 % 3; let x4 := x3 / 3
  let t13 := x4 % 3; let t23 := (x4 / 3) % 3
  let r0 := (if t01 == 1 then 2 else 0) + (if t02 == 1 then 4 else 0) + (if t03 == 1 then 8 else 0)
  let r1 := (if t01 == 2 then 1 else 0) + (if t12 == 1 then 4 else 0) + (if t13 == 1 then 8 else 0)
  let r2 := (if t02 == 2 then 1 else 0) + (if t12 == 2 then 2 else 0) + (if t23 == 1 then 8 else 0)
  let r3 := (if t03 == 2 then 1 else 0) + (if t13 == 2 then 2 else 0) + (if t23 == 2 then 4 else 0)
  ⟨r0, r1, r2, r3, 0, 0⟩

 
set_option maxRecDepth 8192 in
def g6OfCode4_2 (rt c : Nat) : G6 :=
  let t02 := c % 3; let x1 := c / 3
  let t03 := x1 % 3; let x2 := x1 / 3
  let t12 := x2 % 3; let x3 := x2 / 3
  let t13 := x3 % 3; let t23 := (x3 / 3) % 3
  let r0 := (if rt == 1 then 2 else 0) + (if t02 == 1 then 4 else 0) + (if t03 == 1 then 8 else 0)
  let r1 := (if rt == 2 then 1 else 0) + (if t12 == 1 then 4 else 0) + (if t13 == 1 then 8 else 0)
  let r2 := (if t02 == 2 then 1 else 0) + (if t12 == 2 then 2 else 0) + (if t23 == 1 then 8 else 0)
  let r3 := (if t03 == 2 then 1 else 0) + (if t13 == 2 then 2 else 0) + (if t23 == 2 then 4 else 0)
  ⟨r0, r1, r2, r3, 0, 0⟩

 
set_option maxRecDepth 8192 in
def g6OfCode4_3 (t c : Nat) : G6 :=
  let s := g6OfCode3 (sig3Code t)
  let t03 := c % 3; let t13 := (c / 3) % 3; let t23 := (c / 9) % 3
  let r0 := s.r0 + (if t03 == 1 then 8 else 0)
  let r1 := s.r1 + (if t13 == 1 then 8 else 0)
  let r2 := s.r2 + (if t23 == 1 then 8 else 0)
  let r3 := (if t03 == 2 then 1 else 0) + (if t13 == 2 then 2 else 0) + (if t23 == 2 then 4 else 0)
  ⟨r0, r1, r2, r3, 0, 0⟩

 
set_option maxRecDepth 8192 in
def isC3FreeSmall (n : Nat) (g : G6) : Bool :=
  let rec loopA : Nat → Bool
    | 0 => true
    | a + 1 =>
      let rec loopB : Nat → Bool
        | 0 => true
        | b + 1 =>
          (if g.edge a b then
            let rec loopC : Nat → Bool
              | 0 => true
              | c + 1 => !(g.edge b c && g.edge c a) && loopC c
            loopC n
          else true) && loopB b
      loopB n && loopA a
  loopA n

set_option maxRecDepth 8192 in
def perms3 : List (Nat × Nat × Nat) :=
  [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]

set_option maxRecDepth 8192 in
def perms4 : List (Nat × Nat × Nat × Nat) :=
  [(0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
   (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
   (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
   (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0)]


set_option maxRecDepth 8192 in
theorem f3Idx_lt : R8Tree.allOk (fun v => Nat.blt v 6) F3IdxTree = true := rfl
set_option maxRecDepth 8192 in
theorem f3LamIdx_lt : R8Tree.allOk (fun v => Nat.blt v 14) F3LamIdxTree = true := rfl
set_option maxRecDepth 8192 in
theorem f4BetaIdx_lt : R8Tree.allOk (fun v => Nat.blt v 89) F4BetaIdxTree = true := rfl
set_option maxRecDepth 8192 in
theorem f4NeIdx_lt : R8Tree.allOk (fun v => Nat.blt v 109) F4NeIdxTree = true := rfl
set_option maxRecDepth 8192 in
theorem t3FlagIdx_2_lt : R8Tree.allOk (fun v => Nat.blt v 22) T3FlagIdxTree_2 = true := rfl
set_option maxRecDepth 8192 in
theorem t3FlagIdx_3_lt : R8Tree.allOk (fun v => Nat.blt v 21) T3FlagIdxTree_3 = true := rfl
set_option maxRecDepth 8192 in
theorem t3FlagIdx_4_lt : R8Tree.allOk (fun v => Nat.blt v 22) T3FlagIdxTree_4 = true := rfl
set_option maxRecDepth 8192 in
theorem t3FlagIdx_5_lt : R8Tree.allOk (fun v => Nat.blt v 20) T3FlagIdxTree_5 = true := rfl

set_option maxRecDepth 8192 in
theorem t4FlagIdx_0_lt : R8Tree.allOk (fun v => Nat.blt v 81) T4FlagIdxTree_0 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_1_lt : R8Tree.allOk (fun v => Nat.blt v 72) T4FlagIdxTree_1 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_2_lt : R8Tree.allOk (fun v => Nat.blt v 66) T4FlagIdxTree_2 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_3_lt : R8Tree.allOk (fun v => Nat.blt v 63) T4FlagIdxTree_3 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_4_lt : R8Tree.allOk (fun v => Nat.blt v 66) T4FlagIdxTree_4 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_5_lt : R8Tree.allOk (fun v => Nat.blt v 60) T4FlagIdxTree_5 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_6_lt : R8Tree.allOk (fun v => Nat.blt v 62) T4FlagIdxTree_6 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_7_lt : R8Tree.allOk (fun v => Nat.blt v 57) T4FlagIdxTree_7 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_8_lt : R8Tree.allOk (fun v => Nat.blt v 57) T4FlagIdxTree_8 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_9_lt : R8Tree.allOk (fun v => Nat.blt v 64) T4FlagIdxTree_9 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_10_lt : R8Tree.allOk (fun v => Nat.blt v 58) T4FlagIdxTree_10 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_11_lt : R8Tree.allOk (fun v => Nat.blt v 60) T4FlagIdxTree_11 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_12_lt : R8Tree.allOk (fun v => Nat.blt v 56) T4FlagIdxTree_12 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_13_lt : R8Tree.allOk (fun v => Nat.blt v 54) T4FlagIdxTree_13 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_14_lt : R8Tree.allOk (fun v => Nat.blt v 55) T4FlagIdxTree_14 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_15_lt : R8Tree.allOk (fun v => Nat.blt v 52) T4FlagIdxTree_15 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_16_lt : R8Tree.allOk (fun v => Nat.blt v 62) T4FlagIdxTree_16 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_17_lt : R8Tree.allOk (fun v => Nat.blt v 58) T4FlagIdxTree_17 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_18_lt : R8Tree.allOk (fun v => Nat.blt v 52) T4FlagIdxTree_18 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_19_lt : R8Tree.allOk (fun v => Nat.blt v 54) T4FlagIdxTree_19 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_20_lt : R8Tree.allOk (fun v => Nat.blt v 56) T4FlagIdxTree_20 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_21_lt : R8Tree.allOk (fun v => Nat.blt v 56) T4FlagIdxTree_21 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_22_lt : R8Tree.allOk (fun v => Nat.blt v 52) T4FlagIdxTree_22 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_23_lt : R8Tree.allOk (fun v => Nat.blt v 52) T4FlagIdxTree_23 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_24_lt : R8Tree.allOk (fun v => Nat.blt v 50) T4FlagIdxTree_24 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_25_lt : R8Tree.allOk (fun v => Nat.blt v 53) T4FlagIdxTree_25 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_26_lt : R8Tree.allOk (fun v => Nat.blt v 49) T4FlagIdxTree_26 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_27_lt : R8Tree.allOk (fun v => Nat.blt v 52) T4FlagIdxTree_27 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_28_lt : R8Tree.allOk (fun v => Nat.blt v 47) T4FlagIdxTree_28 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_29_lt : R8Tree.allOk (fun v => Nat.blt v 50) T4FlagIdxTree_29 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_30_lt : R8Tree.allOk (fun v => Nat.blt v 52) T4FlagIdxTree_30 = true := rfl
set_option maxRecDepth 8192 in
theorem t4FlagIdx_31_lt : R8Tree.allOk (fun v => Nat.blt v 48) T4FlagIdxTree_31 = true := rfl


set_option maxRecDepth 8192 in
def checkF3PermInv : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | c + 1 =>
      let g := g6OfCode3 c
      let v := R8Tree.get2 0 F3IdxTree c
      (if isC3FreeSmall 3 g then
        perms3.all (fun (a, b, d) => R8Tree.get2 0 F3IdxTree (g.code3 a b d) == v)
      else true) && go c
  go 27
set_option maxRecDepth 8192 in
theorem f3Idx_perm_inv_ok : checkF3PermInv = true := rfl

set_option maxRecDepth 8192 in
def checkF3LamSwapInv : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | c + 1 =>
      let g := g6OfCode3 c
      (if isC3FreeSmall 3 g then
        R8Tree.get2 0 F3LamIdxTree (g.code3 0 2 1) == R8Tree.get2 0 F3LamIdxTree c
      else true) && go c
  go 27
set_option maxRecDepth 8192 in
theorem f3LamIdx_swap_inv_ok : checkF3LamSwapInv = true := rfl

set_option maxRecDepth 8192 in
def checkF4_2SwapInv (rt : Nat) (tr : R8Tree Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | c + 1 =>
      let g := g6OfCode4_2 rt c
      (if isC3FreeSmall 4 g then
        R8Tree.get3 0 tr (g.code4_2 0 1 3 2) == R8Tree.get3 0 tr c
      else true) && go c
  go 243
set_option maxRecDepth 8192 in
theorem f4BetaIdx_swap_inv_ok : checkF4_2SwapInv 2 F4BetaIdxTree = true := rfl
set_option maxRecDepth 8192 in
theorem f4NeIdx_swap_inv_ok : checkF4_2SwapInv 0 F4NeIdxTree = true := rfl

set_option maxRecDepth 8192 in
def checkF4BetaChibar : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | c + 1 =>
      let g := g6OfCode4_2 2 c
      let isChi := g.edge 0 2 && g.edge 0 3 && g.edge 1 2 && g.edge 1 3 && !g.edge 2 3 && !g.edge 3 2
      (if isC3FreeSmall 4 g then
        (R8Tree.get3 0 F4BetaIdxTree c == idxChibarBeta) == isChi
      else true) && go c
  go 243
set_option maxRecDepth 8192 in
theorem f4Beta_chibar_ok : checkF4BetaChibar = true := rfl

set_option maxRecDepth 8192 in
def checkG2Lam4PermInvRange (lo n : Nat) : Bool :=
  let rec go : Nat → Nat → Bool
    | _, 0 => true
    | c, k + 1 =>
      let g := g6OfCode4 c
      let v := R8Tree.get4 0 G2Lam4Tree c
      let ok := if isC3FreeSmall 4 g then
        perms3.all (fun (a, b, d) => R8Tree.get4 0 G2Lam4Tree (g.code4 0 (a + 1) (b + 1) (d + 1)) == v)
      else true
      ok && go (c + 1) k
  go lo n

set_option maxRecDepth 8192 in
theorem g2Lam4_perm_inv_0 : checkG2Lam4PermInvRange 0 125 = true := rfl
set_option maxRecDepth 8192 in
theorem g2Lam4_perm_inv_125 : checkG2Lam4PermInvRange 125 125 = true := rfl
set_option maxRecDepth 8192 in
theorem g2Lam4_perm_inv_250 : checkG2Lam4PermInvRange 250 125 = true := rfl
set_option maxRecDepth 8192 in
theorem g2Lam4_perm_inv_375 : checkG2Lam4PermInvRange 375 125 = true := rfl
set_option maxRecDepth 8192 in
theorem g2Lam4_perm_inv_500 : checkG2Lam4PermInvRange 500 125 = true := rfl
set_option maxRecDepth 8192 in
theorem g2Lam4_perm_inv_625 : checkG2Lam4PermInvRange 625 104 = true := rfl

set_option maxRecDepth 8192 in
def expectedT3Matches (c : Nat) : List Nat :=
  let g := g6OfCode3 c
  if !isC3FreeSmall 3 g then []
  else
    perms3.foldr (fun (p0, p1, p2) acc =>
      let cc := g.code3 p0 p1 p2
      let m := if cc == 12 then [2 + 8*p0 + 64*p1 + 512*p2]
               else if cc == 21 then [3 + 8*p0 + 64*p1 + 512*p2]
               else if cc == 24 then [4 + 8*p0 + 64*p1 + 512*p2]
               else if cc == 13 then [5 + 8*p0 + 64*p1 + 512*p2]
               else []
      m ++ acc) []

set_option maxRecDepth 8192 in
def checkT3MatchExact : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | c + 1 => (R8Tree.get2 [] T3MatchTree c == expectedT3Matches c) && go c
  go 27
set_option maxRecDepth 8192 in
theorem t3Match_exact_ok : checkT3MatchExact = true := rfl

set_option maxRecDepth 8192 in
def matchSig4 (cc : Nat) : Option Nat :=

  if cc == 0 then some 0 else
  if cc == 243 then some 1 else
  if cc == 324 then some 2 else
  if cc == 567 then some 3 else
  if cc == 648 then some 4 else
  if cc == 351 then some 5 else
  if cc == 333 then some 6 else
  if cc == 576 then some 7 else
  if cc == 657 then some 8 else
  if cc == 36 then some 9 else
  if cc == 279 then some 10 else
  if cc == 117 then some 11 else
  if cc == 360 then some 12 else
  if cc == 603 then some 13 else
  if cc == 198 then some 14 else
  if cc == 684 then some 15 else
  if cc == 666 then some 16 else
  if cc == 126 then some 17 else
  if cc == 369 then some 18 else
  if cc == 612 then some 19 else
  if cc == 693 then some 20 else
  if cc == 120 then some 21 else
  if cc == 363 then some 22 else
  if cc == 201 then some 23 else
  if cc == 687 then some 24 else
  if cc == 228 then some 25 else
  if cc == 471 then some 26 else
  if cc == 696 then some 27 else
  if cc == 156 then some 28 else
  if cc == 723 then some 29 else
  if cc == 483 then some 30 else
  if cc == 364 then some 31 else
  none

set_option maxRecDepth 8192 in
def expectedT4Matches (c : Nat) : List Nat :=
  let g := g6OfCode4 c
  if !isC3FreeSmall 4 g then []
  else
    perms4.foldr (fun (p0, p1, p2, p3) acc =>
      match matchSig4 (g.code4 p0 p1 p2 p3) with
      | some t => (t + 64 * (p0 + 4*p1 + 16*p2 + 64*p3)) :: acc
      | none => acc) []

set_option maxRecDepth 8192 in
def checkT4MatchRange (lo n : Nat) : Bool :=
  let rec go : Nat → Nat → Bool
    | _, 0 => true
    | c, k + 1 => (R8Tree.get4 [] T4MatchTree c == expectedT4Matches c) && go (c + 1) k
  go lo n

set_option maxRecDepth 8192 in
theorem t4Match_exact_0 : checkT4MatchRange 0 95 = true := rfl
set_option maxRecDepth 8192 in
theorem t4Match_exact_95 : checkT4MatchRange 95 95 = true := rfl
set_option maxRecDepth 8192 in
theorem t4Match_exact_190 : checkT4MatchRange 190 95 = true := rfl
set_option maxRecDepth 8192 in
theorem t4Match_exact_285 : checkT4MatchRange 285 95 = true := rfl
set_option maxRecDepth 8192 in
theorem t4Match_exact_380 : checkT4MatchRange 380 95 = true := rfl
set_option maxRecDepth 8192 in
theorem t4Match_exact_475 : checkT4MatchRange 475 95 = true := rfl
set_option maxRecDepth 8192 in
theorem t4Match_exact_570 : checkT4MatchRange 570 95 = true := rfl
set_option maxRecDepth 8192 in
theorem t4Match_exact_665 : checkT4MatchRange 665 64 = true := rfl

set_option maxRecDepth 8192 in
def outMask3 (c : Nat) : Nat :=
  (if c % 3 == 1 then 1 else 0) + (if (c / 3) % 3 == 1 then 2 else 0) + (if (c / 9) % 3 == 1 then 4 else 0)

set_option maxRecDepth 8192 in
def inMask3 (c : Nat) : Nat :=
  (if c % 3 == 2 then 1 else 0) + (if (c / 3) % 3 == 2 then 2 else 0) + (if (c / 9) % 3 == 2 then 4 else 0)

set_option maxRecDepth 8192 in
def pow2_27 (k : Nat) : Nat :=
  match k with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192 | 14 => 16384 | 15 => 32768 | 16 => 65536 | 17 => 131072 | 18 => 262144 | 19 => 524288 | 20 => 1048576 | 21 => 2097152 | 22 => 4194304 | 23 => 8388608 | 24 => 16777216 | 25 => 33554432 | 26 => 67108864 | _ => 134217728

set_option maxRecDepth 8192 in
def bitNat (mask k : Nat) : Bool := (mask / pow2_27 k) % 2 == 1

set_option maxRecDepth 8192 in
def disjointMask3 (m1 m2 : Nat) : Bool :=
  !((m1 % 2 == 1 && m2 % 2 == 1) || ((m1 / 2) % 2 == 1 && (m2 / 2) % 2 == 1) || ((m1 / 4) % 2 == 1 && (m2 / 4) % 2 == 1))

set_option maxRecDepth 8192 in
def checkCond3Group (t tm rm : Nat) (hw : List (Nat × Nat)) : Bool :=
  let hhT := hw.all (fun (cx, _) => bitNat tm cx)
  let rec loopX : Nat → Bool
    | 0 => true
    | cx + 1 =>
      let okX :=
        if bitNat tm cx && isC3FreeSmall 4 (g6OfCode4_3 t cx) then
          let om := outMask3 cx
          let rec loopY : Nat → Bool
            | 0 => true
            | cy + 1 =>
              let okY :=
                if isC3FreeSmall 4 (g6OfCode4_3 t cy) && disjointMask3 om (inMask3 cy) then
                  bitNat tm cy || bitNat rm cy
                else true
              okY && loopY cy
          loopY 27
        else true
      okX && loopX cx
  hhT && loopX 27

set_option maxRecDepth 8192 in
def checkCond3All (t : Nat) : Bool :=
  (getCond3Groups t).all (fun (tm, rm, hw) => checkCond3Group t tm rm hw)

set_option maxRecDepth 8192 in
theorem cond3_ok_0 : checkCond3All 0 = true := rfl
set_option maxRecDepth 8192 in
theorem cond3_ok_1 : checkCond3All 1 = true := rfl
set_option maxRecDepth 8192 in
theorem cond3_ok_2 : checkCond3All 2 = true := rfl
set_option maxRecDepth 8192 in
theorem cond3_ok_3 : checkCond3All 3 = true := rfl
set_option maxRecDepth 8192 in
theorem cond3_ok_4 : checkCond3All 4 = true := rfl
set_option maxRecDepth 8192 in
theorem cond3_ok_5 : checkCond3All 5 = true := rfl

end HknPort.CH96a.CertData
