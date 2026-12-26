import Conjectures.TriangleLogSaving.Ok03.Base
import Conjectures.TriangleLogSaving.Ok03.ExactDataO
import Conjectures.TriangleLogSaving.Ok03.ExactDataA

/- SPDX-License-Identifier: Apache-2.0 -/

namespace Conjectures.TriangleLogSaving.Ok03.ExactCheck1

open Conjectures.TriangleLogSaving.Ok03.Base
open Conjectures.TriangleLogSaving.Ok03.ExactDataO
open Conjectures.TriangleLogSaving.Ok03.ExactDataA

set_option maxHeartbeats 8000000 in
def M61 : Nat := 2305843009213693951

set_option maxHeartbeats 8000000 in
def hMod61 (isAlt : Bool) (r c : Nat) : Nat :=
  let pos := if isAlt then haPos r c else hoPos r c
  let neg := if isAlt then haNeg r c else hoNeg r c
  if neg == 0 then pos else M61 - neg

set_option maxHeartbeats 8000000 in
def sub61 (a b : Nat) : Nat :=
  if Nat.ble b a then a - b else a + M61 - b

set_option maxHeartbeats 8000000 in
def mul61 (a b : Nat) : Nat := (a * b) % M61

set_option maxHeartbeats 8000000 in
def add61 (a b : Nat) : Nat :=
  let s := a + b
  if Nat.ble M61 s then s - M61 else s

set_option maxHeartbeats 8000000 in
def det2_61 (a b c d : Nat) : Nat :=
  sub61 (mul61 a d) (mul61 b c)

set_option maxHeartbeats 8000000 in
def det5Mod61 (isAlt : Bool) (c0 c1 c2 c3 c4 : Nat) : Nat :=
  let a0 := hMod61 isAlt 0 c0; let a1 := hMod61 isAlt 0 c1; let a2 := hMod61 isAlt 0 c2; let a3 := hMod61 isAlt 0 c3; let a4 := hMod61 isAlt 0 c4
  let b0 := hMod61 isAlt 1 c0; let b1 := hMod61 isAlt 1 c1; let b2 := hMod61 isAlt 1 c2; let b3 := hMod61 isAlt 1 c3; let b4 := hMod61 isAlt 1 c4
  let d0 := hMod61 isAlt 2 c0; let d1 := hMod61 isAlt 2 c1; let d2 := hMod61 isAlt 2 c2; let d3 := hMod61 isAlt 2 c3; let d4 := hMod61 isAlt 2 c4
  let e0 := hMod61 isAlt 3 c0; let e1 := hMod61 isAlt 3 c1; let e2 := hMod61 isAlt 3 c2; let e3 := hMod61 isAlt 3 c3; let e4 := hMod61 isAlt 3 c4
  let g0 := hMod61 isAlt 4 c0; let g1 := hMod61 isAlt 4 c1; let g2 := hMod61 isAlt 4 c2; let g3 := hMod61 isAlt 4 c3; let g4 := hMod61 isAlt 4 c4
  let p01 := det2_61 a0 a1 b0 b1
  let p02 := det2_61 a0 a2 b0 b2
  let p03 := det2_61 a0 a3 b0 b3
  let p04 := det2_61 a0 a4 b0 b4
  let p12 := det2_61 a1 a2 b1 b2
  let p13 := det2_61 a1 a3 b1 b3
  let p14 := det2_61 a1 a4 b1 b4
  let p23 := det2_61 a2 a3 b2 b3
  let p24 := det2_61 a2 a4 b2 b4
  let p34 := det2_61 a3 a4 b3 b4
  let q01 := det2_61 e0 e1 g0 g1
  let q02 := det2_61 e0 e2 g0 g2
  let q03 := det2_61 e0 e3 g0 g3
  let q04 := det2_61 e0 e4 g0 g4
  let q12 := det2_61 e1 e2 g1 g2
  let q13 := det2_61 e1 e3 g1 g3
  let q14 := det2_61 e1 e4 g1 g4
  let q23 := det2_61 e2 e3 g2 g3
  let q24 := det2_61 e2 e4 g2 g4
  let q34 := det2_61 e3 e4 g3 g4
  let t01 := mul61 p01 (add61 (sub61 (mul61 d2 q34) (mul61 d3 q24)) (mul61 d4 q23))
  let t02 := mul61 p02 (add61 (sub61 (mul61 d1 q34) (mul61 d3 q14)) (mul61 d4 q13))
  let t03 := mul61 p03 (add61 (sub61 (mul61 d1 q24) (mul61 d2 q14)) (mul61 d4 q12))
  let t04 := mul61 p04 (add61 (sub61 (mul61 d1 q23) (mul61 d2 q13)) (mul61 d3 q12))
  let t12 := mul61 p12 (add61 (sub61 (mul61 d0 q34) (mul61 d3 q04)) (mul61 d4 q03))
  let t13 := mul61 p13 (add61 (sub61 (mul61 d0 q24) (mul61 d2 q04)) (mul61 d4 q02))
  let t14 := mul61 p14 (add61 (sub61 (mul61 d0 q23) (mul61 d2 q03)) (mul61 d3 q02))
  let t23 := mul61 p23 (add61 (sub61 (mul61 d0 q14) (mul61 d1 q04)) (mul61 d4 q01))
  let t24 := mul61 p24 (add61 (sub61 (mul61 d0 q13) (mul61 d1 q03)) (mul61 d3 q01))
  let t34 := mul61 p34 (add61 (sub61 (mul61 d0 q12) (mul61 d1 q02)) (mul61 d2 q01))
  let pos := add61 (add61 (add61 (add61 (add61 t01 t03) t12) t14) t23) t34
  let neg := add61 (add61 (add61 t02 t04) t13) t24
  sub61 pos neg

set_option maxHeartbeats 8000000 in
def pack48 : List Nat → Nat
  | [] => 0
  | c :: cs => c + 2 ^ 48 * pack48 cs

set_option maxHeartbeats 8000000 in
def sumHAll (isAlt : Bool) (r : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, pAcc, nAcc => (pAcc, nAcc)
  | i + 1, pAcc, nAcc =>
    let hp := if isAlt then haPos r i else hoPos r i
    let hn := if isAlt then haNeg r i else hoNeg r i
    sumHAll isAlt r i (pAcc + hp) (nAcc + hn)

set_option maxHeartbeats 8000000 in
def subNegRows (isAlt : Bool) (r : Nat) : List Nat → Nat → Nat → Nat × Nat
  | [], pAcc, nAcc => (pAcc, nAcc)
  | i :: rest, pAcc, nAcc =>
    let hp := if isAlt then haPos r i else hoPos r i
    let hn := if isAlt then haNeg r i else hoNeg r i
    subNegRows isAlt r rest (pAcc + 2 * hn) (nAcc + 2 * hp)

set_option maxHeartbeats 8000000 in
def checkHACols (isAlt : Bool) (r pTot nTot : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | x, ch :: rest =>
    let rs := colNegsOf isAlt x ch
    let res := subNegRows isAlt r rs pTot nTot
    (res.1 == res.2) && checkHACols isAlt r pTot nTot (x + 1) rest

set_option maxHeartbeats 8000000 in
def checkHAFast (isAlt : Bool) : Bool :=
  (List.range 5).all (fun r =>
    let tot := sumHAll isAlt r 176 0 0
    checkHACols isAlt r tot.1 tot.2 0 chunkList)

set_option maxHeartbeats 8000000 in
def pack5 (a b c d e : Nat) : Nat :=
  a ||| (b <<< 8) ||| (c <<< 16) ||| (d <<< 24) ||| (e <<< 32)

set_option maxHeartbeats 8000000 in
def u0 (p : Nat) : Nat := p &&& 255
set_option maxHeartbeats 8000000 in
def u1 (p : Nat) : Nat := (p >>> 8) &&& 255
set_option maxHeartbeats 8000000 in
def u2 (p : Nat) : Nat := (p >>> 16) &&& 255
set_option maxHeartbeats 8000000 in
def u3 (p : Nat) : Nat := (p >>> 24) &&& 255
set_option maxHeartbeats 8000000 in
def u4 (p : Nat) : Nat := (p >>> 32) &&& 255

set_option maxHeartbeats 8000000 in
def valid5 (p : Nat) : Bool :=
  let a := u0 p; let b := u1 p; let c := u2 p; let d := u3 p; let e := u4 p
  Nat.blt a b && Nat.blt b c && Nat.blt c d && Nat.blt d e && Nat.blt e 176 &&
  (p == pack5 a b c d e)

set_option maxHeartbeats 8000000 in
def lt5 (p q : Nat) : Bool :=
  let a1 := u0 p; let a2 := u0 q
  if a1 != a2 then Nat.blt a1 a2 else
  let b1 := u1 p; let b2 := u1 q
  if b1 != b2 then Nat.blt b1 b2 else
  let c1 := u2 p; let c2 := u2 q
  if c1 != c2 then Nat.blt c1 c2 else
  let d1 := u3 p; let d2 := u3 q
  if d1 != d2 then Nat.blt d1 d2 else
  Nat.blt (u4 p) (u4 q)

set_option maxHeartbeats 8000000 in
def sorted5 : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => lt5 x y && sorted5 (y :: rest)

set_option maxHeartbeats 8000000 in
def checkDetZero (isAlt : Bool) (p : Nat) : Bool :=
  valid5 p && (det5Mod61 isAlt (u0 p) (u1 p) (u2 p) (u3 p) (u4 p) == 0)

set_option maxHeartbeats 8000000 in
def checkDetNZ (isAlt : Bool) (p : Nat) : Bool :=
  valid5 p && (det5Mod61 isAlt (u0 p) (u1 p) (u2 p) (u3 p) (u4 p) != 0)

set_option maxHeartbeats 8000000 in
theorem list_all_eq_drop_take (f : Nat → Bool) (l : List Nat) (k n : Nat)
    (h1 : ((l.drop k).take n).all f = true)
    (h2 : (l.drop (k + n)).all f = true) :
    (l.drop k).all f = true := by
  have hsplit : l.drop k = (l.drop k).take n ++ (l.drop k).drop n := (List.take_append_drop n (l.drop k)).symm
  rw [hsplit, List.all_append, h1, Bool.true_and, List.drop_drop]
  exact h2

set_option maxHeartbeats 8000000 in
def interCount5Go : Nat → List Nat → List Nat → Nat
  | 0, _, _ => 0
  | _ + 1, [], _ => 0
  | _ + 1, _, [] => 0
  | k + 1, x :: xs, y :: ys =>
    if x == y then 1 + interCount5Go k xs ys
    else if lt5 x y then interCount5Go k xs (y :: ys)
    else interCount5Go k (x :: xs) ys

set_option maxHeartbeats 8000000 in
def merge5Go : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
    if lt5 x y then x :: merge5Go k xs (y :: ys)
    else y :: merge5Go k (x :: xs) ys

set_option maxHeartbeats 8000000 in
def matchExc (i j : Nat) : List (Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], merged => some merged
  | (k, l, m) :: rest, p :: mRest =>
    if Nat.blt j k && (p == pack5 i j k l m) then matchExc i j rest mRest else none
  | _ :: _, [] => none

set_option maxHeartbeats 8000000 in
def checkCoverGo (i j : Nat) : List (Nat × Nat × List (Nat × Nat × Nat)) → List Nat → Bool
  | [], merged => (i == 175) && merged.isEmpty
  | (i', j', exc) :: rest, merged =>
    if i' == i && j' == j then
      match matchExc i j exc merged with
      | none => false
      | some mNext =>
        let iNext := if Nat.blt (j + 1) 176 then i else i + 1
        let jNext := if Nat.blt (j + 1) 176 then j + 1 else i + 2
        checkCoverGo iNext jNext rest mNext
    else false

set_option maxHeartbeats 8000000 in
def checkCover (pairs : List (Nat × Nat × List (Nat × Nat × Nat))) (exactList fpList : List Nat) : Bool :=
  checkCoverGo 0 1 pairs (merge5Go 10000 exactList fpList)

set_option maxHeartbeats 8000000 in
def insertSorted4 (y a b c d : Nat) : Nat × Nat × Nat × Nat × Nat :=
  if Nat.blt y a then (y, a, b, c, d)
  else if Nat.blt y b then (a, y, b, c, d)
  else if Nat.blt y c then (a, b, y, c, d)
  else if Nat.blt y d then (a, b, c, y, d)
  else (a, b, c, d, y)

set_option maxHeartbeats 8000000 in
def check4Cand61 (isAlt : Bool) (allowed : List (Nat × Nat × Nat × Nat)) (a b c d : Nat) : Bool :=
  allowed.any (fun t => t == (a, b, c, d)) ||
  (List.range 5).any (fun y =>
    (y != a && y != b && y != c && y != d) &&
    let t := insertSorted4 y a b c d
    det5Mod61 isAlt t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 != 0)

set_option maxHeartbeats 8000000 in
def checkNoOther4Drops61 (isAlt : Bool) (exactList : List Nat) (allowed : List (Nat × Nat × Nat × Nat)) : Bool :=
  exactList.all (fun p =>
    let a := u0 p; let b := u1 p; let c := u2 p; let d := u3 p; let e := u4 p
    if Nat.blt a 5 then
      check4Cand61 isAlt allowed b c d e &&
      check4Cand61 isAlt allowed a c d e &&
      check4Cand61 isAlt allowed a b d e &&
      check4Cand61 isAlt allowed a b c e &&
      check4Cand61 isAlt allowed a b c d
    else true)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem tapeVal_eq_pack48 : tapeVal = pack48 chunkList := Eq.refl _

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem chunkList_len : chunkList.length = 171 := Eq.refl _

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem o5List_len : o5List.length = 2888 := Eq.refl _

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem a5List_len : a5List.length = 3818 := Eq.refl _

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem chunkList_lt_ok : chunkList.all (fun c => Nat.blt c (2 ^ 48)) = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem haOrig_ok : checkHAFast false = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem haAlt_ok : checkHAFast true = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem o5List_sorted : sorted5 o5List = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem a5List_sorted : sorted5 a5List = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem fpOList_sorted : sorted5 fpOList = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem fpAList_sorted : sorted5 fpAList = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem interCount5_ok : interCount5Go 7000 o5List a5List = 63 := Eq.refl _

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem noOther4Orig_ok : checkNoOther4Drops61 false o5List [] = true := Eq.refl true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
theorem noOther4Alt_ok :
    checkNoOther4Drops61 true a5List [(43, 56, 89, 132), (74, 114, 149, 159)] = true := Eq.refl true

set_option maxHeartbeats 8000000 in
theorem det5_lead_orig_ne : det5Mod61 false 0 1 2 3 4 != 0 := Eq.refl true
set_option maxHeartbeats 8000000 in
theorem det5_lead_alt_ne : det5Mod61 true 0 1 2 3 4 != 0 := Eq.refl true

end Conjectures.TriangleLogSaving.Ok03.ExactCheck1
