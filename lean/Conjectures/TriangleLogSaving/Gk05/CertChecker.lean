import Mathlib
import Conjectures.TriangleLogSaving.Gk05.Checker

/-!
# Zero-Thunk-Chaining Certificate Tree Verifier for GK05 (`N = 1024`)

Every quad certificate is a 3-constructor `CertTree`:
- `L w`: straight-line ops (`clean`, `asym`, `rows`, `dualDrop`) ending in `deadForb`, `deadAsym`, `rowsKill`, `leafAllEq`, or `leafFrac`.
- `B w b l r`: straight-line ops `w` followed by branching `b ∈ P` (`l`) and `b ∉ P` (`r`), combined via `&&` (ZERO thunk chaining!).
- `P w v bs`: straight-line ops `w` followed by `leafSplit` on sparse vector `v` and sub-certificates `bs`, combined via `&&`!

Every straight-line word list `w` has length `<= 8` (240-bit words packing 16×15-bit tokens each),
so max stack depth is strictly `<= 40` across the entire 5.2M-configuration universe!
-/

namespace Gk05

def bitsOfTree : Nat → Nat → Nat → List Nat
  | 0, m, lo => if m == 0 then [] else [lo]
  | d + 1, m, lo =>
    if m == 0 then []
    else
      let half := Nat.shiftLeft 1 d
      let loMask := Nat.sub (Nat.shiftLeft 1 half) 1
      let mLo := Nat.land m loMask
      let mHi := Nat.shiftRight m half
      if mLo == 0 then bitsOfTree d mHi (lo + half)
      else if mHi == 0 then bitsOfTree d mLo lo
      else bitsOfTree d mLo lo ++ bitsOfTree d mHi (lo + half)

def bitsOfFast (m : Nat) : List Nat := bitsOfTree 7 m 0

def hUAList : List Nat :=
  [2, 5, 11, 14, 17, 21, 26, 29, 30, 32, 35, 39, 44, 47, 50, 51, 54, 57, 59,
   65, 66, 71, 72, 74, 77, 80, 81, 86, 87, 92, 95, 96, 105, 107, 110, 116, 117, 119]

/-- Single step of `asymScan` at index `k`.
Returns `none` (contradiction/dead), `some (true, Pr', Pc', Er', Ec')` (done scanning, continue),
or `some (false, Pr', Pc', Er', Ec')` (advance to `k + 1` with `hp0 + k ∈ P ↔ hp1 - k ∈ P`). -/
def asymSyncE (hd0 hd1 k Er Ec : Nat) : Option (Nat × Nat) :=
  let xa := hd0 + k
  if xa > hd1 then some (Er, Ec)
  else
    let xb := hd1 - k
    let bxa := Nat.shiftLeft 1 xa
    let bxb := Nat.shiftLeft 1 xb
    let xaInC := Nat.land Ec bxa != 0
    let xbInC := Nat.land Ec bxb != 0
    if !xaInC && xbInC then
      if Nat.land Er bxb != 0 then none else some (Er, maskSub Ec bxb)
    else if !xbInC && xaInC then
      if Nat.land Er bxa != 0 then none else some (Er, maskSub Ec bxa)
    else
      let xaInR := Nat.land Er bxa != 0
      let xbInR := Nat.land Er bxb != 0
      if xaInR && !xbInR then
        if !xbInC then none else some (Nat.lor Er bxb, Ec)
      else if xbInR && !xaInR then
        if !xaInC then none else some (Nat.lor Er bxa, Ec)
      else some (Er, Ec)

def asymStep (hp0 hp1 hd0 hd1 k Pr Pc Er Ec : Nat) : Option (Bool × Nat × Nat × Nat × Nat) :=
  let a := hp0 + k
  let b := hp1 - k
  if a > b then none
  else
    let ba := Nat.shiftLeft 1 a
    let bb := Nat.shiftLeft 1 b
    let aIn := Nat.land Pr ba != 0
    let aOut := Nat.land Pc ba == 0
    let bIn := Nat.land Pr bb != 0
    let bOut := Nat.land Pc bb == 0
    if (aIn && bIn) || (aOut && bOut) then
      match asymSyncE hd0 hd1 k Er Ec with
      | none => none
      | some (Er1, Ec1) => some (false, Pr, Pc, Er1, Ec1)
    else
      let xa := hd0 + k
      let xb := hd1 - k
      let bxa := if xa <= 120 then Nat.shiftLeft 1 xa else 0
      let bxb := if k <= hd1 && xb <= 120 then Nat.shiftLeft 1 xb else 0
      let canAB := (!aOut) && (!bIn) && (Nat.land Ec bxa != 0) && (xa < hd1) && (2 * xa != hd0 + hd1)
      let canBA := (!bOut) && (!aIn) && (Nat.land Ec bxb != 0) && (k < hd1 - hd0) && (2 * xb != hd0 + hd1)
      if aIn && bOut then
        if !canAB then none else some (true, Pr, Pc, Nat.lor Er bxa, Ec)
      else if bIn && aOut then
        if !canBA then none else some (true, Pr, Pc, Nat.lor Er bxb, Ec)
      else
        let Pr1 := if !canAB && aIn then Nat.lor Pr bb else Pr
        let Pc1 := if !canAB && bOut then maskSub Pc ba else Pc
        let Pr2 := if !canBA && bIn then Nat.lor Pr1 ba else Pr1
        let Pc2 := if !canBA && aOut then maskSub Pc1 bb else Pc1
        if (!canAB) && (!canBA) then
          match asymSyncE hd0 hd1 k Er Ec with
          | none => none
          | some (Er1, Ec1) => some (false, Pr2, Pc2, Er1, Ec1)
        else some (true, Pr2, Pc2, Er, Ec)

/-- Binary-tree `asymScan` of depth `d` (runs up to `2^d` steps with recursion depth `d` instead of `2^d`!). -/
def asymTree (hp0 hp1 hd0 hd1 : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Option (Bool × Nat × Nat × Nat × Nat × Nat)
  | 0, k, Pr, Pc, Er, Ec =>
    match asymStep hp0 hp1 hd0 hd1 k Pr Pc Er Ec with
    | none => none
    | some (done, Pr1, Pc1, Er1, Ec1) => some (done, k + 1, Pr1, Pc1, Er1, Ec1)
  | d + 1, k, Pr, Pc, Er, Ec =>
    match asymTree hp0 hp1 hd0 hd1 d k Pr Pc Er Ec with
    | none => none
    | some (true, k1, Pr1, Pc1, Er1, Ec1) => some (true, k1, Pr1, Pc1, Er1, Ec1)
    | some (false, k1, Pr1, Pc1, Er1, Ec1) => asymTree hp0 hp1 hd0 hd1 d k1 Pr1 Pc1 Er1 Ec1

def asymScanFast (hp0 hp1 hd0 hd1 : Nat) (Pr Pc Er Ec : Nat) : Option (Nat × Nat × Nat × Nat) :=
  match asymTree hp0 hp1 hd0 hd1 6 1 Pr Pc Er Ec with
  | some (true, _, Pr1, Pc1, Er1, Ec1) => some (Pr1, Pc1, Er1, Ec1)
  | _ => none

inductive CertTree where
  | L (w : List Nat)
  | B (w : List Nat) (b : Nat) (l r : CertTree)
  | P (w : List Nat) (v : List (Nat × Nat)) (bs : List CertTree)

structure TokStream where
  cur : Nat
  rem : Nat
  rest : List Nat

def mkTokStream (words : List Nat) : TokStream := ⟨0, 0, words⟩

def popTok (s : TokStream) : Nat × TokStream :=
  match s.rem with
  | r + 1 => (Nat.land s.cur 32767, ⟨Nat.shiftRight s.cur 15, r, s.rest⟩)
  | 0 =>
    match s.rest with
    | [] => (0, s)
    | w :: ws => (Nat.land w 32767, ⟨Nat.shiftRight w 15, 15, ws⟩)

def cleanForb (hs : Int) (Pr Pc Er Ec : Nat) : Option (Nat × Nat × Nat × Nat) :=
  let forbE := Nat.lor Pr (shiftMask Pr hs)
  if Nat.land Er forbE != 0 then none
  else
    let Ec1 := maskSub Ec forbE
    let forbP := Nat.lor (Nat.lor Er (shiftMask Er (-hs))) (Nat.lor (shiftMask Pr hs) (shiftMask Pr (-hs)))
    if Nat.land Pr forbP != 0 then none
    else
      let Pc1 := maskSub Pc forbP
      if (maskSub Pr Pc1 != 0) || (maskSub Er Ec1 != 0) || (Nat.land Pc1 maskA == 0) then none
      else some (Pr, Pc1, Er, Ec1)

def stepRowOp (hs : Int) (Pr Pc Er Ec x p : Nat) : Option (Option (Nat × Nat × Nat × Nat)) :=
  if x > 120 || p > 120 || 2 * ((x : Int) - (p : Int)) == hs then none
  else
    let m := Nat.land Pc (shiftMask Ec ((x : Int) - (p : Int) - hs))
    let bx := Nat.shiftLeft 1 x
    let bp := Nat.shiftLeft 1 p
    let pIn := Nat.land Pr bp != 0
    let xIn := Nat.land Er bx != 0
    if m == 0 then
      if pIn && xIn then some none
      else if xIn then some (some (Pr, maskSub Pc bp, Er, Ec))
      else if pIn then some (some (Pr, Pc, Er, maskSub Ec bx))
      else none
    else if Nat.land m (m - 1) == 0 && pIn && xIn then
      some (some (Nat.lor Pr m, Pc, Nat.lor Er (shiftMask m ((p : Int) + hs - (x : Int))), Ec))
    else none

def runRowOps (hs : Int) : Nat → Nat → Nat → Nat → Nat → TokStream → Option (Bool × Nat × Nat × Nat × Nat × TokStream)
  | 0, Pr, Pc, Er, Ec, st => some (false, Pr, Pc, Er, Ec, st)
  | n + 1, Pr, Pc, Er, Ec, st =>
    let (tok, st1) := popTok st
    let x := Nat.shiftRight tok 7
    let p := Nat.land tok 127
    match stepRowOp hs Pr Pc Er Ec x p with
    | none => none
    | some none => if n == 0 then some (true, Pr, Pc, Er, Ec, st1) else none
    | some (some (Pr1, Pc1, Er1, Ec1)) => runRowOps hs n Pr1 Pc1 Er1 Ec1 st1

def readDualCoeffs : Nat → TokStream → List (Int × Int) × TokStream
  | 0, st => ([], st)
  | n + 1, st =>
    let (tok, st1) := popTok st
    let hr : Int := (Nat.shiftRight tok 7 : Int) - 128
    let c : Int := (Nat.land tok 127 : Int) - 64
    let (rest, st2) := readDualCoeffs n st1
    ((hr, c) :: rest, st2)

def readNats : Nat → TokStream → List Nat × TokStream
  | 0, st => ([], st)
  | n + 1, st =>
    let (t, st1) := popTok st
    let (rest, st2) := readNats n st1
    (t :: rest, st2)

def readEqCerts : Nat → TokStream → List (Nat × List (Int × Int)) × TokStream
  | 0, st => ([], st)
  | n + 1, st =>
    let (hx, st1) := popTok st
    let (len, st2) := popTok st1
    let (cs, st3) := readDualCoeffs len st2
    let (rest, st4) := readEqCerts n st3
    ((hx, cs) :: rest, st4)

def evalDualAux (hs : Int) (pMask : Nat) (hx : Nat) : List (Int × Int) → Int → Int
  | [], acc => acc
  | (hr, c) :: rest, acc =>
    let p1 : Int := (hx : Int) - hr
    let c1 : Int := if p1 >= 0 && p1 <= 120 && testBit pMask p1.toNat then 1 else 0
    let p2 : Int := hr + (hx : Int) - hs
    let c2 : Int := if p2 >= 0 && p2 <= 120 && testBit pMask p2.toNat then 1 else 0
    evalDualAux hs pMask hx rest (acc + c * (c1 - c2))

def evalDual (hs : Int) (pMask : Nat) (coeffs : List (Int × Int)) (hx : Nat) : Int :=
  evalDualAux hs pMask hx coeffs 0

def checkDualNonneg (hs : Int) (pMask : Nat) (coeffs : List (Int × Int)) : List Nat → Nat → Option Nat
  | [], dropM => some dropM
  | hx :: rest, dropM =>
    let v := evalDual hs pMask coeffs hx
    if v < 0 then none
    else if v > 0 then checkDualNonneg hs pMask coeffs rest (Nat.lor dropM (Nat.shiftLeft 1 hx))
    else checkDualNonneg hs pMask coeffs rest dropM

def checkZeroOthers (hs : Int) (pMask : Nat) (coeffs : List (Int × Int)) (hx xRef : Nat) : List Nat → Bool
  | [] => true
  | hy :: rest =>
    let ok := if hy == hx || hy == xRef then true else evalDual hs pMask coeffs hy == 0
    ok && checkZeroOthers hs pMask coeffs hx xRef rest

def checkAllEqLoop (hs : Int) (pMask hd0 hd1 : Nat) (eBits : List Nat)
    (eqs : List (Nat × List (Int × Int))) : List Nat → Bool
  | [] => true
  | hx :: rest =>
    let ok :=
      if hx == hd0 || hx == hd1 then true
      else
        match eqs.find? (fun p => p.1 == hx) with
        | none => false
        | some (_, cs) =>
          let a := evalDual hs pMask cs hx
          let b := evalDual hs pMask cs hd0
          a > 0 && b == -a && checkZeroOthers hs pMask cs hx hd0 eBits
    ok && checkAllEqLoop hs pMask hd0 hd1 eBits eqs rest

def checkFracEqLoop (hs : Int) (pMask x1 : Nat) (eBits : List Nat)
    (eqs : List (Nat × List (Int × Int))) : List Nat → Bool
  | [] => true
  | hx :: rest =>
    let ok :=
      if hx == x1 then true
      else
        match eqs.find? (fun p => p.1 == hx) with
        | none => false
        | some (_, cs) =>
          let a := evalDual hs pMask cs hx
          let b := evalDual hs pMask cs x1
          a > 0 && a == -2 * b && checkZeroOthers hs pMask cs hx x1 eBits
    ok && checkFracEqLoop hs pMask x1 eBits eqs rest

def checkFracGeom (hs : Int) (pMask Ec : Nat) (cBits : List Nat) (hd : Nat) (hu hv : Int) (x1 : Nat) : Bool :=
  !cBits.isEmpty &&
  cBits.all (· <= 120) &&
  hu < hv &&
  hu + hv == hs + (hd : Int) &&
  x1 <= 120 &&
  testBit Ec x1 &&
  let cMask := listToMask cBits
  let pOk :=
    if hd == 0 then cMask == pMask
    else
      cBits.all (fun c => c + hd <= 120) &&
      let cdMask := Nat.shiftLeft cMask hd
      Nat.land cMask cdMask == 0 && Nat.lor cMask cdMask == pMask
  let cuOk := cBits.all fun c =>
    let t : Int := (c : Int) + hu
    t >= 0 && t <= 120 && testBit Ec t.toNat
  let cvOk := cBits.all fun c =>
    let t : Int := (c : Int) + hv
    t >= 0 && t <= 120 && testBit Ec t.toNat
  pOk && cuOk && cvOk &&
  let cuMask := shiftMask cMask hu
  let cvMask := shiftMask cMask hv
  Nat.land cuMask cvMask == Nat.shiftLeft 1 x1 &&
  maskSub Ec (Nat.lor cuMask cvMask) == 0 &&
  maskSub Ec maskUA == 0 &&
  Nat.land Ec (Nat.lor pMask (shiftMask pMask hs)) == 0

def evalSparseV (v : List (Nat × Nat)) (k : Int) : Nat :=
  if k < 0 then 0
  else
    let kn := k.toNat
    match v.find? (fun p => p.1 == kn) with
    | none => 0
    | some (_, val) => val

def checkSparseHr (hs hr : Int) (pBits : List Nat) (v : List (Nat × Nat)) : Bool :=
  let sL := pBits.foldl (fun acc hp => acc + evalSparseV v ((hp : Int) + hr)) 0
  let sR := pBits.foldl (fun acc hp => acc + evalSparseV v ((hp : Int) + hs - hr)) 0
  sL == sR

def checkSparsePolyV (hs : Int) (pBits : List Nat) (v : List (Nat × Nat)) : Bool :=
  v.all fun (hx, _) =>
    pBits.all fun hp =>
      checkSparseHr hs ((hx : Int) - (hp : Int)) pBits v &&
      checkSparseHr hs ((hp : Int) + hs - (hx : Int)) pBits v

def listNodup : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && listNodup xs

def checkSplitVec (hs : Int) (pMask Ec hd0 : Nat) (v : List (Nat × Nat)) : Bool :=
  !v.isEmpty &&
  maskSub Ec maskUA == 0 &&
  Nat.land Ec (Nat.lor pMask (shiftMask pMask hs)) == 0 &&
  v.all (fun (hx, val) => val > 0 && hx <= 120 && hx != hd0 && testBit Ec hx) &&
  listNodup (v.map Prod.fst) &&
  checkSparsePolyV hs (bitsOfFast pMask) v

/-- Run straight-line initial ops from `st` (`0` = stop & return state; `2` = clean; `3` = asym; `4` = rows; `6` = dualDrop).
Returns `none` on invalid op, `some none` if killed, `some (some (Pr, Pc, Er, Ec))` on stop! -/
def runStraight (hs : Int) (hp0 hp1 hd0 hd1 : Nat) :
    Nat → Nat → Nat → Nat → Nat → TokStream → Option (Option (Nat × Nat × Nat × Nat))
  | 0, _, _, _, _, _ => none
  | fuel + 1, Pr, Pc, Er, Ec, st =>
    let (op, st1) := popTok st
    if op == 0 then some (some (Pr, Pc, Er, Ec))
    else if op == 2 then
      match cleanForb hs Pr Pc Er Ec with
      | none => some none
      | some (Pr1, Pc1, Er1, Ec1) => runStraight hs hp0 hp1 hd0 hd1 fuel Pr1 Pc1 Er1 Ec1 st1
    else if op == 3 then
      match asymScanFast hp0 hp1 hd0 hd1 Pr Pc Er Ec with
      | none => some none
      | some (Pr1, Pc1, Er1, Ec1) => runStraight hs hp0 hp1 hd0 hd1 fuel Pr1 Pc1 Er1 Ec1 st1
    else if op == 4 then
      let (n, st2) := popTok st1
      match runRowOps hs n Pr Pc Er Ec st2 with
      | none => none
      | some (true, _, _, _, _, _) => some none
      | some (false, Pr1, Pc1, Er1, Ec1, st3) => runStraight hs hp0 hp1 hd0 hd1 fuel Pr1 Pc1 Er1 Ec1 st3
    else if op == 6 then
      if maskSub Pc Pr != 0 then none
      else
        let (len, st2) := popTok st1
        let (cs, st3) := readDualCoeffs len st2
        match checkDualNonneg hs Pr cs (bitsOfFast Ec) 0 with
        | none => none
        | some dropM =>
          let Ec1 := maskSub Ec dropM
          runStraight hs hp0 hp1 hd0 hd1 fuel Pr Pc Er Ec1 st3
    else none

/-- Run straight-line leaf cert ending in `0=deadForb`, `1=deadAsym`, `4=rowsKill`, `7=leafAllEq`, `8=leafFrac`. -/
def runLeaf (hs : Int) (hp0 hp1 hd0 hd1 : Nat) :
    Nat → Nat → Nat → Nat → Nat → TokStream → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, Pr, Pc, Er, Ec, st =>
    let (op, st1) := popTok st
    if op == 0 then
      match cleanForb hs Pr Pc Er Ec with
      | none => true
      | some _ => false
    else if op == 1 then
      match asymScanFast hp0 hp1 hd0 hd1 Pr Pc Er Ec with
      | none => true
      | some _ => false
    else if op == 2 then
      match cleanForb hs Pr Pc Er Ec with
      | none => true
      | some (Pr1, Pc1, Er1, Ec1) => runLeaf hs hp0 hp1 hd0 hd1 fuel Pr1 Pc1 Er1 Ec1 st1
    else if op == 3 then
      match asymScanFast hp0 hp1 hd0 hd1 Pr Pc Er Ec with
      | none => true
      | some (Pr1, Pc1, Er1, Ec1) => runLeaf hs hp0 hp1 hd0 hd1 fuel Pr1 Pc1 Er1 Ec1 st1
    else if op == 4 then
      let (n, st2) := popTok st1
      match runRowOps hs n Pr Pc Er Ec st2 with
      | none => false
      | some (true, _, _, _, _, _) => true
      | some (false, Pr1, Pc1, Er1, Ec1, st3) => runLeaf hs hp0 hp1 hd0 hd1 fuel Pr1 Pc1 Er1 Ec1 st3
    else if op == 6 then
      if maskSub Pc Pr != 0 then false
      else
        let (len, st2) := popTok st1
        let (cs, st3) := readDualCoeffs len st2
        match checkDualNonneg hs Pr cs (bitsOfFast Ec) 0 with
        | none => false
        | some dropM =>
          let Ec1 := maskSub Ec dropM
          runLeaf hs hp0 hp1 hd0 hd1 fuel Pr Pc Er Ec1 st3
    else if op == 7 then
      if maskSub Pc Pr != 0 || !testBit Ec hd0 then false
      else
        let (neq, st2) := popTok st1
        let (eqs, _) := readEqCerts neq st2
        checkAllEqLoop hs Pr hd0 hd1 (bitsOfFast Ec) eqs (bitsOfFast Ec)
    else if op == 8 then
      if maskSub Pc Pr != 0 then false
      else
        let (lenC, st2) := popTok st1
        let (cBits, st3) := readNats lenC st2
        let (hd, st4) := popTok st3
        let (huRaw, st5) := popTok st4
        let (hvRaw, st6) := popTok st5
        let (x1, st7) := popTok st6
        let (neq, st8) := popTok st7
        let (eqs, _) := readEqCerts neq st8
        let hu : Int := (huRaw : Int) - 256
        let hv : Int := (hvRaw : Int) - 256
        let eBits := bitsOfFast Ec
        checkFracGeom hs Pr Ec cBits hd hu hv x1 &&
        checkFracEqLoop hs Pr x1 eBits eqs eBits
    else false

def runSplitList (runOne : Nat → CertTree → Bool) : List (Nat × Nat) → List CertTree → Bool
  | [], [] => true
  | (hx, _) :: vs, c :: cs => runOne hx c && runSplitList runOne vs cs
  | _, _ => false

/-- Main zero-thunk-chaining tree verifier! Structurally recursive on `fuel : Nat`! -/
def verifyTree (hs : Int) (hp0 hp1 hd0 hd1 : Nat) :
    Nat → Nat → Nat → Nat → Nat → CertTree → Bool
  | 0, _, _, _, _, _ => false
  | _ + 1, Pr, Pc, Er, Ec, CertTree.L w =>
    runLeaf hs hp0 hp1 hd0 hd1 32 Pr Pc Er Ec (mkTokStream w)
  | fuel + 1, Pr, Pc, Er, Ec, CertTree.B w b l r =>
    if b > 120 then false
    else
      match runStraight hs hp0 hp1 hd0 hd1 32 Pr Pc Er Ec (mkTokStream w) with
      | none => false
      | some none => true
      | some (some (Pr1, Pc1, Er1, Ec1)) =>
        let bb := Nat.shiftLeft 1 b
        verifyTree hs hp0 hp1 hd0 hd1 fuel (Nat.lor Pr1 bb) Pc1 Er1 Ec1 l &&
        verifyTree hs hp0 hp1 hd0 hd1 fuel Pr1 (maskSub Pc1 bb) Er1 Ec1 r
  | fuel + 1, Pr, Pc, Er, Ec, CertTree.P w v bs =>
    match runStraight hs hp0 hp1 hd0 hd1 32 Pr Pc Er Ec (mkTokStream w) with
    | none => false
    | some none => true
    | some (some (Pr1, Pc1, Er1, Ec1)) =>
      if maskSub Pc1 Pr1 != 0 then false
      else
        checkSplitVec hs Pr1 Ec1 hd0 v &&
        runSplitList
          (fun hx c => verifyTree hs hp0 hp1 hd0 hd1 fuel Pr1 Pc1 Er1 (maskSub Ec1 (Nat.shiftLeft 1 hx)) c)
          v bs

def checkPairCert (hs : Int) (Pc0 : Nat) (hp0 hp1 : Nat) : List Nat → List CertTree → Bool
  | [], _ => true
  | hd0 :: rest, qCerts =>
    let hd1Int : Int := (hp0 : Int) + (hp1 : Int) + hs - (hd0 : Int)
    if hd1Int <= (hd0 : Int) || hd1Int > 120 then
      checkPairCert hs Pc0 hp0 hp1 rest qCerts
    else
      let hd1 := hd1Int.toNat
      if !testBit maskUA hd1 then
        checkPairCert hs Pc0 hp0 hp1 rest qCerts
      else if (hd0 : Int) == hp0 || (hd0 : Int) == hp1 || (hd0 : Int) == hp0 + hs || (hd0 : Int) == hp1 + hs ||
              (hd1 : Int) == hp0 || (hd1 : Int) == hp1 || (hd1 : Int) == hp0 + hs || (hd1 : Int) == hp1 + hs then
        checkPairCert hs Pc0 hp0 hp1 rest qCerts
      else
        let Pr := Nat.lor (Nat.shiftLeft 1 hp0) (Nat.shiftLeft 1 hp1)
        let Er := Nat.lor (Nat.shiftLeft 1 hd0) (Nat.shiftLeft 1 hd1)
        let Ec := Nat.land maskUA (rangeMask hd0 hd1)
        match cleanForb hs Pr Pc0 Er Ec with
        | none => checkPairCert hs Pc0 hp0 hp1 rest qCerts
        | some (Pr1, Pc1, Er1, Ec1) =>
          match asymScanFast hp0 hp1 hd0 hd1 Pr1 Pc1 Er1 Ec1 with
          | none => checkPairCert hs Pc0 hp0 hp1 rest qCerts
          | some (Pr2, Pc2, Er2, Ec2) =>
            match qCerts with
            | [] => false
            | c :: qRest =>
              verifyTree hs hp0 hp1 hd0 hd1 24 Pr2 Pc2 Er2 Ec2 c &&
              checkPairCert hs Pc0 hp0 hp1 rest qRest

def checkHp0Cert (hs : Int) (gxMask : Nat) (hUA : List Nat) (hp0 : Nat) :
    List Nat → List (List CertTree) → Bool
  | [], _ => true
  | hp1 :: rest, pCerts =>
    if (hp0 : Int) + hs == (hp1 : Int) || (hp1 : Int) + hs == (hp0 : Int) then
      checkHp0Cert hs gxMask hUA hp0 rest pCerts
    else
      let Pc0 := Nat.land gxMask (rangeMask hp0 hp1)
      if Nat.land Pc0 maskA == 0 then
        checkHp0Cert hs gxMask hUA hp0 rest pCerts
      else
        match pCerts with
        | [] => false
        | pairCerts :: pRest =>
          checkPairCert hs Pc0 hp0 hp1 hUA pairCerts &&
          checkHp0Cert hs gxMask hUA hp0 rest pRest

def checkForSCertLoop (hs : Int) (gxMask : Nat) (hUA : List Nat) :
    List Nat → List (List (List CertTree)) → Bool
  | [], _ => true
  | hp0 :: rest, sCerts =>
    match sCerts with
    | [] => false
    | hp0Certs :: sRest =>
      checkHp0Cert hs gxMask hUA hp0 rest hp0Certs &&
      checkForSCertLoop hs gxMask hUA rest sRest

def checkForSCert (hs : Int) (sCerts : List (List (List CertTree))) : Bool :=
  let gxMask := Nat.land maskU (shiftMask maskUA (-hs))
  if Nat.land gxMask maskA == 0 then true
  else checkForSCertLoop hs gxMask hUAList (bitsOfFast gxMask) sCerts

lemma checkForSCertLoop_cons {hs : Int} {gxMask : Nat} {hUA : List Nat}
    {hp0 : Nat} {rest : List Nat} {c0 : List (List CertTree)} {cs : List (List (List CertTree))}
    (h0 : checkHp0Cert hs gxMask hUA hp0 rest c0 = true)
    (h1 : checkForSCertLoop hs gxMask hUA rest cs = true) :
    checkForSCertLoop hs gxMask hUA (hp0 :: rest) (c0 :: cs) = true := by
  simp only [checkForSCertLoop, h0, h1, Bool.and_self]

lemma checkHp0Cert_skip_shift {hs : Int} {gxMask : Nat} {hUA : List Nat}
    {hp0 hp1 : Nat} {rest : List Nat} {pCerts : List (List CertTree)}
    (hshift : ((hp0 : Int) + hs == (hp1 : Int) || (hp1 : Int) + hs == (hp0 : Int)) = true) :
    checkHp0Cert hs gxMask hUA hp0 (hp1 :: rest) pCerts =
      checkHp0Cert hs gxMask hUA hp0 rest pCerts := by
  simp only [checkHp0Cert, hshift, ↓reduceIte]

lemma checkHp0Cert_skip_A {hs : Int} {gxMask : Nat} {hUA : List Nat}
    {hp0 hp1 : Nat} {rest : List Nat} {pCerts : List (List CertTree)}
    (hshift : ((hp0 : Int) + hs == (hp1 : Int) || (hp1 : Int) + hs == (hp0 : Int)) = false)
    (hA : (Nat.land (Nat.land gxMask (rangeMask hp0 hp1)) maskA == 0) = true) :
    checkHp0Cert hs gxMask hUA hp0 (hp1 :: rest) pCerts =
      checkHp0Cert hs gxMask hUA hp0 rest pCerts := by
  simp only [checkHp0Cert, hshift, Bool.false_eq_true, ↓reduceIte, hA]

lemma checkHp0Cert_cons {hs : Int} {gxMask : Nat} {hUA : List Nat}
    {hp0 hp1 : Nat} {rest : List Nat} {c0 : List CertTree} {cs : List (List CertTree)}
    (hshift : ((hp0 : Int) + hs == (hp1 : Int) || (hp1 : Int) + hs == (hp0 : Int)) = false)
    (hA : (Nat.land (Nat.land gxMask (rangeMask hp0 hp1)) maskA == 0) = false)
    (hpair : checkPairCert hs (Nat.land gxMask (rangeMask hp0 hp1)) hp0 hp1 hUA c0 = true)
    (hrest : checkHp0Cert hs gxMask hUA hp0 rest cs = true) :
    checkHp0Cert hs gxMask hUA hp0 (hp1 :: rest) (c0 :: cs) = true := by
  simp only [checkHp0Cert, hshift, hA, Bool.false_eq_true, ↓reduceIte, hpair, hrest, Bool.and_self]

end Gk05
