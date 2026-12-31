import Mathlib

/-!
# Bitmask Branch-and-Bound + Exact Integer RREF Checker for GK05 (`N = 1024`)

Pure kernel-reducible `Bool` checker in half-coordinates `hx = (x - 263) / 2 ∈ [0, 120]`,
using GMP `Nat` bit operations (`Nat.land`, `Nat.lor`, `Nat.shiftLeft`, `Nat.shiftRight`)
and exact integer RREF (`max_int = 2`) with certified `dim 0`, `dim 1`, Rule Z, and `dim ≥ 2`
minimality-splitting leaf verification.
-/

namespace Gk05

def maskAll : Nat := Nat.sub (Nat.shiftLeft 1 121) 1

def uBits : List Nat :=
  [0, 2, 5, 9, 11, 14, 15, 17, 21, 24, 26, 29, 30, 32, 35, 39, 42, 44, 47, 50, 51, 54, 57, 59,
   60, 65, 66, 71, 72, 74, 77, 80, 81, 84, 86, 87, 92, 95, 96, 99, 102, 105, 107, 110, 116, 117, 119, 120]

def aBits : List Nat :=
  [0, 9, 15, 24, 42, 60, 84, 99, 102, 120]

def listToMask : List Nat → Nat
  | [] => 0
  | b :: bs => Nat.lor (Nat.shiftLeft 1 b) (listToMask bs)

def maskU : Nat := listToMask uBits
def maskA : Nat := listToMask aBits
def maskUA : Nat := Nat.land maskU (Nat.sub maskAll maskA)

def shiftMask (m : Nat) : Int → Nat
  | Int.ofNat n => Nat.land (Nat.shiftLeft m n) maskAll
  | Int.negSucc n => Nat.shiftRight m (n + 1)

def maskSub (a b : Nat) : Nat := Nat.land a (Nat.sub maskAll b)

def testBit (m b : Nat) : Bool := Nat.land (Nat.shiftRight m b) 1 != 0

def bitsOfAux : Nat → Nat → Nat → List Nat → List Nat
  | 0, m, lo, acc => if m == 0 then acc else lo :: acc
  | d + 1, m, lo, acc =>
    if m == 0 then acc
    else
      let half := Nat.shiftLeft 1 d
      let loMask := Nat.sub (Nat.shiftLeft 1 half) 1
      let mHi := Nat.shiftRight m half
      let mLo := Nat.land m loMask
      let acc1 := if mHi == 0 then acc else bitsOfAux d mHi (lo + half) acc
      if mLo == 0 then acc1 else bitsOfAux d mLo lo acc1

def bitsOf (m : Nat) : List Nat := bitsOfAux 7 m 0 []

def rangeMask (lo hi : Nat) : Nat :=
  Nat.sub (Nat.shiftLeft 1 (hi + 1)) (Nat.shiftLeft 1 lo)

/-! ## Section 1: Exact Integer Matrix Operations & RREF -/

def rowGcd : List Int → Nat
  | [] => 0
  | v :: vs => Nat.gcd v.natAbs (rowGcd vs)

def normRow (r : List Int) : List Int :=
  let g := rowGcd r
  if g <= 1 then r else r.map (fun v => v / (g : Int))

def negRow (r : List Int) : List Int := r.map (fun v => -v)

def combRow (a : Int) (r1 : List Int) (b : Int) (r2 : List Int) : List Int :=
  List.zipWith (fun x y => a * x - b * y) r1 r2

def addRow (r1 r2 : List Int) : List Int := List.zipWith (· + ·) r1 r2
def subRow (r1 r2 : List Int) : List Int := List.zipWith (· - ·) r1 r2

def dotInt (r1 r2 : List Int) : Int :=
  (List.zipWith (· * ·) r1 r2).foldl (· + ·) 0

def rowAllZero (r : List Int) : Bool := r.all (· == 0)

def getCol (r : List Int) (c : Nat) : Int := r.getD c 0

-- Find first row index with nonzero entry at col c (searching rows with index >= start)
def findPivotRow (c : Nat) : List (List Int) → Option (List Int × List (List Int))
  | [] => none
  | r :: rs =>
    if getCol r c != 0 then some (r, rs)
    else
      match findPivotRow c rs with
      | none => none
      | some (piv, rest) => some (piv, r :: rest)

def elimWithPivot (c : Nat) (piv : List Int) (pv : Int) (rows : List (List Int)) : List (List Int) :=
  rows.map fun r =>
    let fac := getCol r c
    if fac == 0 then r
    else
      let g := Nat.gcd pv.natAbs fac.natAbs
      let a : Int := pv / (g : Int)
      let b : Int := fac / (g : Int)
      normRow (combRow a r b piv)

-- Exact integer RREF returning `(pivotRows, pivotCols)` where `pivotRows` is aligned with `pivotCols`
def rrefLoop (ncols : Nat) : Nat → Nat → List (List Int) → List (List Int) → List Nat → (List (List Int) × List Nat)
  | 0, _, done, _, pcols => (done, pcols)
  | fuel + 1, c, done, rem, pcols =>
    if c >= ncols then (done, pcols)
    else
      match findPivotRow c rem with
      | none => rrefLoop ncols fuel (c + 1) done rem pcols
      | some (piv0, rest) =>
        let piv1 := if getCol piv0 c < 0 then negRow piv0 else piv0
        let piv := normRow piv1
        let pv := getCol piv c
        let done' := elimWithPivot c piv pv done
        let rest' := elimWithPivot c piv pv rest
        rrefLoop ncols fuel (c + 1) (done' ++ [piv]) rest' (pcols ++ [c])

def intRREF (rows : List (List Int)) (ncols : Nat) : List (List Int) × List Nat :=
  rrefLoop ncols ncols 0 [] rows []

-- Build polynomial equation rows for fixed `(hs, P_bits, E_bits)`!
-- Active half-offsets `hr` with `2 * hr < hs` from `hx - hp` and `hp + hs - hx`
def collectHrAux (hs : Int) (pBits : List Nat) (hx : Nat) (acc : List Int) : List Int :=
  pBits.foldl (fun a hp =>
    let hr1 : Int := (hx : Int) - (hp : Int)
    let a1 := if 2 * hr1 < hs && !a.contains hr1 then hr1 :: a else a
    let hr2 : Int := (hp : Int) + hs - (hx : Int)
    if 2 * hr2 < hs && !a1.contains hr2 then hr2 :: a1 else a1) acc

def collectHrs (hs : Int) (pBits eBits : List Nat) : List Int :=
  eBits.foldl (fun acc hx => collectHrAux hs pBits hx acc) []

def buildRowForHr (hs hr : Int) (pMask : Nat) (eBits : List Nat) : List Int :=
  eBits.map fun hx =>
    let p1 : Int := (hx : Int) - hr
    let c1 : Int := if p1 >= 0 && p1 <= 120 && testBit pMask p1.toNat then 1 else 0
    let p2 : Int := hr + (hx : Int) - hs
    let c2 : Int := if p2 >= 0 && p2 <= 120 && testBit pMask p2.toNat then 1 else 0
    c1 - c2

def buildPolyRows (hs : Int) (pMask : Nat) (pBits eBits : List Nat) : List (List Int) :=
  let hrs := collectHrs hs pBits eBits
  (hrs.map fun hr => buildRowForHr hs hr pMask eBits).filter (fun r => !rowAllZero r)

/-! ## Section 2: Certified Leaf Verification (`dim 0`, `Rule Z`, `dim 1`, `dim ≥ 2`) -/

-- Check if a single row has `r[0] != 0` and all other entries `0`
def isCol0ZeroRow (r : List Int) : Bool :=
  match r with
  | [] => false
  | v :: vs => v != 0 && vs.all (· == 0)

-- Rule Z: find any row `r` in `R`, or `±(r1 ± r2)`, that is all `>= 0` and has at least one `> 0`
def isPosNonzeroRow (r : List Int) : Bool :=
  r.all (· >= 0) && r.any (· > 0)

def findZeroForcingPair : List (List Int) → Option (List Int)
  | [] => none
  | r1 :: rest =>
    let hit := rest.findSome? fun r2 =>
      let s1 := addRow r1 r2
      if isPosNonzeroRow s1 then some s1
      else if isPosNonzeroRow (negRow s1) then some (negRow s1)
      else
        let s2 := subRow r1 r2
        if isPosNonzeroRow s2 then some s2
        else if isPosNonzeroRow (negRow s2) then some (negRow s2)
        else none
    match hit with
    | some z => some z
    | none => findZeroForcingPair rest

def findZeroForcingRow (R : List (List Int)) : Option (List Int) :=
  match R.find? (fun r => isPosNonzeroRow r || isPosNonzeroRow (negRow r)) with
  | some r => some (if isPosNonzeroRow r then r else negRow r)
  | none => findZeroForcingPair R

-- Remove from `eBits` all positions where `zRow` is `> 0`
def dropForcedZeros (eBits : List Nat) (zRow : List Int) : List Nat :=
  (List.zip eBits zRow).filterMap fun (hx, v) => if v > 0 then none else some hx

def checkTwoTermRowAux (j f : Nat) (n d : Int) : Nat → List Int → Bool
  | _, [] => true
  | idx, v :: vs =>
    let ok :=
      if idx == j then v == d
      else if idx == f then v == -n
      else v == 0
    ok && checkTwoTermRowAux j f n d (idx + 1) vs

def checkTwoTermRow (r : List Int) (j f : Nat) (n d : Int) : Bool :=
  d > 0 && checkTwoTermRowAux j f n d 0 r

def extractDim1Aux (R : List (List Int)) (pcols : List Nat) (f : Nat) : Nat → List (Int × Int) → Option (List (Int × Int))
  | 0, acc => some acc
  | j + 1, acc =>
    if j == f then extractDim1Aux R pcols f j ((1, 1) :: acc)
    else
      match (List.zip pcols R).find? (fun (pc, _) => pc == j) with
      | none => none
      | some (_, r) =>
        let d := getCol r j
        let n := -(getCol r f)
        if checkTwoTermRow r j f n d then extractDim1Aux R pcols f j ((n, d) :: acc)
        else none

-- Extract `(nums, denoms)` for free variable `f` from `R, pcols` and CERTIFY every equation against `R`!
def extractDim1 (R : List (List Int)) (pcols : List Nat) (ncols f : Nat) : Option (List Int × List Int) :=
  match extractDim1Aux R pcols f ncols [] with
  | none => none
  | some pairs => some (pairs.map Prod.fst, pairs.map Prod.snd)

def splitPWithDAux (hd : Nat) : List Nat → List Nat → List Nat → Option (List Nat)
  | [], used, acc => if used.isEmpty then some acc.reverse else none
  | x :: xs, used, acc =>
    if used.contains x then
      splitPWithDAux hd xs (used.erase x) acc
    else if xs.contains (x + hd) then
      splitPWithDAux hd xs ((x + hd) :: used) (x :: acc)
    else none

-- Try splitting `pBits` into `C ∪ (C + hd)` disjoint (hd > 0)
def splitPWithD (pBits : List Nat) (hd : Nat) : Option (List Nat) :=
  splitPWithDAux hd pBits [] []

def allCD (pBits : List Nat) : List (List Nat × Nat) :=
  match pBits with
  | [] => []
  | p0 :: _ =>
    let pLast := pBits.getLastD p0
    let dList := (List.range (pLast - p0)).map (· + 1)
    let dSplits := dList.filterMap fun hd =>
      match splitPWithD pBits hd with
      | none => none
      | some cBits => some (cBits, hd)
    (pBits, 0) :: dSplits

-- Verify fractional witness `(C, hd, hu, hv)` for `twoW : List Nat` on `eBits`
def checkFracMatch (hs : Int) (pBits eBits : List Nat) (twoW : List Nat) : Bool :=
  let ones := twoW.count 2
  if ones != 1 then false
  else
    let eMask := listToMask eBits
    let cands := allCD pBits
    cands.any fun (cBits, hd) =>
      match cBits with
      | [] => false
      | c0 :: _ =>
        let cMask := listToMask cBits
        eBits.any fun y =>
          let hu : Int := (y : Int) - (c0 : Int)
          let hv : Int := hs + (hd : Int) - hu
          if hu >= hv then false
          else
            -- Check cBits + hu ⊆ eBits and cBits + hv ⊆ eBits (no overflow out of [0, 120]!)
            let cuOk := cBits.all fun c =>
              let t : Int := (c : Int) + hu
              t >= 0 && t <= 120 && testBit eMask t.toNat
            let cvOk := cBits.all fun c =>
              let t : Int := (c : Int) + hv
              t >= 0 && t <= 120 && testBit eMask t.toNat
            if !cuOk || !cvOk then false
            else
              let cuMask := shiftMask cMask hu
              let cvMask := shiftMask cMask hv
              (List.zip eBits twoW).all fun (hx, tw) =>
                let v1 : Nat := if testBit cuMask hx then 1 else 0
                let v2 : Nat := if testBit cvMask hx then 1 else 0
                tw == v1 + v2

-- Compute max ratio `(M_num, M_den)` and `twoW` for a nonnegative `dim = 1` ray `(nums, denoms)`
def checkDim1Frac (hs : Int) (pBits eBits : List Nat) (nums denoms : List Int) : Bool :=
  let pairs := List.zip nums denoms
  let (mNum, mDen) := pairs.foldl (fun (mn, md) (n, d) =>
    if n * md > mn * d then (n, d) else (mn, md)) (0, 1)
  if mNum <= 0 then false
  else
    let twoWOpt : Option (List Nat) :=
      pairs.foldr (fun (n, d) acc =>
        match acc with
        | none => none
        | some ws =>
          let num2 := 2 * n * mDen
          let den2 := d * mNum
          if num2 % den2 != 0 then none
          else
            let q := num2 / den2
            if q == 0 || q == 1 || q == 2 then some (q.toNat :: ws) else none) (some [])
    match twoWOpt with
    | none => false
    | some twoW => checkFracMatch hs pBits eBits twoW

-- Construct exact integer basis vector for free column `f` from `(R, pcols)`
def buildBasisVec (R : List (List Int)) (pcols : List Nat) (ncols f : Nat) : List Int :=
  let lcmD : Nat := (List.zip pcols R).foldl (fun acc (pc, r) =>
    let d := (getCol r pc).natAbs
    if d == 0 then acc else Nat.lcm acc d) 1
  let raw : List Int := (List.range ncols).map fun j =>
    if j == f then (lcmD : Int)
    else
      match (List.zip pcols R).find? (fun (pc, _) => pc == j) with
      | none => 0
      | some (_, r) =>
        let d := getCol r j
        if d == 0 then 0 else -(getCol r f) * ((lcmD / d.natAbs : Nat) : Int)
  normRow raw

def isValidSplitVec (origRows : List (List Int)) (v : List Int) : Bool :=
  getCol v 0 == 0 && isPosNonzeroRow v && origRows.all (fun r => dotInt r v == 0)

def findDim2Pair (origRows : List (List Int)) : List (List Int) → Option (List Int)
  | [] => none
  | v1 :: rest =>
    let hit := rest.findSome? fun v2 =>
      let c := combRow (getCol v2 0) v1 (getCol v1 0) v2
      let cn := normRow c
      if isValidSplitVec origRows cn then some cn
      else if isValidSplitVec origRows (negRow cn) then some (negRow cn)
      else none
    match hit with
    | some v => some v
    | none => findDim2Pair origRows rest

def findDim2SplitVec (origRows : List (List Int)) (R : List (List Int)) (pcols : List Nat) (ncols : Nat) : Option (List Int) :=
  let free := (List.range ncols).filter (fun c => !pcols.contains c)
  let bvs := free.map (buildBasisVec R pcols ncols)
  let single := bvs.findSome? fun v =>
    if isValidSplitVec origRows v then some v
    else if isValidSplitVec origRows (negRow v) then some (negRow v)
    else none
  match single with
  | some v => some v
  | none => findDim2Pair origRows bvs

def verifySplitLoop (fn : List Nat → Bool) (eBits : List Nat) : Nat → List Int → Bool
  | _, [] => true
  | idx, val :: vs =>
    let ok := if val > 0 then fn (eBits.eraseIdx idx) else true
    ok && verifySplitLoop fn eBits (idx + 1) vs

def verifyLeaf (hs : Int) (pMask : Nat) (pBits : List Nat) (hd0 hd1 : Nat) : Nat → List Nat → Bool
  | 0, _ => false
  | fuel + 1, eBits =>
    match eBits with
    | [] => true
    | e0 :: _ =>
      if e0 != hd0 || !eBits.contains hd1 then true
      else
        let origRows := buildPolyRows hs pMask pBits eBits
        let ncols := eBits.length
        let (R, pcols) := intRREF origRows ncols
        -- Case 0: col 0 is forced to 0 directly
        if R.any isCol0ZeroRow then true
        else
          let free := (List.range ncols).filter (fun c => !pcols.contains c)
          match free with
          | [] => false -- should have been caught by col0ZeroRow!
          | [f] =>
            match extractDim1 R pcols ncols f with
            | none => false
            | some (nums0, denoms) =>
              let n0 := getCol nums0 0
              let d0 := getCol denoms 0
              if n0 == 0 then true
              else
                let nums := if n0 < 0 then negRow nums0 else nums0
                let n0' := if n0 < 0 then -n0 else n0
                if nums.any (· < 0) then true
                else if (List.zip nums denoms).all (fun (n, d) => n == 0 || n * d0 == n0' * d) then true
                else checkDim1Frac hs pBits eBits nums denoms
          | _ =>
            -- Rule Z: any row or pair of rows forces some variables to 0!
            match findZeroForcingRow R with
            | some zRow =>
              let eBits' := dropForcedZeros eBits zRow
              if eBits'.length < eBits.length then
                verifyLeaf hs pMask pBits hd0 hd1 fuel eBits'
              else false
            | none =>
              match findDim2SplitVec origRows R pcols ncols with
              | none => false
              | some v =>
                verifySplitLoop (verifyLeaf hs pMask pBits hd0 hd1 fuel) eBits 0 v

/-! ## Section 3: Bitmask Propagation & Branch-and-Bound Search -/

def asymScan (hp0 hp1 hd0 hd1 : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | 0, _, _, _, _, _ => none
  | fuel + 1, k, Pr, Pc, Er, Ec =>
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
      let xa := hd0 + k
      let xb := hd1 - k
      let inRange := (xa <= hd1) && (hd0 + k <= hd1)
      let bxa := if xa <= 120 then Nat.shiftLeft 1 xa else 0
      let bxb := if k <= hd1 && xb <= 120 then Nat.shiftLeft 1 xb else 0
      let syncE (Er0 Ec0 : Nat) : Option (Nat × Nat) :=
        if !inRange then some (Er0, Ec0)
        else
          let xaInC := Nat.land Ec0 bxa != 0
          let xbInC := Nat.land Ec0 bxb != 0
          if !xaInC && xbInC then
            if Nat.land Er0 bxb != 0 then none else some (Er0, maskSub Ec0 bxb)
          else if !xbInC && xaInC then
            if Nat.land Er0 bxa != 0 then none else some (Er0, maskSub Ec0 bxa)
          else
            let xaInR := Nat.land Er0 bxa != 0
            let xbInR := Nat.land Er0 bxb != 0
            if xaInR && !xbInR then
              if !xbInC then none else some (Nat.lor Er0 bxb, Ec0)
            else if xbInR && !xaInR then
              if !xaInC then none else some (Nat.lor Er0 bxa, Ec0)
            else some (Er0, Ec0)
      if (aIn && bIn) || (aOut && bOut) then
        match syncE Er Ec with
        | none => none
        | some (Er1, Ec1) => asymScan hp0 hp1 hd0 hd1 fuel (k + 1) Pr Pc Er1 Ec1
      else
        let canAB := (!aOut) && (!bIn) && (Nat.land Ec bxa != 0) && (xa < hd1) && (2 * xa != hd0 + hd1)
        let canBA := (!bOut) && (!aIn) && (Nat.land Ec bxb != 0) && (k < hd1 - hd0) && (2 * xb != hd0 + hd1)
        if aIn && bOut then
          if !canAB then none else some (Pr, Pc, Nat.lor Er bxa, Ec)
        else if bIn && aOut then
          if !canBA then none else some (Pr, Pc, Nat.lor Er bxb, Ec)
        else
          let st1 : Option (Nat × Nat) :=
            if !canAB then
              if aIn && bOut then none
              else
                let Pr1 := if aIn then Nat.lor Pr bb else Pr
                let Pc1 := if bOut then maskSub Pc ba else Pc
                some (Pr1, Pc1)
            else some (Pr, Pc)
          match st1 with
          | none => none
          | some (Pr1, Pc1) =>
            let st2 : Option (Nat × Nat) :=
              if !canBA then
                if bIn && aOut then none
                else
                  let Pr2 := if bIn then Nat.lor Pr1 ba else Pr1
                  let Pc2 := if aOut then maskSub Pc1 bb else Pc1
                  some (Pr2, Pc2)
              else some (Pr1, Pc1)
            match st2 with
            | none => none
            | some (Pr2, Pc2) =>
              if (!canAB) && (!canBA) then
                match syncE Er Ec with
                | none => none
                | some (Er1, Ec1) => asymScan hp0 hp1 hd0 hd1 fuel (k + 1) Pr2 Pc2 Er1 Ec1
              else some (Pr2, Pc2, Er, Ec)

def propPWithEr (hs : Int) (x : Nat) : List Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | [], Pr, Pc, Er, Ec => some (Pr, Pc, Er, Ec)
  | p :: ps, Pr, Pc, Er, Ec =>
    if 2 * ((x : Int) - (p : Int)) == hs then
      propPWithEr hs x ps Pr Pc Er Ec
    else
      let m := Nat.land Pc (shiftMask Ec ((x : Int) - (p : Int) - hs))
      let bp := Nat.shiftLeft 1 p
      if m == 0 then
        if Nat.land Pr bp != 0 then none
        else propPWithEr hs x ps Pr (maskSub Pc bp) Er Ec
      else if Nat.land m (m - 1) == 0 && Nat.land Pr bp != 0 then
        propPWithEr hs x ps (Nat.lor Pr m) Pc (Nat.lor Er (shiftMask m ((p : Int) + hs - (x : Int)))) Ec
      else
        propPWithEr hs x ps Pr Pc Er Ec

def propErLoop (hs : Int) : List Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | [], Pr, Pc, Er, Ec => some (Pr, Pc, Er, Ec)
  | x :: xs, Pr, Pc, Er, Ec =>
    match propPWithEr hs x (bitsOf Pc) Pr Pc Er Ec with
    | none => none
    | some (Pr1, Pc1, Er1, Ec1) => propErLoop hs xs Pr1 Pc1 Er1 Ec1

def propEWithPr (hs : Int) (p : Nat) : List Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | [], Pr, Pc, Er, Ec => some (Pr, Pc, Er, Ec)
  | x :: xs, Pr, Pc, Er, Ec =>
    if 2 * ((x : Int) - (p : Int)) == hs then
      propEWithPr hs p xs Pr Pc Er Ec
    else
      let m := Nat.land Pc (shiftMask Ec ((x : Int) - (p : Int) - hs))
      let bx := Nat.shiftLeft 1 x
      if m == 0 then
        if Nat.land Er bx != 0 then none
        else propEWithPr hs p xs Pr Pc Er (maskSub Ec bx)
      else if Nat.land m (m - 1) == 0 && Nat.land Er bx != 0 then
        propEWithPr hs p xs (Nat.lor Pr m) Pc (Nat.lor Er (shiftMask m ((p : Int) + hs - (x : Int)))) Ec
      else
        propEWithPr hs p xs Pr Pc Er Ec

def propPrLoop (hs : Int) : List Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | [], Pr, Pc, Er, Ec => some (Pr, Pc, Er, Ec)
  | p :: ps, Pr, Pc, Er, Ec =>
    match propEWithPr hs p (bitsOf Ec) Pr Pc Er Ec with
    | none => none
    | some (Pr1, Pc1, Er1, Ec1) => propPrLoop hs ps Pr1 Pc1 Er1 Ec1

def propagateBit (hs : Int) (hp0 hp1 hd0 hd1 : Nat) : Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat × Nat)
  | 0, Pr, Pc, Er, Ec => some (Pr, Pc, Er, Ec)
  | fuel + 1, Pr, Pc, Er, Ec =>
    let forbE := Nat.lor Pr (shiftMask Pr hs)
    if Nat.land Er forbE != 0 then none
    else
      let Ec1 := maskSub Ec forbE
      let forbP := Nat.lor (Nat.lor Er (shiftMask Er (-hs))) (Nat.lor (shiftMask Pr hs) (shiftMask Pr (-hs)))
      if Nat.land Pr forbP != 0 then none
      else
        let Pc1 := maskSub Pc forbP
        if (maskSub Pr Pc1 != 0) || (maskSub Er Ec1 != 0) || (Nat.land Pc1 maskA == 0) then none
        else
          match asymScan hp0 hp1 hd0 hd1 61 1 Pr Pc1 Er Ec1 with
          | none => none
          | some (Pr2, Pc2, Er2, Ec2) =>
            match propErLoop hs (bitsOf Er2) Pr2 Pc2 Er2 Ec2 with
            | none => none
            | some (Pr3, Pc3, Er3, Ec3) =>
              match propPrLoop hs (bitsOf Pr3) Pr3 Pc3 Er3 Ec3 with
              | none => none
              | some (Pr4, Pc4, Er4, Ec4) =>
                if Pr4 == Pr && Pc4 == Pc && Er4 == Er && Ec4 == Ec then
                  some (Pr4, Pc4, Er4, Ec4)
                else
                  propagateBit hs hp0 hp1 hd0 hd1 fuel Pr4 Pc4 Er4 Ec4

def pickBestAux (hp0 hp1 : Nat) : List Nat → Nat → Nat → Nat
  | [], bestB, _ => bestB
  | b :: bs, bestB, bestD =>
    let d := min (b - hp0) (hp1 - b)
    if d < bestD then pickBestAux hp0 hp1 bs b d else pickBestAux hp0 hp1 bs bestB bestD

def searchBit (hs : Int) (hp0 hp1 hd0 hd1 : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, Pr, Pc, Er, Ec =>
    match propagateBit hs hp0 hp1 hd0 hd1 16 Pr Pc Er Ec with
    | none => true
    | some (Pr1, Pc1, Er1, Ec1) =>
      let undec := maskSub Pc1 Pr1
      if undec == 0 then
        verifyLeaf hs Pr1 (bitsOf Pr1) hd0 hd1 25 (bitsOf Ec1)
      else
        match bitsOf undec with
        | [] => true
        | b0 :: bs =>
          let best := pickBestAux hp0 hp1 bs b0 (min (b0 - hp0) (hp1 - b0))
          let bb := Nat.shiftLeft 1 best
          searchBit hs hp0 hp1 hd0 hd1 fuel (Nat.lor Pr1 bb) Pc1 Er1 Ec1 &&
          searchBit hs hp0 hp1 hd0 hd1 fuel Pr1 (maskSub Pc1 bb) Er1 Ec1

def checkPair (hs : Int) (gxMask : Nat) (hp0 hp1 : Nat) : List Nat → Bool
  | [] => true
  | hd0 :: rest =>
    let hd1Int : Int := (hp0 : Int) + (hp1 : Int) + hs - (hd0 : Int)
    let ok0 : Bool :=
      if hd1Int <= (hd0 : Int) || hd1Int > 120 then true
      else
        let hd1 := hd1Int.toNat
        if !testBit maskUA hd1 then true
        else if (hd0 : Int) == hp0 || (hd0 : Int) == hp1 || (hd0 : Int) == hp0 + hs || (hd0 : Int) == hp1 + hs ||
                (hd1 : Int) == hp0 || (hd1 : Int) == hp1 || (hd1 : Int) == hp0 + hs || (hd1 : Int) == hp1 + hs then true
        else
          let Pc := Nat.land gxMask (rangeMask hp0 hp1)
          let Ec := Nat.land maskUA (rangeMask hd0 hd1)
          searchBit hs hp0 hp1 hd0 hd1 18
            (Nat.lor (Nat.shiftLeft 1 hp0) (Nat.shiftLeft 1 hp1)) Pc
            (Nat.lor (Nat.shiftLeft 1 hd0) (Nat.shiftLeft 1 hd1)) Ec
    ok0 && checkPair hs gxMask hp0 hp1 rest

def checkHp0Aux (hs : Int) (gxMask : Nat) (hUA : List Nat) (hp0 : Nat) : List Nat → Bool
  | [] => true
  | hp1 :: rest =>
    let ok0 : Bool :=
      if (hp0 : Int) + hs == (hp1 : Int) || (hp1 : Int) + hs == (hp0 : Int) then true
      else checkPair hs gxMask hp0 hp1 hUA
    ok0 && checkHp0Aux hs gxMask hUA hp0 rest

def checkForSLoop (hs : Int) (gxMask : Nat) (hUA : List Nat) : List Nat → Bool
  | [] => true
  | hp0 :: rest => checkHp0Aux hs gxMask hUA hp0 rest && checkForSLoop hs gxMask hUA rest

def checkForS (hs : Int) : Bool :=
  let gxMask := Nat.land maskU (shiftMask maskUA (-hs))
  if Nat.land gxMask maskA == 0 then true
  else checkForSLoop hs gxMask (bitsOf maskUA) (bitsOf gxMask)

end Gk05
