import Mathlib
import Conjectures.TriangleLogSaving.Gk04.Checker

/-!
# Certificate-Guided Kernel-Reducible Verifier for GK04 (`N = 1024`)

Zero-thunk-chaining verifier for:
1. Exclusion tree (`CertTree`: `D`, `P`, `K`, `B`, `X`) over all `(P, s) ∈ T` with persistent
   signed-equivalence-class peeling (`classes : List (Nat × Nat)`), `symK` domino propagation,
   and `boxK1` early closure.
2. Forward `extra` verification (`checkExtraCert`): `recover F` via sparse integer row combos
   + `k + 1` linearly independent `F_p`-kernel vectors (`p ∈ {2, 3, 5}`).
3. Forward `loss` verification (`checkLossCert`): `recover F` (`|F| ≤ 2`) + explicit rational
   valid `w*` + explicit basis of `ker(H)` proving all `2^k ≤ 4` binary vectors have strictly
   smaller `B`-score.
4. Exact-leaf exclusion (`checkUnimodElim`, `checkIntKer`, `checkLpDual`).
-/

namespace Gk04

/-! ## Section 1: Signed-Class Representation & `applyEq` -/

/-- Net coefficient of class `(pC, nC)` in equation `∑_{defPos} w - ∑_{defNeg} w`. -/
def classCoeff (defPos defNeg pC nC : Nat) : Int :=
  if Nat.land (Nat.lor defPos defNeg) (Nat.lor pC nC) == 0 then 0
  else
    (popcnt121 (Nat.land defPos pC) : Int) + (popcnt121 (Nat.land defNeg nC) : Int) -
    (popcnt121 (Nat.land defPos nC) : Int) - (popcnt121 (Nat.land defNeg pC) : Int)

/-- Partition `classes` into `(hit, rest)` where `hit` holds `(coeff, pC, nC)` for `coeff ≠ 0`. -/
def splitHitClasses (defPos defNeg : Nat) :
    List (Nat × Nat) → List (Int × Nat × Nat) × List (Nat × Nat)
  | [] => ([], [])
  | (pC, nC) :: cs =>
    match splitHitClasses defPos defNeg cs with
    | (hit, rest) =>
      let c := classCoeff defPos defNeg pC nC
      if c == 0 then (hit, (pC, nC) :: rest)
      else ((c, pC, nC) :: hit, rest)

/-- Merge two signed classes `(c1, p1, n1)` and `(c2, p2, n2)` with `c1, c2 ∈ {±1}`
under `c1 * t1 + c2 * t2 ∈ S`. -/
def mergeTwoClasses (c1 : Int) (p1 n1 : Nat) (c2 : Int) (p2 n2 : Nat) : Nat × Nat :=
  if c1 == c2 then (Nat.lor p1 n2, Nat.lor n1 p2)
  else (Nat.lor p1 p2, Nat.lor n1 n2)

/-- Extract up to 2 unmerged singleton terms `(±1, bitMask, 0)` from `(uPos, uNeg)`.
Returns `none` if `popcnt(uPos) + popcnt(uNeg) > 2`. -/
def extractUnmerged (uPos uNeg : Nat) : Option (List (Int × Nat × Nat)) :=
  let np := popcnt121 uPos
  let nn := popcnt121 uNeg
  if np + nn > 2 then none
  else if np == 0 && nn == 0 then some []
  else if np == 1 && nn == 0 then some [(1, uPos, 0)]
  else if np == 0 && nn == 1 then some [(-1, uNeg, 0)]
  else if np == 1 && nn == 1 then some [(1, uPos, 0), (-1, uNeg, 0)]
  else if np == 2 && nn == 0 then
    let b1 := Nat.shiftLeft 1 (ctz121 uPos)
    some [(1, b1, 0), (1, maskSub uPos b1, 0)]
  else
    let b1 := Nat.shiftLeft 1 (ctz121 uNeg)
    some [(-1, b1, 0), (-1, maskSub uNeg b1, 0)]

/-- Apply a single equation `∑_{defPos} w - ∑_{defNeg} w ∈ S` (with `defPos, defNeg ⊆ rem` disjoint)
to `(rem, mergedM, classes)`. Returns `some (rem', mergedM', classes')` if it kills a class or merges 2 classes,
`none` if no unimodular 1- or 2-term reduction applies. -/
def applyEq (rem mergedM : Nat) (classes : List (Nat × Nat)) (defPos defNeg : Nat) :
    Option (Nat × Nat × List (Nat × Nat)) :=
  let uPos := maskSub defPos mergedM
  let uNeg := maskSub defNeg mergedM
  match extractUnmerged uPos uNeg with
  | none => none
  | some uTerms =>
    match splitHitClasses defPos defNeg classes with
    | (hit, rest) =>
      match hit ++ uTerms with
      | [(c, pC, nC)] =>
        if c == 1 || c == -1 then
          let killM := Nat.lor pC nC
          some (maskSub rem killM, maskSub mergedM killM, rest)
        else none
      | [(c1, p1, n1), (c2, p2, n2)] =>
        if (c1 == 1 || c1 == -1) && (c2 == 1 || c2 == -1) then
          let merged := mergeTwoClasses c1 p1 n1 c2 p2 n2
          some (rem, Nat.lor mergedM (Nat.lor uPos uNeg), merged :: rest)
        else none
      | _ => none

/-- Kill the class containing bit `x` (if `testBit rem x = true`). -/
def killBitClass (rem mergedM : Nat) (classes : List (Nat × Nat)) (x : Nat) :
    Nat × Nat × List (Nat × Nat) :=
  let bx := Nat.shiftLeft 1 x
  if Nat.land rem bx == 0 then (rem, mergedM, classes)
  else
    match applyEq rem mergedM classes bx 0 with
    | some st => st
    | none => (rem, mergedM, classes)

/-- Kill all classes intersecting mask `killBits` (e.g. `Pr | (Pr + hs)`). -/
def killMaskClasses (rem mergedM : Nat) (classes : List (Nat × Nat)) :
    List Nat → Nat × Nat × List (Nat × Nat)
  | [] => (rem, mergedM, classes)
  | x :: xs =>
    match killBitClass rem mergedM classes x with
    | (r1, m1, c1) => killMaskClasses r1 m1 c1 xs

/-! ## Section 2: `symK` Symmetry Cleanup, Domino Cascade & Box-Valid `hr` Ops -/

/-- Reverse the low 128 bits of `m` in O(1) depth (7 bitwise stages). -/
def revStep (s mask m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m mask) s) (Nat.land (Nat.shiftRight m s) mask)

def rev128 (m : Nat) : Nat :=
  let m1 := revStep 1 0x55555555555555555555555555555555 m
  let m2 := revStep 2 0x33333333333333333333333333333333 m1
  let m3 := revStep 4 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f m2
  let m4 := revStep 8 0x00ff00ff00ff00ff00ff00ff00ff00ff m3
  let m5 := revStep 16 0x0000ffff0000ffff0000ffff0000ffff m4
  let m6 := revStep 32 0x00000000ffffffff00000000ffffffff m5
  revStep 64 0x0000000000000000ffffffffffffffff m6

/-- Mirror bit `x ≤ 120` of `m` to `sumM - x` (restricted to `0..120`) in O(1) depth. -/
def mirrorSumMask (sumM m : Nat) : Nat :=
  let r := rev128 (Nat.land m maskAll)
  if sumM >= 127 then Nat.land (Nat.shiftLeft r (sumM - 127)) maskAll
  else Nat.land (Nat.shiftRight r (127 - sumM)) maskAll

/-- Enforce `p0 + j ∈ P ↔ p1 - j ∈ P` for `j = 1 .. symK - 1` on `(Pr, Pc)` in O(1) depth. -/
def syncSymK (p0 p1 symK Pr Pc : Nat) : Nat × Nat :=
  if symK <= 1 || p1 <= p0 + 2 then (Pr, Pc)
  else
    let maxJ := min (symK - 1) ((p1 - p0 - 1) / 2)
    let span := Nat.lor (rangeMask (p0 + 1) (p0 + maxJ)) (rangeMask (p1 - maxJ) (p1 - 1))
    let Pr' := Nat.lor Pr (mirrorSumMask (p0 + p1) (Nat.land Pr span))
    let Pc' := maskSub Pc (mirrorSumMask (p0 + p1) (maskSub span Pc))
    (Pr', Pc')

/-- Clean `(Pr, Pc, rem, mergedM, classes)` by `symK` symmetry + `P ∩ (P + s) = ∅` + `P ∩ A ≠ ∅`.
Returns `none` if box is dead (empty). -/
def cleanBox (hs : Int) (p0 p1 symK : Nat) :
    Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) →
    Option (Nat × Nat × Nat × Nat × List (Nat × Nat))
  | 0, Pr, Pc, rem, mergedM, classes => some (Pr, Pc, rem, mergedM, classes)
  | fuel + 1, Pr, Pc, rem, mergedM, classes =>
    match syncSymK p0 p1 symK Pr Pc with
    | (Pr1, Pc1) =>
      let forbP := Nat.lor (shiftMask Pr1 hs) (shiftMask Pr1 (-hs))
      if Nat.land Pr1 forbP != 0 then none
      else
        let Pc2 := maskSub Pc1 forbP
        if maskSub Pr1 Pc2 != 0 || Nat.land Pc2 maskA == 0 then none
        else
          let hitRem := Nat.land rem (Nat.lor Pr1 (shiftMask Pr1 hs))
          match (if hitRem == 0 then (rem, mergedM, classes)
                 else killMaskClasses rem mergedM classes (bitsOfFast hitRem)) with
          | (rem1, m1, c1) =>
            if Pr1 == Pr && Pc2 == Pc then some (Pr1, Pc2, rem1, m1, c1)
            else cleanBox hs p0 p1 symK fuel Pr1 Pc2 rem1 m1 c1

/-- Apply symmetric-initial equations `w(lo + j) = w(hi - j)` for `j = 0 .. symK - 1` via depth-7 binary tree
(keeps kernel recursion depth O(log 121) instead of O(30)!). -/
def applySymInitTree (lo hi initMask : Nat) :
    Nat → Nat → Bool → Nat → Nat → List (Nat × Nat) → Bool × Nat × Nat × List (Nat × Nat)
  | 0, x, ch, rem, mergedM, classes =>
    if rem == 0 then (true, 0, 0, [])
    else if x > 120 || !testBit initMask x then (ch, rem, mergedM, classes)
    else
      let y := lo + hi - x
      let pBit := if testBit rem x then Nat.shiftLeft 1 x else 0
      let nBit := if testBit rem y then Nat.shiftLeft 1 y else 0
      if pBit == 0 && nBit == 0 then (ch, rem, mergedM, classes)
      else
        match applyEq rem mergedM classes pBit nBit with
        | some (r1, m1, c1) => (true, r1, m1, c1)
        | none => (ch, rem, mergedM, classes)
  | d + 1, base, ch, rem, mergedM, classes =>
    if rem == 0 then (true, 0, 0, [])
    else if base > 120 then (ch, rem, mergedM, classes)
    else
      let half := Nat.shiftLeft 1 d
      let hiR := min 120 (base + Nat.shiftLeft 1 (d + 1) - 1)
      if Nat.land initMask (rangeMask base hiR) == 0 then (ch, rem, mergedM, classes)
      else
        match applySymInitTree lo hi initMask d base ch rem mergedM classes with
        | (ch1, r1, m1, c1) =>
          if r1 == 0 then (true, 0, 0, [])
          else applySymInitTree lo hi initMask d (base + half) ch1 r1 m1 c1

def applySymInit (lo hi symK rem mergedM : Nat) (classes : List (Nat × Nat)) :
    Bool × Nat × Nat × List (Nat × Nat) :=
  if rem == 0 || symK == 0 || hi <= lo then (false, rem, mergedM, classes)
  else
    let maxJ := min (symK - 1) ((hi - lo - 1) / 2)
    let span := Nat.lor (rangeMask lo (lo + maxJ)) (rangeMask (hi - maxJ) hi)
    applySymInitTree lo hi (Nat.land rem span) 7 0 false rem mergedM classes

/-- Apply first-asymmetry step at `j = symK`:
if `dir = false` (`p0+symK ∈ P, p1-symK ∉ P`): `w(lo+symK) - w(hi-symK) - w(lo) ∈ S`;
if `dir = true` (`p1-symK ∈ P, p0+symK ∉ P`): `w(lo+symK) - w(hi-symK) + w(lo) ∈ S`. -/
def applyAsymStep (lo hi symK : Nat) (dir : Bool)
    (rem mergedM : Nat) (classes : List (Nat × Nat)) :
    Bool × Nat × Nat × List (Nat × Nat) :=
  let xa := lo + symK
  let xb := if symK <= hi then hi - symK else 121
  let inA := xa <= 120 && testBit rem xa
  let inB := xb <= 120 && testBit rem xb
  let bLo := Nat.shiftLeft 1 lo
  if !dir then
    -- w(xa) - w(xb) - w(lo) ∈ S; xa = lo + symK > lo since symK ≥ 1
    if inB && xb == lo then (false, rem, mergedM, classes)
    else if inA && inB && xa == xb then
      match applyEq rem mergedM classes 0 bLo with
      | some (r1, m1, c1) => (true, r1, m1, c1)
      | none => (false, rem, mergedM, classes)
    else
      let dPos := if inA then Nat.shiftLeft 1 xa else 0
      let dNeg := Nat.lor (if inB then Nat.shiftLeft 1 xb else 0) bLo
      match applyEq rem mergedM classes dPos dNeg with
      | some (r1, m1, c1) => (true, r1, m1, c1)
      | none => (false, rem, mergedM, classes)
  else
    -- w(xa) - w(xb) + w(lo) ∈ S
    if inB && xb == lo then
      -- -w(lo) + w(lo) cancels -> w(xa) ∈ S!
      if inA then
        match applyEq rem mergedM classes (Nat.shiftLeft 1 xa) 0 with
        | some (r1, m1, c1) => (true, r1, m1, c1)
        | none => (false, rem, mergedM, classes)
      else (false, rem, mergedM, classes)
    else if inA && inB && xa == xb then
      match applyEq rem mergedM classes bLo 0 with
      | some (r1, m1, c1) => (true, r1, m1, c1)
      | none => (false, rem, mergedM, classes)
    else
      let dPos := Nat.lor (if inA then Nat.shiftLeft 1 xa else 0) bLo
      let dNeg := if inB then Nat.shiftLeft 1 xb else 0
      match applyEq rem mergedM classes dPos dNeg with
      | some (r1, m1, c1) => (true, r1, m1, c1)
      | none => (false, rem, mergedM, classes)

/-- Pure outside-in mirror peel (valid for all `P` with `min=p0, max=p1`). -/
def peelOutside (mSum : Int) : Nat → Nat → Nat
  | 0, rem => rem
  | fuel + 1, rem =>
    if rem == 0 then 0
    else
      let lo := ctz121 rem
      let hi := msb121 rem
      if mSum - (lo : Int) > (hi : Int) then peelOutside mSum fuel (maskSub rem (Nat.shiftLeft 1 lo))
      else if mSum - (hi : Int) < (lo : Int) then peelOutside mSum fuel (maskSub rem (Nat.shiftLeft 1 hi))
      else rem

/-- One step of `dominoCascade`, returning `(keepGoing, rem', mergedM', classes')`. -/
def dominoStep (mSum : Int) (symK : Nat) (dir : Bool)
    (rem mergedM : Nat) (classes : List (Nat × Nat)) :
    Bool × Nat × Nat × List (Nat × Nat) :=
  if rem == 0 then (false, 0, 0, [])
  else
    let lo := ctz121 rem
    let hi := msb121 rem
    if mSum - (lo : Int) > (hi : Int) then
      match killBitClass rem mergedM classes lo with
      | (r1, m1, c1) => (true, r1, m1, c1)
    else if mSum - (hi : Int) < (lo : Int) then
      match killBitClass rem mergedM classes hi with
      | (r1, m1, c1) => (true, r1, m1, c1)
    else
      match applySymInit lo hi symK rem mergedM classes with
      | (ch1, r1, m1, c1) =>
        if r1 == 0 then (false, 0, 0, [])
        else if r1 != rem then (true, r1, m1, c1)
        else
          match applyAsymStep lo hi symK dir r1 m1 c1 with
          | (ch2, r2, m2, c2) =>
            if ch1 || ch2 then (true, r2, m2, c2)
            else (false, r2, m2, c2)

/-- Depth-`d` binary-tree repeater for `dominoStep` (runs up to `2^d` steps with stack depth `d`). -/
def dominoCascadeTree (mSum : Int) (symK : Nat) (dir : Bool) :
    Nat → Nat → Nat → List (Nat × Nat) → Bool × Nat × Nat × List (Nat × Nat)
  | 0, rem, mergedM, classes => dominoStep mSum symK dir rem mergedM classes
  | d + 1, rem, mergedM, classes =>
    match dominoCascadeTree mSum symK dir d rem mergedM classes with
    | (false, r1, m1, c1) => (false, r1, m1, c1)
    | (true, r1, m1, c1) => dominoCascadeTree mSum symK dir d r1 m1 c1

/-- Domino cascade on `(rem, mergedM, classes)` using outside-in + `symK` initial + first-asym step. -/
def dominoCascade (mSum : Int) (symK : Nat) (dir : Bool)
    (_fuel rem mergedM : Nat) (classes : List (Nat × Nat)) : Nat × Nat × List (Nat × Nat) :=
  match dominoCascadeTree mSum symK dir 6 rem mergedM classes with
  | (_, r, m, c) => (r, m, c)

/-- Apply one box-valid row `hr` (checks `unc == 0`!) to `(rem, mergedM, classes)`. -/
def stepBoxHr (hs : Int) (Pr Pc rem mergedM : Nat) (classes : List (Nat × Nat)) (hr : Int) :
    Option (Nat × Nat × List (Nat × Nat)) :=
  let posMax := Nat.land (shiftMask Pc hr) rem
  let negMax := Nat.land (shiftMask Pc (hs - hr)) rem
  let posMin := Nat.land (shiftMask Pr hr) rem
  let negMin := Nat.land (shiftMask Pr (hs - hr)) rem
  let unc := maskSub (Nat.lor (maskSub posMax posMin) (maskSub negMax negMin)) (Nat.land posMin negMin)
  if unc != 0 then none
  else
    let defPos := maskSub posMin negMax
    let defNeg := maskSub negMin posMax
    applyEq rem mergedM classes defPos defNeg

/-- One step of `runHrStream`, returning `some (keepGoing, w', r', m', c')`. -/
def runHrStep (hs mSum : Int) (symK : Nat) (dir : Bool) (Pr Pc : Nat)
    (w rem mergedM : Nat) (classes : List (Nat × Nat)) :
    Option (Bool × Nat × Nat × Nat × List (Nat × Nat)) :=
  match dominoCascade mSum symK dir 40 rem mergedM classes with
  | (r0, m0, c0) =>
    if w == 0 || r0 == 0 then some (false, 0, r0, m0, c0)
    else
      let tok := Nat.land w 255
      let hr : Int := (tok : Int) - 121
      match stepBoxHr hs Pr Pc r0 m0 c0 hr with
      | none => none
      | some (r1, m1, c1) => some (true, Nat.shiftRight w 8, r1, m1, c1)

/-- Depth-`d` binary-tree repeater for `runHrStep` (runs up to `2^d` ops with stack depth `d`). -/
def runHrStreamTree (hs mSum : Int) (symK : Nat) (dir : Bool) (Pr Pc : Nat) :
    Nat → Nat → Nat → Nat → List (Nat × Nat) → Option (Bool × Nat × Nat × Nat × List (Nat × Nat))
  | 0, w, rem, mergedM, classes => runHrStep hs mSum symK dir Pr Pc w rem mergedM classes
  | d + 1, w, rem, mergedM, classes =>
    match runHrStreamTree hs mSum symK dir Pr Pc d w rem mergedM classes with
    | none => none
    | some (false, w1, r1, m1, c1) => some (false, w1, r1, m1, c1)
    | some (true, w1, r1, m1, c1) => runHrStreamTree hs mSum symK dir Pr Pc d w1 r1 m1 c1

/-- Run packed 8-bit `hr` op stream `w` (`tok = w & 255`, `hr = (tok : Int) - 121`, stops at `w == 0`),
running `dominoCascade` before and after each step. -/
def runHrStream (hs mSum : Int) (symK : Nat) (dir : Bool) (Pr Pc : Nat)
    (_fuel w rem mergedM : Nat) (classes : List (Nat × Nat)) : Option (Nat × Nat × List (Nat × Nat)) :=
  match runHrStreamTree hs mSum symK dir Pr Pc 5 w rem mergedM classes with
  | some (false, _, r, m, c) => some (r, m, c)
  | _ => none

/-! ## Section 3: Box-K1 Single-Class Kernel Check -/

/-- Check that `v = 1_{posM} - 1_{negM}` satisfies `H v = 0` for ALL `P ∈ [Pr, Pc]` on row `hr`. -/
def checkBoxK1Row (hs : Int) (Pr posM negM supp undec : Nat) (hr : Int) : Bool :=
  let uOk :=
    if undec == 0 then true
    else
      let hitU := Nat.land undec (Nat.lor (shiftMask supp (-hr)) (shiftMask supp (hr - hs)))
      if hitU == 0 then true
      else
        (bitsOfFast hitU).all fun (p : Nat) =>
          let x1 : Int := (p : Int) + hr
          let x2 : Int := (p : Int) + hs - hr
          let v1 : Int :=
            if x1 >= 0 && x1 <= 120 then
              if testBit posM x1.toNat then 1 else if testBit negM x1.toNat then -1 else 0
            else 0
          let v2 : Int :=
            if x2 >= 0 && x2 <= 120 then
              if testBit posM x2.toNat then 1 else if testBit negM x2.toNat then -1 else 0
            else 0
          v1 == v2
  uOk &&
    (popcnt121 (Nat.land (shiftMask Pr hr) posM) : Int) +
    (popcnt121 (Nat.land (shiftMask Pr (hs - hr)) negM) : Int) ==
    (popcnt121 (Nat.land (shiftMask Pr hr) negM) : Int) +
    (popcnt121 (Nat.land (shiftMask Pr (hs - hr)) posM) : Int)

/-- Depth-`d` binary divide-and-conquer check of `f` on `[lo, lo + cnt)` (max recursion depth = `d`). -/
def allIntRangeTree (f : Int → Bool) : Nat → Int → Nat → Bool
  | 0, lo, cnt => if cnt == 0 then true else f lo
  | d + 1, lo, cnt =>
    if cnt == 0 then true
    else
      let half := Nat.shiftLeft 1 d
      if cnt <= half then allIntRangeTree f d lo cnt
      else allIntRangeTree f d lo half && allIntRangeTree f d (lo + (half : Int)) (cnt - half)

def checkBoxK1Loop (hs : Int) (Pr posM negM supp undec : Nat) (hr : Int) (cnt : Nat) : Bool :=
  allIntRangeTree (checkBoxK1Row hs Pr posM negM supp undec) 8 hr cnt

/-- Check single active class `(posM, negM)` covers `rem` and satisfies `H v = 0` for all `P ∈ [Pr, Pc]`. -/
def checkBoxK1 (hs : Int) (_p0 _p1 Pr Pc rem mergedM : Nat) (classes : List (Nat × Nat)) : Bool :=
  if rem == 0 then false
  else
    let pairOpt : Option (Nat × Nat) :=
      match classes with
      | [(pC, nC)] => if Nat.lor pC nC == rem then some (pC, nC) else none
      | [] => if mergedM == 0 && Nat.land rem (rem - 1) == 0 then some (rem, 0) else none
      | _ => none
    match pairOpt with
    | none => false
    | some (posM, negM) =>
      let supp := Nat.lor posM negM
      if Nat.land supp (Nat.lor Pc (shiftMask Pc hs)) != 0 then false
      else
        checkBoxK1Loop hs Pr posM negM supp (maskSub Pc Pr) (-120) 241

/-! ## Section 4: Exact-Leaf & Forward Certificate Checkers -/

/-- Evaluate dual linear combination `∑_{(hr, c) ∈ cs} c * H_{hr}(hx)` on half-coordinate `hx`. -/
def evalDualAux (hs : Int) (pMask : Nat) (hx : Nat) : List (Int × Int) → Int → Int
  | [], acc => acc
  | (hr, c) :: rest, acc =>
    let p1 : Int := (hx : Int) - hr
    let c1 : Int := if p1 >= 0 && p1 <= 120 && testBit pMask p1.toNat then 1 else 0
    let p2 : Int := hr + (hx : Int) - hs
    let c2 : Int := if p2 >= 0 && p2 <= 120 && testBit pMask p2.toNat then 1 else 0
    evalDualAux hs pMask hx rest (acc + c * (c1 - c2))

def evalDual (hs : Int) (pMask : Nat) (cs : List (Int × Int)) (hx : Nat) : Int :=
  evalDualAux hs pMask hx cs 0

/-- Evaluate dual combination on a signed class `(pC, nC)` (sum of `sgn(x) * evalDual x`). -/
def evalDualClass (hs : Int) (pMask : Nat) (cs : List (Int × Int)) (pC nC : Nat) : Int :=
  (bitsOfFast pC).foldl (fun acc x => acc + evalDual hs pMask cs x) 0 -
  (bitsOfFast nC).foldl (fun acc x => acc + evalDual hs pMask cs x) 0

/-- Expand `rem` + `classes` into a complete list of signed classes (including unmerged singletons). -/
def allActiveClasses (rem mergedM : Nat) (classes : List (Nat × Nat)) : List (Nat × Nat) :=
  classes ++ (bitsOfFast (maskSub rem mergedM)).map (fun x => (Nat.shiftLeft 1 x, 0))

/-- Check triangular elimination of dependent classes `depCls` down to `[]`:
each step `(pivBit, cs)` gives `evalDualClass` = `0` on all remaining dependent classes except the
class containing `pivBit`, where it is nonzero (`unitOnly = false`, for `recover`) or `±1`
(`unitOnly = true`, for `saturate`). Free classes (whose reps are in `freeBits`) are already
`0` (for `recover`) or `∈ ℤ` (for `saturate`), so their integer coefficients drop out modulo `S`! -/
def checkElimSteps (hs : Int) (pMask : Nat) (unitOnly : Bool) :
    List (Nat × Nat) → List (Nat × List (Int × Int)) → Bool
  | [], [] => true
  | cls, (pivBit, cs) :: rest =>
    let hasBit := fun (p : Nat × Nat) => testBit (Nat.lor p.1 p.2) pivBit
    match cls.find? hasBit with
    | none => false
    | some (pPiv, nPiv) =>
      let cPiv := evalDualClass hs pMask cs pPiv nPiv
      let pivOk := if unitOnly then (cPiv == 1 || cPiv == -1) else (cPiv != 0)
      if !pivOk then false
      else
        let others := cls.filter (fun p => !hasBit p)
        others.all (fun (pC, nC) => evalDualClass hs pMask cs pC nC == 0) &&
        checkElimSteps hs pMask unitOnly others rest
  | _, _ => false

/-- Partition `cls` into dependent classes not hit by `freeBits`, checking every `f ∈ freeBits`
lies in `eMask` (`≤ 120`) and hits some class in `cls`. -/
def filterDepClasses (cls : List (Nat × Nat)) (freeBits : List Nat) : List (Nat × Nat) :=
  let fm := listToMask freeBits
  cls.filter (fun (pC, nC) => Nat.land (Nat.lor pC nC) fm == 0)

/-- Check integer vector `v : List (Nat × Int)` (sparse `(hx, val)`) is supported in `E` and satisfies `H v = 0`
(or `H v ≡ 0 (mod p)` if `modP > 0`). -/
def evalVec (v : List (Nat × Int)) (x : Int) : Int :=
  if x < 0 || x > 120 then 0
  else
    match v.find? (fun p => p.1 == x.toNat) with
    | none => 0
    | some (_, val) => val

def checkVecRowFast (hs : Int) (pMask : Nat) (v : List (Nat × Int)) (modP : Int) (hr : Int) : Bool :=
  let s := v.foldl (fun acc (hx, val) =>
    let p1 : Int := (hx : Int) - hr
    let a1 : Int := if p1 >= 0 && p1 <= 120 && testBit pMask p1.toNat then val else 0
    let p2 : Int := hr + (hx : Int) - hs
    let a2 : Int := if p2 >= 0 && p2 <= 120 && testBit pMask p2.toNat then val else 0
    acc + a1 - a2) 0
  if modP == 0 then s == 0 else s % modP == 0

def checkVecRange (hs : Int) (pMask : Nat) (v : List (Nat × Int)) (modP : Int) (hr : Int) (cnt : Nat) : Bool :=
  allIntRangeTree (checkVecRowFast hs pMask v modP) 8 hr cnt

def vecBounds (v : List (Nat × Int)) : Nat × Nat :=
  v.foldl (fun (lo, hi) (x, _) => (min lo x, max hi x)) (120, 0)

def isSortedKeys : List (Nat × Int) → Bool
  | [] => true
  | [_] => true
  | (a, _) :: (b, v) :: rest => a < b && isSortedKeys ((b, v) :: rest)

def checkVecKer (hs : Int) (pMask : Nat) (v : List (Nat × Int)) (modP : Int) : Bool :=
  let eMask := maskSub maskUA (Nat.lor pMask (shiftMask pMask hs))
  isSortedKeys v &&
  v.all (fun (x, _) => x <= 120 && testBit eMask x) &&
  if v.isEmpty || pMask == 0 then true
  else
    let (vLo, vHi) := vecBounds v
    let p0 := ctz121 pMask
    let p1 := msb121 pMask
    let hrLo : Int := (vLo : Int) - (p1 : Int)
    let hrHi : Int := (vHi : Int) - (p0 : Int)
    let cnt := (hrHi - hrLo + 1).toNat
    checkVecRange hs pMask v modP hrLo cnt

/-- Check `vecs` are linearly independent (over `R` if `modP = 0`, over `F_{modP}` if `modP > 0`)
via upper-triangular submatrix on `pivCoords`! -/
def checkLinIndep (modP : Int) : List Nat → List (List (Nat × Int)) → Bool
  | [], [] => true
  | g :: gs, v :: vs =>
    let dg := evalVec v (g : Int)
    let diagOk := if modP == 0 then dg != 0 else dg % modP != 0
    let belowZero := vs.all fun v' =>
      let val := evalVec v' (g : Int)
      if modP == 0 then val == 0 else val % modP == 0
    diagOk && belowZero && checkLinIndep modP gs vs
  | _, _ => false

/-- Check LP dual certificate proving `(P, s) ∉ loss`:
`vStarMask` is a binary valid vector (`⊆ E`, `H vStar = 0`), `D ≥ 1`, `lam` is sparse `(hr, c)`:
for every active class `(pC, nC)` in `cls`:
- if `pC != 0 && nC != 0`: mixed class (`t = 0`, contributes `0`)
- if `nC == 0`: `red = D * popcnt(pC & maskB) - evalDualClass(lam, pC, 0)`, contributes `max(red, 0)`
- if `pC == 0`: `red = -D * popcnt(nC & maskB) - evalDualClass(lam, 0, nC)`, contributes `max(-red, 0)`
Check `sum <= D * popcnt(vStarMask & maskB)`! -/
def lpDualContrib (hs : Int) (pMask : Nat) (D : Int) (lam : List (Int × Int)) :
    List (Nat × Nat) → Int
  | [] => 0
  | (pC, nC) :: rest =>
    let cur : Int :=
      if pC != 0 && nC != 0 then 0
      else if nC == 0 then
        let red := D * (popcnt121 (Nat.land pC maskB) : Int) - evalDualClass hs pMask lam pC 0
        if red > 0 then red else 0
      else
        let red := -(D * (popcnt121 (Nat.land nC maskB) : Int)) - evalDualClass hs pMask lam 0 nC
        if (-red) > 0 then -red else 0
    cur + lpDualContrib hs pMask D lam rest

def checkBinaryKer (hs : Int) (pMask vMask : Nat) : Bool :=
  let eMask := maskSub maskUA (Nat.lor pMask (shiftMask pMask hs))
  if maskSub vMask eMask != 0 then false
  else
    let pBits := bitsOfFast pMask
    let vBits := bitsOfFast vMask
    vBits.all fun (hx : Nat) =>
      pBits.all fun (hp : Nat) =>
        let hr1 : Int := (hx : Int) - (hp : Int)
        let hr2 : Int := (hp : Int) + hs - (hx : Int)
        (popcnt121 (Nat.land (shiftMask pMask hr1) vMask) ==
         popcnt121 (Nat.land (shiftMask pMask (hs - hr1)) vMask)) &&
        (popcnt121 (Nat.land (shiftMask pMask hr2) vMask) ==
         popcnt121 (Nat.land (shiftMask pMask (hs - hr2)) vMask))

def checkLpDual (hs : Int) (pMask : Nat) (cls : List (Nat × Nat))
    (vStarMask : Nat) (D : Int) (lam : List (Int × Int)) : Bool :=
  D > 0 &&
  checkBinaryKer hs pMask vStarMask &&
  lpDualContrib hs pMask D lam cls <= D * (popcnt121 (Nat.land vStarMask maskB) : Int)

/-! ## Section 5: `LeafCert` & `CertTree` Exclusion Verifier -/

/-- Exact asymmetric leaf certificate (`Pc == Pr`). -/
inductive LeafCert where
  | inExtraK0
  | both
  | inExtraNotLoss (vStarMask : Nat) (D : Int) (lam : List (Int × Int))
  | inLossNotExtra (gBits : List Nat) (elim : List (Nat × List (Int × Int)))
      (pivG : List Nat) (kerVecs : List (List (Nat × Int)))
  | neitherK0 (elim : List (Nat × List (Int × Int)))
  | neither (gBits : List Nat) (elim : List (Nat × List (Int × Int)))
      (pivG : List Nat) (kerVecs : List (List (Nat × Int)))
      (vStarMask : Nat) (D : Int) (lam : List (Int × Int))

/-- Main exclusion tree: `D` (dead/domino), `P` (peeled to 0), `K` (boxK1),
`B` (branch on `b`), `X` (exact leaf). -/
inductive CertTree where
  | D
  | P (w : Nat)
  | K (w : Nat)
  | B (w : Nat) (b : Nat) (l r : CertTree)
  | X (w : Nat) (lc : LeafCert)

def checkLeafCert (hs : Int) (pMask rem mergedM : Nat) (classes : List (Nat × Nat))
    (inExtraK0 inExtra inLoss : Nat → Bool) (lc : LeafCert) : Bool :=
  let cls := allActiveClasses rem mergedM classes
  let eMask := maskSub maskUA (Nat.lor pMask (shiftMask pMask hs))
  match lc with
  | LeafCert.inExtraK0 => inExtraK0 pMask
  | LeafCert.both => inExtra pMask && inLoss pMask
  | LeafCert.inExtraNotLoss vStarMask D lam =>
    inExtra pMask && checkLpDual hs pMask cls vStarMask D lam
  | LeafCert.inLossNotExtra gBits elim pivG kerVecs =>
    inLoss pMask &&
    gBits.all (fun g => g <= 120 && testBit eMask g) &&
    gBits.length == pivG.length &&
    checkElimSteps hs pMask true (filterDepClasses cls gBits) elim &&
    kerVecs.all (fun v => checkVecKer hs pMask v 0) &&
    checkLinIndep 0 pivG kerVecs
  | LeafCert.neitherK0 elim =>
    checkElimSteps hs pMask true cls elim
  | LeafCert.neither gBits elim pivG kerVecs vStarMask D lam =>
    gBits.all (fun g => g <= 120 && testBit eMask g) &&
    gBits.length == pivG.length &&
    checkElimSteps hs pMask true (filterDepClasses cls gBits) elim &&
    kerVecs.all (fun v => checkVecKer hs pMask v 0) &&
    checkLinIndep 0 pivG kerVecs &&
    checkLpDual hs pMask cls vStarMask D lam

def verifyTree (hs mSum : Int) (p0 p1 symK : Nat) (dir : Bool)
    (inExtraK0 inExtra inLoss : Nat → Bool) :
    Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → CertTree → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, Pr, Pc, rem, mergedM, classes, c =>
    match cleanBox hs p0 p1 symK 16 Pr Pc rem mergedM classes with
    | none =>
      match c with
      | CertTree.D => true
      | _ => false
    | some (Pr1, Pc1, rem1, m1, c1) =>
      match c with
      | CertTree.D =>
        match dominoCascade mSum symK dir 40 rem1 m1 c1 with
        | (r2, _, _) => r2 == 0
      | CertTree.P w =>
        match runHrStream hs mSum symK dir Pr1 Pc1 40 w rem1 m1 c1 with
        | some (0, _, _) => true
        | _ => false
      | CertTree.K w =>
        match runHrStream hs mSum symK dir Pr1 Pc1 40 w rem1 m1 c1 with
        | some (r2, m2, c2) => checkBoxK1 hs p0 p1 Pr1 Pc1 r2 m2 c2
        | none => false
      | CertTree.B w b l r =>
        if b > 120 then false
        else
          match runHrStream hs mSum symK dir Pr1 Pc1 40 w rem1 m1 c1 with
          | none => false
          | some (0, _, _) => true
          | some (r2, m2, c2) =>
            let bb := Nat.shiftLeft 1 b
            verifyTree hs mSum p0 p1 symK dir inExtraK0 inExtra inLoss fuel
              (Nat.lor Pr1 bb) Pc1 r2 m2 c2 l &&
            verifyTree hs mSum p0 p1 symK dir inExtraK0 inExtra inLoss fuel
              Pr1 (maskSub Pc1 bb) r2 m2 c2 r
      | CertTree.X w lc =>
        if maskSub Pc1 Pr1 != 0 then false
        else
          match runHrStream hs mSum symK dir Pr1 Pc1 40 w rem1 m1 c1 with
          | none => false
          | some (r2, m2, c2) =>
            checkLeafCert hs Pr1 r2 m2 c2 inExtraK0 inExtra inLoss lc

/-! ## Section 6: Root Loops over `(p0, p1, k, dir)` for a fixed `hs` -/

def checkKDirList (hs mSum : Int) (p0 p1 Pc0 Pr0 rem0 : Nat)
    (inExtraK0 inExtra inLoss : Nat → Bool) (dir : Bool) :
    List Nat → List CertTree → Option (List CertTree)
  | [], certs => some certs
  | inBit :: xs, certs =>
    let k := if dir then p1 - inBit else inBit - p0
    let outBit := p0 + p1 - inBit
    let Pr1 := Nat.lor Pr0 (Nat.shiftLeft 1 inBit)
    let Pc1 := maskSub Pc0 (Nat.shiftLeft 1 outBit)
    match cleanBox hs p0 p1 k 16 Pr1 Pc1 rem0 0 [] with
    | none => checkKDirList hs mSum p0 p1 Pc0 Pr0 rem0 inExtraK0 inExtra inLoss dir xs certs
    | some (Pr2, Pc2, r2, m2, c2) =>
      match dominoCascade mSum k dir 40 r2 m2 c2 with
      | (r3, m3, c3) =>
        if r3 == 0 then checkKDirList hs mSum p0 p1 Pc0 Pr0 rem0 inExtraK0 inExtra inLoss dir xs certs
        else
          match certs with
          | [] => none
          | t :: rest =>
            if verifyTree hs mSum p0 p1 k dir inExtraK0 inExtra inLoss 26 Pr2 Pc2 r3 m3 c3 t then
              checkKDirList hs mSum p0 p1 Pc0 Pr0 rem0 inExtraK0 inExtra inLoss dir xs rest
            else none

def checkKAll (hs mSum : Int) (p0 p1 Pc0 Pr0 rem0 : Nat)
    (inExtraK0 inExtra inLoss : Nat → Bool) (certs : List CertTree) : Bool :=
  if p1 <= p0 + 2 then certs.isEmpty
  else
    let aBits := bitsOfFast (Nat.land Pc0 (rangeMask (p0 + 1) ((p0 + p1 - 1) / 2)))
    let bBits := bitsOfFast (Nat.land Pc0 (rangeMask ((p0 + p1) / 2 + 1) (p1 - 1)))
    match checkKDirList hs mSum p0 p1 Pc0 Pr0 rem0 inExtraK0 inExtra inLoss false aBits certs with
    | none => false
    | some cs1 =>
      match checkKDirList hs mSum p0 p1 Pc0 Pr0 rem0 inExtraK0 inExtra inLoss true bBits cs1 with
      | some [] => true
      | _ => false

def checkHp0Cert (hs : Int) (gxMask : Nat) (hp0 : Nat)
    (inExtraK0 inExtra inLoss : Nat → Bool) :
    List Nat → List (List CertTree) → Bool
  | [], _ => true
  | hp1 :: rest, pCerts =>
    if (hp0 : Int) + hs == (hp1 : Int) || (hp1 : Int) + hs == (hp0 : Int) then
      checkHp0Cert hs gxMask hp0 inExtraK0 inExtra inLoss rest pCerts
    else
      let Pc0 := Nat.land gxMask (rangeMask hp0 hp1)
      if Nat.land Pc0 maskA == 0 then
        checkHp0Cert hs gxMask hp0 inExtraK0 inExtra inLoss rest pCerts
      else
        let Pr0 := Nat.lor (Nat.shiftLeft 1 hp0) (Nat.shiftLeft 1 hp1)
        let remInit := maskSub maskUA (Nat.lor Pr0 (shiftMask Pr0 hs))
        let mSum : Int := (hp0 : Int) + (hp1 : Int) + hs
        let rem0 := peelOutside mSum 40 remInit
        if rem0 == 0 then
          checkHp0Cert hs gxMask hp0 inExtraK0 inExtra inLoss rest pCerts
        else
          match pCerts with
          | [] => false
          | kc :: pRest =>
            checkKAll hs mSum hp0 hp1 Pc0 Pr0 rem0 inExtraK0 inExtra inLoss kc &&
            checkHp0Cert hs gxMask hp0 inExtraK0 inExtra inLoss rest pRest

def checkForSCertLoop (hs : Int) (gxMask : Nat)
    (inExtraK0 inExtra inLoss : Nat → Bool) :
    List Nat → List (List (List CertTree)) → Bool
  | [], _ => true
  | hp0 :: rest, sCerts =>
    match sCerts with
    | [] => false
    | c0 :: cRest =>
      checkHp0Cert hs gxMask hp0 inExtraK0 inExtra inLoss rest c0 &&
      checkForSCertLoop hs gxMask inExtraK0 inExtra inLoss rest cRest

def checkForSCert (hs : Int) (inExtraK0 inExtra inLoss : Nat → Bool)
    (sCerts : List (List (List CertTree))) : Bool :=
  let gxMask := Nat.land maskU (shiftMask maskUA (-hs))
  if Nat.land gxMask maskA == 0 then true
  else checkForSCertLoop hs gxMask inExtraK0 inExtra inLoss (bitsOfFast gxMask) sCerts

theorem checkForSCertLoop_cons {hs : Int} {gxMask hp0 : Nat} {inExtraK0 inExtra inLoss : Nat → Bool}
    {rest : List Nat} {c0 : List (List CertTree)} {cRest : List (List (List CertTree))}
    (h1 : checkHp0Cert hs gxMask hp0 inExtraK0 inExtra inLoss rest c0 = true)
    (h2 : checkForSCertLoop hs gxMask inExtraK0 inExtra inLoss rest cRest = true) :
    checkForSCertLoop hs gxMask inExtraK0 inExtra inLoss (hp0 :: rest) (c0 :: cRest) = true := by
  simp [checkForSCertLoop, h1, h2]

theorem checkHp0Cert_cons {hs : Int} {gxMask hp0 hp1 : Nat} {inExtraK0 inExtra inLoss : Nat → Bool}
    {rest : List Nat} {kc : List CertTree} {pRest : List (List CertTree)}
    (hShift : ((hp0 : Int) + hs == (hp1 : Int) || (hp1 : Int) + hs == (hp0 : Int)) = false)
    (hA : (Nat.land (Nat.land gxMask (rangeMask hp0 hp1)) maskA == 0) = false)
    (hRem : (peelOutside ((hp0 : Int) + (hp1 : Int) + hs) 40
      (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 hp0) (Nat.shiftLeft 1 hp1))
        (shiftMask (Nat.lor (Nat.shiftLeft 1 hp0) (Nat.shiftLeft 1 hp1)) hs))) == 0) = false)
    (h1 : checkKAll hs ((hp0 : Int) + (hp1 : Int) + hs) hp0 hp1
      (Nat.land gxMask (rangeMask hp0 hp1))
      (Nat.lor (Nat.shiftLeft 1 hp0) (Nat.shiftLeft 1 hp1))
      (peelOutside ((hp0 : Int) + (hp1 : Int) + hs) 40
        (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 hp0) (Nat.shiftLeft 1 hp1))
          (shiftMask (Nat.lor (Nat.shiftLeft 1 hp0) (Nat.shiftLeft 1 hp1)) hs))))
      inExtraK0 inExtra inLoss kc = true)
    (h2 : checkHp0Cert hs gxMask hp0 inExtraK0 inExtra inLoss rest pRest = true) :
    checkHp0Cert hs gxMask hp0 inExtraK0 inExtra inLoss (hp1 :: rest) (kc :: pRest) = true := by
  unfold checkHp0Cert
  dsimp only
  simp only [hShift, hA, hRem, h1, h2, Bool.false_eq_true, Bool.and_self, ↓reduceIte]

theorem checkHp0Cert_skip_shift {hs : Int} {gxMask hp0 hp1 : Nat} {inExtraK0 inExtra inLoss : Nat → Bool}
    {rest : List Nat} {pCerts : List (List CertTree)}
    (hShift : ((hp0 : Int) + hs == (hp1 : Int) || (hp1 : Int) + hs == (hp0 : Int)) = true)
    (h2 : checkHp0Cert hs gxMask hp0 inExtraK0 inExtra inLoss rest pCerts = true) :
    checkHp0Cert hs gxMask hp0 inExtraK0 inExtra inLoss (hp1 :: rest) pCerts = true := by
  unfold checkHp0Cert; simp only [hShift, h2, ↓reduceIte]

theorem checkHp0Cert_skip_A {hs : Int} {gxMask hp0 hp1 : Nat} {inExtraK0 inExtra inLoss : Nat → Bool}
    {rest : List Nat} {pCerts : List (List CertTree)}
    (hShift : ((hp0 : Int) + hs == (hp1 : Int) || (hp1 : Int) + hs == (hp0 : Int)) = false)
    (hA : (Nat.land (Nat.land gxMask (rangeMask hp0 hp1)) maskA == 0) = true)
    (h2 : checkHp0Cert hs gxMask hp0 inExtraK0 inExtra inLoss rest pCerts = true) :
    checkHp0Cert hs gxMask hp0 inExtraK0 inExtra inLoss (hp1 :: rest) pCerts = true := by
  unfold checkHp0Cert; dsimp only; simp only [hShift, hA, h2, Bool.false_eq_true, ↓reduceIte]

theorem checkHp0Cert_skip_rem {hs : Int} {gxMask hp0 hp1 : Nat} {inExtraK0 inExtra inLoss : Nat → Bool}
    {rest : List Nat} {pCerts : List (List CertTree)}
    (hShift : ((hp0 : Int) + hs == (hp1 : Int) || (hp1 : Int) + hs == (hp0 : Int)) = false)
    (hA : (Nat.land (Nat.land gxMask (rangeMask hp0 hp1)) maskA == 0) = false)
    (hRem : (peelOutside ((hp0 : Int) + (hp1 : Int) + hs) 40
      (maskSub maskUA (Nat.lor (Nat.lor (Nat.shiftLeft 1 hp0) (Nat.shiftLeft 1 hp1))
        (shiftMask (Nat.lor (Nat.shiftLeft 1 hp0) (Nat.shiftLeft 1 hp1)) hs))) == 0) = true)
    (h2 : checkHp0Cert hs gxMask hp0 inExtraK0 inExtra inLoss rest pCerts = true) :
    checkHp0Cert hs gxMask hp0 inExtraK0 inExtra inLoss (hp1 :: rest) pCerts = true := by
  unfold checkHp0Cert; dsimp only; simp only [hShift, hA, hRem, h2, Bool.false_eq_true, ↓reduceIte]

theorem checkKDirList_cons_skip_dead {hs mSum : Int} {p0 p1 Pc0 Pr0 rem0 inBit : Nat}
    {inExtraK0 inExtra inLoss : Nat → Bool} {dir : Bool} {xs : List Nat} {certs tail : List CertTree}
    (hClean : cleanBox hs p0 p1 (if dir then p1 - inBit else inBit - p0) 16
      (Nat.lor Pr0 (Nat.shiftLeft 1 inBit)) (maskSub Pc0 (Nat.shiftLeft 1 (p0 + p1 - inBit))) rem0 0 [] = none)
    (hRest : checkKDirList hs mSum p0 p1 Pc0 Pr0 rem0 inExtraK0 inExtra inLoss dir xs certs = some tail) :
    checkKDirList hs mSum p0 p1 Pc0 Pr0 rem0 inExtraK0 inExtra inLoss dir (inBit :: xs) certs = some tail := by
  unfold checkKDirList; dsimp only; rw [hClean]; exact hRest

theorem checkKDirList_cons_skip_dom {hs mSum : Int} {p0 p1 Pc0 Pr0 rem0 inBit Pr2 Pc2 r2 m2 : Nat}
    {inExtraK0 inExtra inLoss : Nat → Bool} {dir : Bool} {c2 : List (Nat × Nat)} {xs : List Nat}
    {certs tail : List CertTree}
    (hClean : cleanBox hs p0 p1 (if dir then p1 - inBit else inBit - p0) 16
      (Nat.lor Pr0 (Nat.shiftLeft 1 inBit)) (maskSub Pc0 (Nat.shiftLeft 1 (p0 + p1 - inBit))) rem0 0 [] =
      some (Pr2, Pc2, r2, m2, c2))
    (hDom : (dominoCascade mSum (if dir then p1 - inBit else inBit - p0) dir 40 r2 m2 c2).1 = 0)
    (hRest : checkKDirList hs mSum p0 p1 Pc0 Pr0 rem0 inExtraK0 inExtra inLoss dir xs certs = some tail) :
    checkKDirList hs mSum p0 p1 Pc0 Pr0 rem0 inExtraK0 inExtra inLoss dir (inBit :: xs) certs = some tail := by
  unfold checkKDirList; dsimp only; rw [hClean]; dsimp only
  simp only [hDom, beq_self_eq_true, ↓reduceIte]; exact hRest

def checkOneKTree (hs mSum : Int) (p0 p1 Pc0 Pr0 rem0 inBit : Nat)
    (inExtraK0 inExtra inLoss : Nat → Bool) (dir : Bool) (t : CertTree) : Bool :=
  let k := if dir then p1 - inBit else inBit - p0
  let outBit := p0 + p1 - inBit
  let Pr1 := Nat.lor Pr0 (Nat.shiftLeft 1 inBit)
  let Pc1 := maskSub Pc0 (Nat.shiftLeft 1 outBit)
  match cleanBox hs p0 p1 k 16 Pr1 Pc1 rem0 0 [] with
  | none => false
  | some (Pr2, Pc2, r2, m2, c2) =>
    match dominoCascade mSum k dir 40 r2 m2 c2 with
    | (r3, m3, c3) =>
      if r3 == 0 then false
      else verifyTree hs mSum p0 p1 k dir inExtraK0 inExtra inLoss 26 Pr2 Pc2 r3 m3 c3 t

theorem checkOneKTree_of_verify {hs mSum : Int} {p0 p1 Pc0 Pr0 rem0 inBit Pr2 Pc2 r2 m2 r3 m3 : Nat}
    {inExtraK0 inExtra inLoss : Nat → Bool} {dir : Bool} {c2 c3 : List (Nat × Nat)} {t : CertTree}
    (hClean : cleanBox hs p0 p1 (if dir then p1 - inBit else inBit - p0) 16
      (Nat.lor Pr0 (Nat.shiftLeft 1 inBit)) (maskSub Pc0 (Nat.shiftLeft 1 (p0 + p1 - inBit))) rem0 0 [] =
      some (Pr2, Pc2, r2, m2, c2))
    (hDom : dominoCascade mSum (if dir then p1 - inBit else inBit - p0) dir 40 r2 m2 c2 = (r3, m3, c3))
    (hr3 : (r3 == 0) = false)
    (hV : verifyTree hs mSum p0 p1 (if dir then p1 - inBit else inBit - p0) dir inExtraK0 inExtra inLoss 26
      Pr2 Pc2 r3 m3 c3 t = true) :
    checkOneKTree hs mSum p0 p1 Pc0 Pr0 rem0 inBit inExtraK0 inExtra inLoss dir t = true := by
  unfold checkOneKTree; dsimp only; rw [hClean]; dsimp only; rw [hDom]; dsimp only
  simp only [hr3, Bool.false_eq_true, ↓reduceIte, hV]

theorem verifyTree_B {hs mSum : Int} {p0 p1 symK fuel Pr Pc rem mergedM w b Pr1 Pc1 rem1 m1 r2 m2 : Nat}
    {dir : Bool} {inExtraK0 inExtra inLoss : Nat → Bool} {classes c1 c2 : List (Nat × Nat)} {l r : CertTree}
    (hb : decide (b ≤ 120) = true)
    (hClean : cleanBox hs p0 p1 symK 16 Pr Pc rem mergedM classes = some (Pr1, Pc1, rem1, m1, c1))
    (hHr : runHrStream hs mSum symK dir Pr1 Pc1 40 w rem1 m1 c1 = some (r2, m2, c2))
    (hL : verifyTree hs mSum p0 p1 symK dir inExtraK0 inExtra inLoss fuel
      (Nat.lor Pr1 (Nat.shiftLeft 1 b)) Pc1 r2 m2 c2 l = true)
    (hR : verifyTree hs mSum p0 p1 symK dir inExtraK0 inExtra inLoss fuel
      Pr1 (maskSub Pc1 (Nat.shiftLeft 1 b)) r2 m2 c2 r = true) :
    verifyTree hs mSum p0 p1 symK dir inExtraK0 inExtra inLoss (fuel + 1)
      Pr Pc rem mergedM classes (CertTree.B w b l r) = true := by
  unfold verifyTree; dsimp only
  rw [hClean]; dsimp only
  have hnot : ¬ (b > 120) := by have := of_decide_eq_true hb; omega
  simp only [hnot, ↓reduceIte, hHr]
  cases r2 with
  | zero => rfl
  | succ _ => simp only [hL, hR, Bool.and_self]

def stepKRoot (hs mSum : Int) (p0 p1 Pc0 Pr0 rem0 inBit : Nat) (dir : Bool) :
    Option (Nat × Nat × Nat × Nat × List (Nat × Nat)) :=
  let k := if dir then p1 - inBit else inBit - p0
  let outBit := p0 + p1 - inBit
  let Pr1 := Nat.lor Pr0 (Nat.shiftLeft 1 inBit)
  let Pc1 := maskSub Pc0 (Nat.shiftLeft 1 outBit)
  match cleanBox hs p0 p1 k 16 Pr1 Pc1 rem0 0 [] with
  | none => none
  | some (Pr2, Pc2, r2, m2, c2) =>
    match dominoCascade mSum k dir 40 r2 m2 c2 with
    | (r3, m3, c3) =>
      if r3 == 0 then none else some (Pr2, Pc2, r3, m3, c3)

theorem checkOneKTree_of_step {hs mSum : Int} {p0 p1 Pc0 Pr0 rem0 inBit : Nat}
    {inExtraK0 inExtra inLoss : Nat → Bool} {dir : Bool} {t : CertTree}
    (Pr2 Pc2 r3 m3 : Nat) (c3 : List (Nat × Nat))
    (hStep : stepKRoot hs mSum p0 p1 Pc0 Pr0 rem0 inBit dir = some (Pr2, Pc2, r3, m3, c3))
    (hV : verifyTree hs mSum p0 p1 (if dir then p1 - inBit else inBit - p0) dir inExtraK0 inExtra inLoss 26
      Pr2 Pc2 r3 m3 c3 t = true) :
    checkOneKTree hs mSum p0 p1 Pc0 Pr0 rem0 inBit inExtraK0 inExtra inLoss dir t = true := by
  unfold stepKRoot at hStep; unfold checkOneKTree; dsimp only at hStep ⊢
  cases hC : cleanBox hs p0 p1 (if dir then p1 - inBit else inBit - p0) 16
      (Nat.lor Pr0 (Nat.shiftLeft 1 inBit)) (maskSub Pc0 (Nat.shiftLeft 1 (p0 + p1 - inBit))) rem0 0 [] with
  | none => rw [hC] at hStep; cases hStep
  | some st =>
    rcases st with ⟨a, b, r2, m2, c2⟩
    rw [hC] at hStep; dsimp only at hStep ⊢
    cases hD : dominoCascade mSum (if dir then p1 - inBit else inBit - p0) dir 40 r2 m2 c2 with
    | mk r3' st3 =>
      rcases st3 with ⟨m3', c3'⟩
      rw [hD] at hStep; dsimp only at hStep ⊢
      cases hr0 : (r3' == 0)
      · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at hStep
        simp only [Bool.false_eq_true, ↓reduceIte]
        injection hStep with hEq
        cases hEq
        exact hV
      · simp only [hr0, ↓reduceIte] at hStep; cases hStep

def stepB (hs mSum : Int) (p0 p1 symK : Nat) (dir : Bool)
    (Pr Pc rem mergedM : Nat) (classes : List (Nat × Nat)) (w : Nat) :
    Option (Nat × Nat × Nat × Nat × List (Nat × Nat)) :=
  match cleanBox hs p0 p1 symK 16 Pr Pc rem mergedM classes with
  | none => none
  | some (Pr1, Pc1, rem1, m1, c1) =>
    match runHrStream hs mSum symK dir Pr1 Pc1 40 w rem1 m1 c1 with
    | none => none
    | some (r2, m2, c2) => some (Pr1, Pc1, r2, m2, c2)

theorem verifyTree_stepB {hs mSum : Int} {p0 p1 symK fuel Pr Pc rem mergedM w b : Nat}
    {dir : Bool} {inExtraK0 inExtra inLoss : Nat → Bool} {classes : List (Nat × Nat)} {l r : CertTree}
    (Pr1 Pc1 r2 m2 : Nat) (c2 : List (Nat × Nat))
    (hb : decide (b ≤ 120) = true)
    (hStep : stepB hs mSum p0 p1 symK dir Pr Pc rem mergedM classes w = some (Pr1, Pc1, r2, m2, c2))
    (hL : verifyTree hs mSum p0 p1 symK dir inExtraK0 inExtra inLoss fuel
      (Nat.lor Pr1 (Nat.shiftLeft 1 b)) Pc1 r2 m2 c2 l = true)
    (hR : verifyTree hs mSum p0 p1 symK dir inExtraK0 inExtra inLoss fuel
      Pr1 (maskSub Pc1 (Nat.shiftLeft 1 b)) r2 m2 c2 r = true) :
    verifyTree hs mSum p0 p1 symK dir inExtraK0 inExtra inLoss (fuel + 1)
      Pr Pc rem mergedM classes (CertTree.B w b l r) = true := by
  unfold stepB at hStep; unfold verifyTree; dsimp only at hStep ⊢
  cases hC : cleanBox hs p0 p1 symK 16 Pr Pc rem mergedM classes with
  | none => rw [hC] at hStep; cases hStep
  | some st =>
    rcases st with ⟨Pr1', Pc1', rem1', m1', c1'⟩
    rw [hC] at hStep; dsimp only at hStep ⊢
    have hnot : ¬ (b > 120) := by have := of_decide_eq_true hb; omega
    simp only [hnot, ↓reduceIte]
    cases hHr : runHrStream hs mSum symK dir Pr1' Pc1' 40 w rem1' m1' c1' with
    | none => rw [hHr] at hStep; cases hStep
    | some st2 =>
      rcases st2 with ⟨r2', m2', c2'⟩
      rw [hHr] at hStep; dsimp only at hStep ⊢
      injection hStep with hEq
      cases hEq
      cases r2 with
      | zero => rfl
      | succ _ => simp only [hL, hR, Bool.and_self]

theorem verifyTree_P {hs mSum : Int} {p0 p1 symK fuel Pr Pc rem mergedM w Pr1 Pc1 rem1 m1 m2 : Nat}
    {dir : Bool} {inExtraK0 inExtra inLoss : Nat → Bool} {classes c1 c2 : List (Nat × Nat)}
    (hClean : cleanBox hs p0 p1 symK 16 Pr Pc rem mergedM classes = some (Pr1, Pc1, rem1, m1, c1))
    (hHr : runHrStream hs mSum symK dir Pr1 Pc1 40 w rem1 m1 c1 = some (0, m2, c2)) :
    verifyTree hs mSum p0 p1 symK dir inExtraK0 inExtra inLoss (fuel + 1)
      Pr Pc rem mergedM classes (CertTree.P w) = true := by
  unfold verifyTree; dsimp only; rw [hClean]; dsimp only; rw [hHr]; rfl

theorem verifyTree_K {hs mSum : Int} {p0 p1 symK fuel Pr Pc rem mergedM w Pr1 Pc1 rem1 m1 r2 m2 : Nat}
    {dir : Bool} {inExtraK0 inExtra inLoss : Nat → Bool} {classes c1 c2 : List (Nat × Nat)}
    (hClean : cleanBox hs p0 p1 symK 16 Pr Pc rem mergedM classes = some (Pr1, Pc1, rem1, m1, c1))
    (hHr : runHrStream hs mSum symK dir Pr1 Pc1 40 w rem1 m1 c1 = some (r2, m2, c2))
    (hK1 : checkBoxK1 hs p0 p1 Pr1 Pc1 r2 m2 c2 = true) :
    verifyTree hs mSum p0 p1 symK dir inExtraK0 inExtra inLoss (fuel + 1)
      Pr Pc rem mergedM classes (CertTree.K w) = true := by
  unfold verifyTree; dsimp only; rw [hClean]; dsimp only; rw [hHr]; exact hK1

theorem verifyTree_X {hs mSum : Int} {p0 p1 symK fuel Pr Pc rem mergedM w Pr1 Pc1 rem1 m1 r2 m2 : Nat}
    {dir : Bool} {inExtraK0 inExtra inLoss : Nat → Bool} {classes c1 c2 : List (Nat × Nat)} {lc : LeafCert}
    (hClean : cleanBox hs p0 p1 symK 16 Pr Pc rem mergedM classes = some (Pr1, Pc1, rem1, m1, c1))
    (hSub : (maskSub Pc1 Pr1 != 0) = false)
    (hHr : runHrStream hs mSum symK dir Pr1 Pc1 40 w rem1 m1 c1 = some (r2, m2, c2))
    (hLeaf : checkLeafCert hs Pr1 r2 m2 c2 inExtraK0 inExtra inLoss lc = true) :
    verifyTree hs mSum p0 p1 symK dir inExtraK0 inExtra inLoss (fuel + 1)
      Pr Pc rem mergedM classes (CertTree.X w lc) = true := by
  unfold verifyTree; dsimp only; rw [hClean]; dsimp only
  simp only [hSub, Bool.false_eq_true, ↓reduceIte, hHr]; exact hLeaf

theorem checkKDirList_cons_tree {hs mSum : Int} {p0 p1 Pc0 Pr0 rem0 inBit : Nat}
    {inExtraK0 inExtra inLoss : Nat → Bool} {dir : Bool} {xs : List Nat}
    {t : CertTree} {rest tail : List CertTree}
    (hTree : checkOneKTree hs mSum p0 p1 Pc0 Pr0 rem0 inBit inExtraK0 inExtra inLoss dir t = true)
    (hRest : checkKDirList hs mSum p0 p1 Pc0 Pr0 rem0 inExtraK0 inExtra inLoss dir xs rest = some tail) :
    checkKDirList hs mSum p0 p1 Pc0 Pr0 rem0 inExtraK0 inExtra inLoss dir (inBit :: xs) (t :: rest) = some tail := by
  unfold checkOneKTree at hTree; dsimp only at hTree
  unfold checkKDirList; dsimp only
  set k := if dir then p1 - inBit else inBit - p0
  cases hC : cleanBox hs p0 p1 k 16
      (Nat.lor Pr0 (Nat.shiftLeft 1 inBit)) (maskSub Pc0 (Nat.shiftLeft 1 (p0 + p1 - inBit))) rem0 0 [] with
  | none => rw [hC] at hTree; cases hTree
  | some st =>
    rcases st with ⟨Pr2, Pc2, r2, m2, c2⟩
    rw [hC] at hTree; dsimp only at hTree ⊢
    cases hD : dominoCascade mSum k dir 40 r2 m2 c2 with
    | mk r3 st3 =>
      rcases st3 with ⟨m3, c3⟩
      rw [hD] at hTree; dsimp only at hTree ⊢
      cases hr0 : (r3 == 0)
      · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at hTree ⊢
        simp only [hTree, ↓reduceIte]; exact hRest
      · simp only [hr0, ↓reduceIte] at hTree; cases hTree

theorem checkKAll_of_dirs {hs mSum : Int} {p0 p1 Pc0 Pr0 rem0 : Nat}
    {inExtraK0 inExtra inLoss : Nat → Bool} {certs cs1 : List CertTree} {aBits bBits : List Nat}
    (hgt : decide (p1 ≤ p0 + 2) = false)
    (haBits : bitsOfFast (Nat.land Pc0 (rangeMask (p0 + 1) ((p0 + p1 - 1) / 2))) = aBits)
    (hbBits : bitsOfFast (Nat.land Pc0 (rangeMask ((p0 + p1) / 2 + 1) (p1 - 1))) = bBits)
    (hA : checkKDirList hs mSum p0 p1 Pc0 Pr0 rem0 inExtraK0 inExtra inLoss false aBits certs = some cs1)
    (hB : checkKDirList hs mSum p0 p1 Pc0 Pr0 rem0 inExtraK0 inExtra inLoss true bBits cs1 = some []) :
    checkKAll hs mSum p0 p1 Pc0 Pr0 rem0 inExtraK0 inExtra inLoss certs = true := by
  have hnot : ¬ (p1 ≤ p0 + 2) := of_decide_eq_false hgt
  unfold checkKAll; dsimp only; simp only [hnot, ↓reduceIte, haBits, hbBits, hA, hB]

/-! ## Section 7: Forward Verifiers (`E_list ⊆ extra` & `L_list ⊆ loss`) -/

/-- Check `(hs, pMask)` represents a valid `(P, s) ∈ T`. -/
def checkInT (hs : Int) (pMask : Nat) : Bool :=
  hs != 0 && hs >= -127 && hs <= 127 && pMask <= maskAll &&
  let gxMask := Nat.land maskU (shiftMask maskUA (-hs))
  maskSub pMask gxMask == 0 &&
  Nat.land pMask maskA != 0 &&
  Nat.land pMask (shiftMask pMask hs) == 0

/-- Forward certificate for `(hs, pMask) ∈ extra`:
1. `checkInT hs pMask`
2. Run initial `w` (optional `hr` ops on `E` via `runHrStream` from `(p0, p1, symK, dir)` or pure `stepBoxHr`!)
   Simpler: run pure `stepBoxHr` ops `w` on exact `Pr = Pc = pMask` (with `peelOutside`!),
   then `checkElimSteps hs pMask false` leaves `freeCls` of size `k` (proving `recover F` for `|F| = k`),
   AND `modP ∈ {2, 3, 5}` + `k + 1` linearly independent `F_{modP}`-kernel vectors! -/
def runExactHrOps (hs : Int) (pMask : Nat) :
    Nat → Nat → Nat → Nat → List (Nat × Nat) → Option (Nat × Nat × List (Nat × Nat))
  | 0, w, rem, mergedM, classes => if w == 0 then some (rem, mergedM, classes) else none
  | fuel + 1, w, rem, mergedM, classes =>
    if w == 0 || rem == 0 then some (rem, mergedM, classes)
    else
      let tok := Nat.land w 255
      let hr : Int := (tok : Int) - 121
      match stepBoxHr hs pMask pMask rem mergedM classes hr with
      | none => none
      | some (r1, m1, c1) => runExactHrOps hs pMask fuel (Nat.shiftRight w 8) r1 m1 c1

structure ExtraCert where
  hs : Int
  pMask : Nat
  hrW : Nat
  fBits : List Nat
  elim : List (Nat × List (Int × Int))
  modP : Int
  pivF : List Nat
  modVecs : List (List (Nat × Int))

def checkExtraCert (ec : ExtraCert) : Bool :=
  checkInT ec.hs ec.pMask &&
  (ec.modP == 2 || ec.modP == 3 || ec.modP == 5) &&
  let p0 := ctz121 ec.pMask
  let p1 := msb121 ec.pMask
  let eMask := maskSub maskUA (Nat.lor ec.pMask (shiftMask ec.pMask ec.hs))
  ec.fBits.all (fun f => f <= 120 && testBit eMask f) &&
  ec.pivF.length == ec.fBits.length + 1 &&
  let rem0 := peelOutside ((p0 : Int) + (p1 : Int) + ec.hs) 40 eMask
  match runExactHrOps ec.hs ec.pMask 48 ec.hrW rem0 0 [] with
  | none => false
  | some (r1, m1, c1) =>
    let cls := allActiveClasses r1 m1 c1
    checkElimSteps ec.hs ec.pMask false (filterDepClasses cls ec.fBits) ec.elim &&
    ec.modVecs.all (fun v => checkVecKer ec.hs ec.pMask v ec.modP) &&
    checkLinIndep ec.modP ec.pivF ec.modVecs

/-- Check valid rational vector `w* = uStar / D` (`0 ≤ uStar(x) ≤ D`, `supp ⊆ E`, `H uStar = 0`). -/
def checkValidRat (hs : Int) (pMask : Nat) (D : Int) (uStar : List (Nat × Int)) : Bool :=
  D > 0 &&
  isSortedKeys uStar &&
  uStar.all (fun (_, val) => 0 <= val && val <= D) &&
  checkVecKer hs pMask uStar 0

/-- Forward certificate for `(hs, pMask) ∈ loss` (`k ∈ {1, 2}`):
1. `checkInT hs pMask`
2. `recover F` via `peelOutside` + `hrW` + `elim` leaving `freeCls` of size `k` (with rep list `fCoords : List Nat`, `fCoords.length == k`)
3. `checkValidRat hs pMask D uStar`
4. `basis : List (Int × List (Nat × Int))` of length `k`: each `(db_i, vb_i)` satisfies `H vb_i = 0`,
   `vb_i(f_i) = db_i > 0`, and `vb_i(f_j) = 0` for `j ≠ i` (so `w ∈ ker(H) → w = ∑ w(f_i) * (vb_i / db_i)`!).
5. For every subset `mask ∈ {0, 1}^k` (checked explicitly for `k = 1` or `k = 2`),
   if the combination `v_mask` has every entry in `{0, 1}`, then `D * B(v_mask) < B(uStar)`! -/
structure LossCert where
  hs : Int
  pMask : Nat
  hrW : Nat
  elim : List (Nat × List (Int × Int))
  fCoords : List Nat
  D : Int
  uStar : List (Nat × Int)
  basis : List (Int × List (Nat × Int))

def vecBScore (v : List (Nat × Int)) : Int :=
  v.foldl (fun acc (x, val) => if testBit maskB x then acc + val else acc) 0

def checkBinaryCombo1 (eBits : List Nat) (D bUStar db1 : Int) (vb1 : List (Nat × Int)) : Bool :=
  0 < bUStar &&
  let isBin := eBits.all fun (x : Nat) =>
    let val := evalVec vb1 (x : Int)
    val == 0 || val == db1
  if !isBin then true
  else
    let bScore := eBits.foldl (fun acc (x : Nat) =>
      if testBit maskB x && evalVec vb1 (x : Int) == db1 then acc + 1 else acc) 0
    D * bScore < bUStar

def checkBinaryCombo2 (eBits : List Nat) (D bUStar db1 db2 : Int)
    (vb1 vb2 : List (Nat × Int)) : Bool :=
  let checkOne (m1 m2 : Int) : Bool :=
    let denom := db1 * db2
    let isBin := eBits.all fun (x : Nat) =>
      let num := m1 * db2 * evalVec vb1 (x : Int) + m2 * db1 * evalVec vb2 (x : Int)
      num == 0 || num == denom
    if !isBin then true
    else
      let bScore := eBits.foldl (fun acc (x : Nat) =>
        let num := m1 * db2 * evalVec vb1 (x : Int) + m2 * db1 * evalVec vb2 (x : Int)
        if testBit maskB x && num == denom then acc + 1 else acc) 0
      D * bScore < bUStar
  checkOne 0 0 && checkOne 1 0 && checkOne 0 1 && checkOne 1 1

def checkLossCert (lc : LossCert) : Bool :=
  checkInT lc.hs lc.pMask &&
  checkValidRat lc.hs lc.pMask lc.D lc.uStar &&
  let p0 := ctz121 lc.pMask
  let p1 := msb121 lc.pMask
  let eMask := maskSub maskUA (Nat.lor lc.pMask (shiftMask lc.pMask lc.hs))
  lc.fCoords.all (fun f => f <= 120 && testBit eMask f) &&
  let rem0 := peelOutside ((p0 : Int) + (p1 : Int) + lc.hs) 40 eMask
  match runExactHrOps lc.hs lc.pMask 48 lc.hrW rem0 0 [] with
  | none => false
  | some (r1, m1, c1) =>
    let cls := allActiveClasses r1 m1 c1
    checkElimSteps lc.hs lc.pMask false (filterDepClasses cls lc.fCoords) lc.elim &&
    let eBits := bitsOfFast eMask
    let bUStar := vecBScore lc.uStar
    match lc.fCoords, lc.basis with
    | [f1], [(db1, vb1)] =>
      db1 > 0 &&
      checkVecKer lc.hs lc.pMask vb1 0 &&
      evalVec vb1 (f1 : Int) == db1 &&
      checkBinaryCombo1 eBits lc.D bUStar db1 vb1
    | [f1, f2], [(db1, vb1), (db2, vb2)] =>
      db1 > 0 && db2 > 0 && f1 != f2 &&
      checkVecKer lc.hs lc.pMask vb1 0 && checkVecKer lc.hs lc.pMask vb2 0 &&
      evalVec vb1 (f1 : Int) == db1 && evalVec vb1 (f2 : Int) == 0 &&
      evalVec vb2 (f1 : Int) == 0 && evalVec vb2 (f2 : Int) == db2 &&
      checkBinaryCombo2 eBits lc.D bUStar db1 db2 vb1 vb2
    | _, _ => false

end Gk04
