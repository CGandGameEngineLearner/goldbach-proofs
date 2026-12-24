import Mathlib.Data.Nat.Basic

/-
SPDX-License-Identifier: Apache-2.0
Port for Lean4 v4.36.0. Changes include module layout, explicit types and replacement proofs.
Copyright 2026 Touko Ursin and upstream contributors.
Source ToukoUrsin/elkies-rank-28 735c85d71cfe76cd33e8e3d6c03b0d310c110da8,
including MichaelStollBayreuth/EllipticCurves and the Bach class group library.
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4.
Project reference lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS without warranties or conditions of any kind.
See the entry file for notices and license.
-/
/-
The integer relations were re-encoded and elimination recalculated for this proof.
Relation sources include Klagsbrun, Sherman and Weigandt and the Elkies rank 28
project by Touko Ursin. No license is claimed for the mathematical pairs.
Full provenance and licensing information appear in the entry file.
-/

namespace Elkies28.Rel

def A4 : Nat := 321084198649208425360531331349416684014883684994863304024
def A6 : Nat := 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472

def colId (p r : Nat) : Nat := Nat.add (Nat.mul p 2097152) r

structure BadSpec where

  ok : Nat → Nat → List Nat → Nat → Bool

  row : Nat → Nat → List Nat → Nat → List Nat

  rat : List (List Nat)

def smallMask : Nat := 0x8028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

def Qbig : Nat := 75480823857048409973398594986541540568221035025405866183705674268457088625746096712022027712003027131402289449595078944716428686648257774651936326894005676415358559489478903809774235619850927145745438439350812859952917977373427810150825087622122094595104311103882425632728489547098960311385376439274317293911387364623757559235114648976830541851317798861004532524024899417150378010013227617257941292822419154292066072061899738529488980574507003373732151880494737924490774988462130

def allLt (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allLt f n

def trialOK (p : Nat) : Bool :=
  Nat.ble 2 p && allLt (fun d => Nat.blt d 2 || (Nat.blt p (Nat.mul d d) || !(Nat.beq (Nat.mod p d) 0))) 46

def smallBit (p : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight smallMask p) 1) 1

def primeOK (p : Nat) : Bool :=
  bif Nat.blt p 2048 then smallBit p else (Nat.blt p 1324801 && Nat.beq (Nat.gcd p Qbig) 1)

def smallMaskOK : Bool := allLt (fun p => !(smallBit p) || trialOK p) 2048

def hasDiv (q : Nat) : Bool :=
  !(allLt (fun d => Nat.blt d 2 || (Nat.ble q d || !(Nat.beq (Nat.mod q d) 0))) 35)

def QbigOK : Bool := allLt (fun q => Nat.blt q 2 || (Nat.beq (Nat.mod Qbig q) 0 || hasDiv q)) 1151

def decFacs : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | fuel + 1, w =>
    bif Nat.beq w 0 then [] else
      (Nat.land w 2097151, Nat.land (Nat.shiftRight w 21) 2097151, Nat.land (Nat.shiftRight w 42) 63) ::
        decFacs fuel (Nat.shiftRight w 48)

def decBad (w : Nat) : List Nat :=
  [Nat.land w 255, Nat.land (Nat.shiftRight w 8) 255, Nat.land (Nat.shiftRight w 16) 255,
   Nat.land (Nat.shiftRight w 24) 255, Nat.land (Nat.shiftRight w 32) 255, Nat.land (Nat.shiftRight w 40) 255,
   Nat.land (Nat.shiftRight w 48) 255, Nat.land (Nat.shiftRight w 56) 255]

def prodPowZ : List Nat → List Nat → Nat
  | p :: ps, f :: fs => Nat.mul (Nat.pow p f) (prodPowZ ps fs)
  | _, _ => 1

def badPrimes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19]

def fldA (w : Nat) : Nat := Nat.land (Nat.shiftRight w 74) 5192296858534827628530496329220095
def fldB (w : Nat) : Nat := Nat.land (Nat.shiftRight w 2) 255
def fldH (w : Nat) : Nat := Nat.land (Nat.shiftRight w 186) 79228162514264337593543950335

def posPart (a B : Nat) : Nat :=
  Nat.add (Nat.mul 3 (Nat.mul (Nat.mul a a) B)) (Nat.mul A4 (Nat.mul a (Nat.mul B B)))
def negPart (a B : Nat) : Nat :=
  Nat.add (Nat.mul a (Nat.mul a a)) (Nat.mul A6 (Nat.mul B (Nat.mul B B)))

def facsOK (a B : Nat) : List (Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Bool
  | [], _, acc, P, Ng => Nat.beq (Nat.add Ng acc) P || Nat.beq (Nat.add P acc) Ng
  | (p, r, e) :: l, prev, acc, P, Ng =>
    Nat.blt prev p && (primeOK p && (Nat.blt r p && (Nat.beq (Nat.mod (Nat.mul B r) p) (Nat.mod a p) &&
      (Nat.blt 0 (Nat.mod B p) && facsOK a B l p (Nat.mul acc (Nat.pow p e)) P Ng))))

def linOK (w : Nat) : Bool :=
  facsOK (fldA w) (fldB w) (decFacs 64 (Nat.shiftRight w 282)) 19
    (prodPowZ badPrimes (decBad (Nat.shiftRight w 10))) (posPart (fldA w) (fldB w)) (negPart (fldA w) (fldB w))

def rowFac : List (Nat × Nat × Nat) → List Nat → List Nat
  | [], t => t
  | (p, r, e) :: l, t => bif Nat.beq (Nat.land e 1) 1 then colId p r :: rowFac l t else rowFac l t

def rootOK (p r : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.add (Nat.mul r (Nat.mul r r)) A6) p)
    (Nat.mod (Nat.add (Nat.mul 3 (Nat.mul r r)) (Nat.mul A4 r)) p)

def fldP (w : Nat) : Nat := Nat.land (Nat.shiftRight w 2) 2097151
def fldR1 (w : Nat) : Nat := Nat.land (Nat.shiftRight w 23) 2097151
def fldR2 (w : Nat) : Nat := Nat.land (Nat.shiftRight w 44) 2097151
def fldR3 (w : Nat) : Nat := Nat.land (Nat.shiftRight w 65) 2097151

def splitOK (w : Nat) : Bool :=
  Nat.blt 19 (fldP w) && (primeOK (fldP w) && (Nat.blt (fldR1 w) (fldR2 w) && (Nat.blt (fldR2 w) (fldR3 w) &&
    (Nat.blt (fldR3 w) (fldP w) && (rootOK (fldP w) (fldR1 w) && (rootOK (fldP w) (fldR2 w) && rootOK (fldP w) (fldR3 w)))))))

def elemB (c : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => Nat.beq c x || elemB c xs

def getRow : List (List Nat) → Nat → List Nat
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, n + 1 => getRow rs n

def goodOK (exc : List Nat) (w : Nat) : Bool :=
  bif Nat.beq (Nat.land w 3) 0 then linOK w
  else bif Nat.beq (Nat.land w 3) 1 then splitOK w
  else bif Nat.beq (Nat.land w 3) 2 then elemB (Nat.shiftRight w 2) exc
  else true

def badOK (bs : BadSpec) (w : Nat) : Bool :=
  bif Nat.beq (Nat.land w 3) 0 then bs.ok (fldA w) (fldB w) (decBad (Nat.shiftRight w 10)) (fldH w) else true

def rowOf (bs : BadSpec) (w : Nat) : List Nat :=
  bif Nat.beq (Nat.land w 3) 0 then
    List.append (bs.row (fldA w) (fldB w) (decBad (Nat.shiftRight w 10)) (fldH w))
      (rowFac (decFacs 64 (Nat.shiftRight w 282)) [])
  else bif Nat.beq (Nat.land w 3) 1 then
    [colId (fldP w) (fldR1 w), colId (fldP w) (fldR2 w), colId (fldP w) (fldR3 w)]
  else bif Nat.beq (Nat.land w 3) 2 then [Nat.shiftRight w 2]
  else getRow bs.rat (Nat.shiftRight w 2)

def chunkGoodOK (exc : List Nat) (ws : List Nat) : Bool := ws.all (goodOK exc)
def chunkBadOK (bs : BadSpec) (ws : List Nat) : Bool := ws.all (badOK bs)

end Elkies28.Rel

namespace Elkies28.Rel

def R2 : Nat := 15649476776909805755
def R30 : Nat := 13306619612655781471
def R31 : Nat := 35598089547300133651
def R32 : Nat := 24041283594385657687
def R50 : Nat := 8941145729883271632
def R51 : Nat := 6485751300080262248
def R52 : Nat := 21826005954655606748
def R7 : Nat := 23524941289186963216
def R11 : Nat := 4655775633160384797
def R13 : Nat := 83837371153057441511
def R17 : Nat := 24937201059539394084
def R19 : Nat := 157150132915535378396

def odd (n : Nat) : Bool := Nat.beq (Nat.land n 1) 1

def consIf (b : Bool) (c : Nat) (t : List Nat) : List Nat := bif b then c :: t else t

def resid (p R a B n : Nat) : Nat :=
  Nat.mod (Nat.add (Nat.mul B R) (Nat.sub (Nat.pow p (Nat.succ n)) (Nat.mod a (Nat.pow p (Nat.succ n)))))
    (Nat.pow p (Nat.succ n))

def valOK (p R k a B n : Nat) : Bool :=
  Nat.blt n k && (Nat.blt 0 (resid p R a B n) && Nat.beq (Nat.mod (resid p R a B n) (Nat.pow p n)) 0)

def hf (h i : Nat) : Nat := Nat.land (Nat.shiftRight h i) 255

def badOKc (a B : Nat) (_fs : List Nat) (h : Nat) : Bool :=
  valOK 2 R2 65 a B (hf h 0) && (valOK 3 R30 41 a B (hf h 8) && (valOK 3 R31 41 a B (hf h 16) &&
  (valOK 3 R32 41 a B (hf h 24) && (valOK 5 R50 28 a B (hf h 32) && (valOK 5 R51 28 a B (hf h 40) &&
  (valOK 5 R52 28 a B (hf h 48) && (valOK 7 R7 23 a B (hf h 56) && (valOK 11 R11 19 a B (hf h 64) &&
  (valOK 13 R13 18 a B (hf h 72) && (valOK 17 R17 16 a B (hf h 80) && valOK 19 R19 16 a B (hf h 88)))))))))))

def rowTwo1 (n f c1 c2 : Nat) (t : List Nat) : List Nat :=
  consIf (odd n) c1 (consIf (odd (Nat.sub f n)) c2 t)

def rowTwo2 (n f c1 c2 : Nat) (t : List Nat) : List Nat :=
  consIf (odd n) c1 (consIf (odd (Nat.div (Nat.sub f n) 2)) c2 t)

def rowThree (n0 n1 n2 c0 c1 c2 : Nat) (t : List Nat) : List Nat :=
  consIf (odd n0) c0 (consIf (odd n1) c1 (consIf (odd n2) c2 t))

def badRowAux (n2 n30 n31 n32 n50 n51 n52 n7 n11 n13 n17 n19 : Nat) : List Nat → List Nat
  | [f2, _, _, f7, f11, f13, f17, f19] =>
    rowTwo1 n2 f2 65 66 (rowThree n30 n31 n32 97 98 99 (rowThree n50 n51 n52 161 162 163
      (rowTwo2 n7 f7 225 226 (rowTwo2 n11 f11 353 354 (rowTwo2 n13 f13 417 418
        (rowTwo1 n17 f17 545 546 (rowTwo1 n19 f19 609 610 [])))))))
  | _ => []

def badRowc (_a _B : Nat) (fs : List Nat) (h : Nat) : List Nat :=
  badRowAux (hf h 0) (hf h 8) (hf h 16) (hf h 24) (hf h 32) (hf h 40) (hf h 48) (hf h 56) (hf h 64) (hf h 72)
    (hf h 80) (hf h 88) fs

def ratRows : List (List Nat) :=
  [[65], [97, 98, 99], [161, 162, 163], [225, 226], [353, 354], [417, 418], [545], [609], [101634313113]]

def badCols : List Nat :=
  [65, 66, 97, 98, 99, 161, 162, 163, 225, 226, 353, 354, 417, 418, 545, 546, 609, 610]

def badSpec : BadSpec := ⟨badOKc, badRowc, ratRows⟩

end Elkies28.Rel

namespace Elkies28.Rel.Data

def exc : List Nat := [224395282, 224395366, 216006696, 211812440, 186646531, 174063654, 148897804, 140509217, 123732017, 123731999, 98566161, 85983247, 85983233, 90177544, 65011723, 60817411, 610, 546, 66, 162]

end Elkies28.Rel.Data

namespace Elkies28.Cert
open Elkies28.Rel
inductive Tree where
  | b (v : Nat)
  | n (l r : Tree)
noncomputable def get (s : Tree) : Nat → Nat → Nat :=
  @Tree.rec (fun _ => Nat → Nat → Nat) (fun a _ _ => a)
    (fun _ _ l r d j =>
     @Bool.rec (fun _ => Nat) (r (Nat.sub d 1) j) (l (Nat.sub d 1) j)
       (Nat.beq (Nat.land (Nat.shiftRight j d) 1) 0)) s

noncomputable def sel (f : Nat → Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat) (Nat.add (f 0) 0) (fun i _ => Nat.add (f (Nat.succ i)) 0)

def sl (v j m : Nat) := Nat.land (Nat.shiftRight v j) m
noncomputable def colAt (c : Tree) : Nat → Nat :=
  sel (fun i => sl (get c 15 i) (Nat.mul 42 (Nat.land i 255)) 4398046511103)

noncomputable def profAt (p : Tree) : Nat → Nat :=
  sel (fun i => sl (get p 10 i) (Nat.mul 165 (Nat.land i 63))
    46768052394588893382517914646921056628989841375231)

def wires (b : Nat) := Nat.shiftRight b (Nat.land b 255)

noncomputable def seqN (i : Nat) : Nat → List Nat :=
  @Nat.rec (fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih b => @Bool.rec (fun _ => List Nat)
      (Nat.land b 65535 :: ih (Nat.shiftRight b 16)) [] (Nat.beq b 1)) i

noncomputable def seq (b : Nat) := seqN 30 (wires b)

def slotList (i b : Nat) (l : List Nat) :=
  let j := sl b 8 31
  bif Nat.blt i 9265 then l else l.take j ++ i :: l.drop j

def toFac (e c : Nat) :=
  Nat.add (Nat.shiftRight c 21)
    (Nat.shiftLeft (Nat.add (Nat.land c 2097151) (Nat.shiftLeft e 21)) 21)

noncomputable def packFac (c : Tree) (i : Nat) : Nat → List Nat → Nat :=
  @Nat.rec (fun _ => Nat → List Nat → Nat) (fun _ _ => 0)
    (fun _ ih e xs =>
      @Bool.rec (fun _ => Nat)
        (Nat.add (toFac (Nat.succ (Nat.land e 3)) (colAt c (sl e 2 65535)))
          (Nat.shiftLeft (ih (Nat.shiftRight e 18) xs) 48))
        (@List.casesOn Nat (fun _ => Nat) xs 0 (fun y ys =>
          Nat.add (toFac (Nat.succ (Nat.land e 3)) y)
            (Nat.shiftLeft (ih (Nat.shiftRight e 2) ys) 48)))
        (Nat.beq (Nat.land e 1) 0)) i

def compactA (b : Nat) :=
  Nat.sub (Nat.add 13515681171417125571526656000 (Nat.mul 10309553525987840512490787748 (sl b 26 63)))
    (Nat.mul 192069381504000 (sl b 32 140737488355327))

noncomputable def linearRow (c p : Tree) (b : Nat) (cs : List Nat) : Nat :=
  let profile := profAt p (sl b 15 2047)
  let lo := Nat.add (Nat.shiftLeft (sl b 26 63) 2) (Nat.shiftLeft (sl profile 5 18446744073709551615) 10)
  let eh := Nat.shiftRight (Nat.land b (Nat.sub (Nat.shiftLeft 1 (Nat.land b 255)) 1)) 79
  let fac := packFac c 30 eh (cs.drop (Nat.land profile 31))
  Nat.add lo (Nat.add (Nat.shiftLeft (compactA b) 74)
    (Nat.add (Nat.shiftLeft (Nat.shiftRight profile 69) 186) (Nat.shiftLeft fac 282)))

def splitRow : List Nat → Nat
  | [a,b,c] => Nat.add 1 (Nat.add (Nat.shiftLeft (Nat.shiftRight a 21) 2)
    (Nat.add (Nat.shiftLeft (Nat.land a 2097151) 23)
      (Nat.add (Nat.shiftLeft (Nat.land b 2097151) 44) (Nat.shiftLeft (Nat.land c 2097151) 65))))
  | _ => 1

noncomputable def materialize (c p : Tree) (b : Nat) (cs : List Nat) : Nat :=
  let k := sl b 13 3
  bif Nat.beq k 0 then linearRow c p b cs else
    bif Nat.beq k 1 then splitRow cs else
    bif Nat.beq k 2 then Nat.add 2 (Nat.shiftLeft (cs.headD 0) 2) else
      Nat.add 3 (Nat.shiftLeft (sl b 15 15) 2)

def same : List Nat → List Nat → Bool
  | [], [] => true
  | a::s, b::t => Nat.beq a b && same s t
  | _, _ => false

def bound (i : Nat) : Nat := bif Nat.blt i 9265 then 48326 else i

noncomputable def checked (c p : Tree) (i b : Nat) : Bool :=
  let s := seq b
  let cs := (slotList i b s).map (colAt c)
  let w := materialize c p b cs
  (s.all (fun j => Nat.blt j (bound i))) &&
    (same cs (rowOf badSpec w) && (goodOK Data.exc w && badOK badSpec w))

noncomputable def batch (c p : Tree) (t : Tree) : Nat → Nat → Bool :=
  @Tree.rec (fun _ => Nat → Nat → Bool)
   (fun b _ i => @Bool.rec (fun _ => Bool) true (checked c p i b) (Nat.blt i 62295))
   (fun _ _ l r d i => @Bool.rec (fun _ => Bool) false
      (r (Nat.sub d 1) (Nat.add i (Nat.shiftLeft 1 d))) (l (Nat.sub d 1) i)) t
end Elkies28.Cert

namespace Elkies28.Cert
noncomputable def foldBit (f : Nat → Nat) (i : Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih b =>
     @Bool.rec (fun _ => Nat)
       (Nat.xor (sel f (Nat.land b 65535)) (ih (Nat.shiftRight b 16)))
       0 (Nat.beq b 1)) i
noncomputable def extend (l : Tree) (d lo : Nat) (f : Nat → Nat) (v : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) (Nat.add (get l d v) 0) (Nat.add (f v) 0) (Nat.blt v lo)
noncomputable def solve (seed : Nat → Nat) (s : Tree) : Nat → Nat → (Nat → Nat) → Tree :=
  @Tree.rec (fun _ => Nat → Nat → (Nat → Nat) → Tree)
    (fun b _ i f => .b (@Bool.rec (fun _ => Nat) (foldBit f 30 (wires b))
      (seed i) (Nat.blt i 9265)))
    (fun _ _ l r d i f =>
      .n (l (Nat.sub d 1) i f)
        (r (Nat.sub d 1) (Nat.add i (Nat.shiftLeft 1 d)) (extend (l (Nat.sub d 1) i f) (Nat.sub d 1) i f))) s
noncomputable def high (i : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) (Nat.shiftLeft 1 (Nat.sub i 4657)) 0 (Nat.blt i 4657)
noncomputable def low (x : Tree) (i : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) (get x 12 (Nat.sub i 4657)) (Nat.shiftLeft 1 i) (Nat.blt i 4657)
noncomputable def advance (s : Tree) (f : Nat → Nat) : Nat → Nat :=
  get (solve f s 15 0 (fun _ => 0)) 15
noncomputable def raw (s : Tree) (f : Nat → Nat) (i : Nat) : Nat :=
  foldBit (advance s f) 30 (wires (get s 15 i))
noncomputable def pick (p : List Nat) : Nat → Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun _ => 0)
    (fun m _ go i => @Bool.rec (fun _ => Nat)
       (Nat.xor m (go (Nat.shiftRight i 1))) (go (Nat.shiftRight i 1)) (Nat.beq (Nat.land i 1) 0)) p
noncomputable def table (p : List Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat) 0 (fun n _ => Nat.add (pick p (Nat.succ n)) 0)
noncomputable def elim (p : List Nat) (d : Nat) (x : Nat) : Nat :=
  Nat.xor x (table p (Nat.shiftRight x d))
noncomputable def step (p : List Nat) (f : Nat → Nat) (d : Nat) (x : Nat) : Nat :=
  elim p d (f x)
noncomputable def fetch (v : Nat → Nat) (f : Nat → Nat) (w : Nat) : Nat → List Nat :=
  @Nat.rec (fun _ => Nat → List Nat) (fun _ => []) (fun _ go j => f (v j) :: go (Nat.succ j)) w
noncomputable def mix (p : List Nat) (w : Nat) : Nat → List Nat :=
  @Nat.rec (fun _ => Nat → List Nat) (fun _ => []) (fun _ go m =>
    pick p (Nat.land m 255) :: go (Nat.shiftRight m 8)) w
noncomputable def valid (p : List Nat) (d : Nat) : Nat → Bool :=
  @List.rec Nat (fun _ => Nat → Bool) (fun _ => true)
    (fun x _ g i => @Bool.rec (fun _ => Bool)
      false (g (Nat.succ i)) (Nat.beq (Nat.shiftRight x d) (Nat.shiftLeft 1 i))) p

def width (d : Nat) : Nat := bif Nat.blt d 8 then d else 8
noncomputable def segment (v f : Nat → Nat) (last d m : Nat) : List Nat :=
  mix (fetch v f (width d) (Nat.sub last d)) (width d) m

noncomputable def rankTest (v : Nat → Nat) (last : Nat) (code : List Nat) :
    Nat → (Nat → Nat) → Bool :=
  @List.rec Nat (fun _ => Nat → (Nat → Nat) → Bool)
    (fun d _ => Nat.beq d 0)
    (fun m _ go d f =>
     @Bool.rec (fun _ => Bool) false
       (go (Nat.sub d (width d)) (step (segment v f last d m) f (Nat.sub d (width d))))
       (valid (segment v f last d m) (Nat.sub d (width d)) 0)) code

noncomputable def zeros (v : Nat → Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Bool) true (fun j ih => @Bool.rec (fun _ => Bool) false ih (Nat.beq (v j) 0))
noncomputable def partA (s : Tree) (q : List Nat) : Bool :=
  rankTest (raw s high) 4608 q 4608 (fun i => i)
noncomputable def partB (s x : Tree) (q : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false (rankTest (raw s (low x)) 9265 q 4657 (fun i => i))
    (zeros (raw s (low x)) 4608)
end Elkies28.Cert

namespace Elkies28.PTable

def powMod (D e p : Nat) : Nat :=
  ((D ^ (e / 1024) % p) ^ 1024 % p * (D ^ (e % 1024) % p)) % p

def coprimeB (n Q : Nat) : Bool := Nat.beq (Nat.gcd n Q) 1

def check3 (S A C p r1 r2 r3 : Nat) : Bool :=
  Nat.beq ((r1 + r2 + r3) % p) (S % p) &&
  (Nat.beq ((r1 * r2 + r1 * r3 + r2 * r3 + A) % p) 0 &&
   Nat.beq ((r1 * r2 * r3 + C) % p) 0)

def qb (S p r : Nat) : Nat := (r + (p - S % p)) % p

def qc (S A p r : Nat) : Nat := (r * qb S p r + (p - A % p)) % p

def qD (S A p r : Nat) : Nat := (qb S p r * qb S p r + 4 * (p - qc S A p r)) % p

def check1 (S A C p r : Nat) : Bool :=
  Nat.beq ((r * qc S A p r + C) % p) 0 && Nat.beq (powMod (qD S A p r) ((p - 1) / 2) p) (p - 1)

def mulX (p t0 t1 t2 : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (Nat.mod (Nat.mul c.2.2 t0) p, Nat.mod (Nat.add c.1 (Nat.mul c.2.2 t1)) p,
   Nat.mod (Nat.add c.2.1 (Nat.mul c.2.2 t2)) p)

def sqr (p t0 t1 t2 : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let c0 := c.1
  let c1 := c.2.1
  let c2 := c.2.2
  let d3 := Nat.mul (Nat.mul 2 c1) c2
  let d4 := Nat.mul c2 c2
  let w := Nat.mul d4 t2
  (Nat.mod (Nat.add (Nat.add (Nat.mul c0 c0) (Nat.mul d3 t0)) (Nat.mul w t0)) p,
   Nat.mod (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 2 c0) c1) (Nat.mul d3 t1)) (Nat.mul d4 t0)) (Nat.mul w t1)) p,
   Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 2 c0) c2) (Nat.mul c1 c1)) (Nat.mul d3 t2))
     (Nat.mul d4 t1)) (Nat.mul w t2)) p)

def powX (p t0 t1 t2 : Nat) : Nat → Nat → Nat × Nat × Nat
  | 0, _ => (1, 0, 0)
  | k + 1, e =>
    bif Nat.beq (e % 2) 1 then mulX p t0 t1 t2 (sqr p t0 t1 t2 (powX p t0 t1 t2 k (e / 2)))
    else sqr p t0 t1 t2 (powX p t0 t1 t2 k (e / 2))

def hsubx (p : Nat) (h : Nat × Nat × Nat) : Nat × Nat × Nat := (h.1, (h.2.1 + (p - 1)) % p, h.2.2)

def detNZ (p : Nat) (q q1 q2 : Nat × Nat × Nat) : Bool :=
  !(Nat.beq ((q.1 * q1.2.1 * q2.2.2 + q.2.1 * q1.2.2 * q2.1 + q.2.2 * q1.1 * q2.2.1) % p)
            ((q.2.2 * q1.2.1 * q2.1 + q.2.1 * q1.1 * q2.2.2 + q.1 * q1.2.2 * q2.2.1) % p))

def check0t (p t0 t1 t2 : Nat) : Bool :=
  let q := hsubx p (powX p t0 t1 t2 20 p)
  let q1 := mulX p t0 t1 t2 q
  let q2 := mulX p t0 t1 t2 q1
  detNZ p q q1 q2

def check0 (S A C p : Nat) : Bool :=
  Nat.blt p 1048576 && check0t p ((p - C % p) % p) (A % p) (S % p)

def rootsCheck (S A C p : Nat) : List Nat → Bool
  | [] => check0 S A C p
  | [r] => Nat.blt r p && check1 S A C p r
  | [r1, r2] => Nat.blt r1 r2 && (Nat.blt r2 p &&
      (check3 S A C p r1 r1 r2 || check3 S A C p r1 r2 r2))
  | [r1, r2, r3] => Nat.blt r1 r2 && (Nat.blt r2 r3 && (Nat.blt r3 p && check3 S A C p r1 r2 r3))
  | _ => false

def walk (S A C Q : Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, es => es.isEmpty
  | fuel + 1, n, es =>
    bif coprimeB n Q then
      rootsCheck S A C n ((es.takeWhile (fun e => Nat.beq e.1 n)).map Prod.snd) &&
        walk S A C Q fuel (n + 2) (es.dropWhile (fun e => Nat.beq e.1 n))
    else walk S A C Q fuel (n + 2) es

structure Chunk where
  Q : Nat
  lo : Nat
  len : Nat
  s : Nat
  k : Nat

def chunkCheck (S A C : Nat) (entry : Nat → Nat × Nat) (c : Chunk) : Bool :=
  walk S A C c.Q c.len (c.lo + 1) ((List.range' c.s c.k).map entry)

def A4 : Nat := 321084198649208425360531331349416684014883684994863304024
def A6 : Nat := 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472

def Q19 : Nat := 9699690

def Q23 : Nat := 223092870

def Q773 : Nat := 746774268964828593379161937487578291264399479746271584034218603910133666828369500695498718331779495118418455509590351974136341922446114938262510506167002342268631595703536109127451442926407460402397724985027850558831146615511416018374372190214503867381430896948719480916952070580148611940833097956362404941084190998904644290

end Elkies28.PTable
namespace Elkies28.Cert.Stored
def oct (a b c d e f g h : Nat) : Tree :=
  .n (.n (.n (.b a) (.b b)) (.n (.b c) (.b d))) (.n (.n (.b e) (.b f)) (.n (.b g) (.b h)))
end Elkies28.Cert.Stored
