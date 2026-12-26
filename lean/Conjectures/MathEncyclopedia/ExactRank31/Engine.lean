import Mathlib.Data.Nat.Basic

namespace Elkies31.Rel

def A4 : Nat := 20555644225817083652508762176252556301867322902653588194515587713000
def A6 : Nat := 35863572573072725712438997689722579989297270955836506038914807628765229483647299767251594888128395600
def I31 : Nat := 9923258571576383661788160
def M31 : Nat := 9923258571576383661788160
def R_CRT : Nat := 7160861343195456682078700
def R_NEG : Nat := 2762397228380926979709460

def colId (p r : Nat) : Nat := Nat.add (Nat.mul p 2097152) r

def badPrimes : List Nat := [2, 3, 5, 7, 11, 13, 19, 23, 29, 37, 41, 73, 131, 167]

structure BadSpec where
  ok : Nat → Nat → Nat → List Nat → List Nat → Bool
  row : Nat → Nat → Nat → List Nat → List Nat → List Nat
  rat : List (List Nat)

def smallMask : Nat := 0x8028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028200820a00a00800228a2020880882820880080020000

def Qbig : Nat := 1403519010219287761549105830431220115755908413698112402748418880315884822596879293195353045690685174041492985799236753957781188402079980573316101102666807053847184258236821659375569589235746486543818085860902038788031602227174811136665087840096167533994647561557762306861914286029184373220260568165151582350802890385875943883713925628048069319405160692851470700004963624188234830031335295593981090598844125637247807533443311519141169288269353400525081573843336158246625830959364476287275278180827877943032585405737572786797481860243176192353446951602347780070789223688351904177520911765416241103624390

def allLt (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allLt f n

def elemB (c : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => Nat.beq c x || elemB c xs

def trialOK (p : Nat) : Bool :=
  Nat.ble 2 p && allLt (fun d => Nat.blt d 2 || (Nat.blt p (Nat.mul d d) || !(Nat.beq (Nat.mod p d) 0))) 46

def smallBit (p : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight smallMask p) 1) 1

def primeOK (p : Nat) : Bool :=
  bif Nat.blt p 2048 then smallBit p else (Nat.blt p 2093809 && Nat.beq (Nat.gcd p Qbig) 1)

def smallMaskOK : Bool := allLt (fun p => !(smallBit p) || (trialOK p && !(elemB p badPrimes))) 2048

def hasDiv (q : Nat) : Bool :=
  !(allLt (fun d => Nat.blt d 2 || (Nat.ble q d || !(Nat.beq (Nat.mod q d) 0))) 39)

def QbigOK : Bool := allLt (fun q => Nat.blt q 2 || (Nat.beq (Nat.mod Qbig q) 0 || hasDiv q)) 1447

def prodPowZ : List Nat → List Nat → Nat
  | p :: ps, f :: fs => Nat.mul (Nat.pow p f) (prodPowZ ps fs)
  | _, _ => 1

def posPart (sgn a B : Nat) : Nat :=
  bif Nat.beq sgn 0 then Nat.mul a (Nat.mul a a)
  else Nat.mul A4 (Nat.mul a (Nat.mul B B))

def negPart (sgn a B : Nat) : Nat :=
  bif Nat.beq sgn 0 then
    Nat.add (Nat.mul 5 (Nat.mul (Nat.mul a a) B))
      (Nat.add (Nat.mul A4 (Nat.mul a (Nat.mul B B))) (Nat.mul A6 (Nat.mul B (Nat.mul B B))))
  else
    Nat.add (Nat.mul a (Nat.mul a a))
      (Nat.add (Nat.mul 5 (Nat.mul (Nat.mul a a) B)) (Nat.mul A6 (Nat.mul B (Nat.mul B B))))

def goodModOK (sgn a B p r : Nat) : Bool :=
  bif Nat.beq sgn 0 then Nat.beq (Nat.mod (Nat.add a (Nat.mul B r)) p) 0
  else Nat.beq (Nat.mod (Nat.mul B r) p) (Nat.mod a p)

def facsOK (sgn a B : Nat) : List (Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Bool
  | [], _, acc, P, Ng => Nat.beq (Nat.add Ng acc) P || Nat.beq (Nat.add P acc) Ng
  | (p, r, e) :: l, prev, acc, P, Ng =>
    Nat.blt prev p && (primeOK p && (Nat.blt r p && (goodModOK sgn a B p r &&
      (Nat.blt 0 (Nat.mod B p) && facsOK sgn a B l p (Nat.mul acc (Nat.pow p e)) P Ng))))

def linOK (sgn a B : Nat) (bf : List Nat) (facs : List (Nat × Nat × Nat)) : Bool :=
  match bf with
  | [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13] =>
    facsOK sgn a B facs 1
      (prodPowZ badPrimes [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13])
      (posPart sgn a B) (negPart sgn a B)
  | _ => false

def rowFac : List (Nat × Nat × Nat) → List Nat → List Nat
  | [], t => t
  | (p, r, e) :: l, t => bif Nat.beq (Nat.land e 1) 1 then colId p r :: rowFac l t else rowFac l t

def rootOK (p r : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.add (Nat.add (Nat.mul r (Nat.mul r r)) (Nat.mul 5 (Nat.mul r r))) A6) p)
    (Nat.mod (Nat.mul A4 r) p)

def splitOK (p r1 r2 r3 : Nat) : Bool :=
  primeOK p && (Nat.blt r1 r2 && (Nat.blt r2 r3 && (Nat.blt r3 p &&
    (rootOK p r1 && (rootOK p r2 && rootOK p r3)))))

def getRow : List (List Nat) → Nat → List Nat
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, n + 1 => getRow rs n

inductive Row where
  | lin (sgn a B : Nat) (bf bh : List Nat) (facs : List (Nat × Nat × Nat))
  | split (p r1 r2 r3 : Nat)
  | exc (cid : Nat)
  | rat (idx : Nat)

def goodOK (exc : List Nat) : Row → Bool
  | .lin sgn a B bf _ facs => linOK sgn a B bf facs
  | .split p r1 r2 r3 => splitOK p r1 r2 r3
  | .exc cid => elemB cid exc
  | .rat _ => true

def badOK (bs : BadSpec) : Row → Bool
  | .lin sgn a B bf bh _ => bs.ok sgn a B bf bh
  | _ => true

def rowOf (bs : BadSpec) : Row → List Nat
  | .lin sgn a B bf bh facs => List.append (bs.row sgn a B bf bh) (rowFac facs [])
  | .split p r1 r2 r3 => [colId p r1, colId p r2, colId p r3]
  | .exc cid => [cid]
  | .rat idx => getRow bs.rat idx

def chunkGoodOK (exc : List Nat) (ws : List Row) : Bool := ws.all (goodOK exc)
def chunkBadOK (bs : BadSpec) (ws : List Row) : Bool := ws.all (badOK bs)

end Elkies31.Rel

namespace Elkies31.Rel

def R2 : Nat := 6680238314512300629027
def R3 : Nat := 10018596546544548468552
def R7 : Nat := 56862088248359368260279
def R11 : Nat := 446660817805813049371257
def R13 : Nat := 37775972154450046602319
def R19 : Nat := 77875718133799692457689
def R23 : Nat := 134788671377139418797704
def R29 : Nat := 214835449309554310529069
def R37 : Nat := 217449262574286488853484
def R41_0 : Nat := 26134391213953152875053127
def R41_1 : Nat := 44505131865286232454052272
def R41_2 : Nat := 56878538750066723363759878
def R73 : Nat := 1397243922839841339471213
def R131 : Nat := 7168513860778305822464106
def R167 : Nat := 2340718269980589068885609

def odd (n : Nat) : Bool := Nat.beq (Nat.land n 1) 1

def consIf (b : Bool) (c : Nat) (t : List Nat) : List Nat := bif b then c :: t else t

def resid (sgn p R a B n : Nat) : Nat :=
  let m := Nat.pow p (Nat.succ n)
  bif Nat.beq sgn 0 then
    Nat.mod (Nat.add a (Nat.mul B R)) m
  else
    Nat.mod (Nat.add (Nat.mul B R) (Nat.sub m (Nat.mod a m))) m

def valOK (sgn p R k a B n : Nat) : Bool :=
  Nat.blt n k && (Nat.blt 0 (resid sgn p R a B n) && Nat.beq (Nat.mod (resid sgn p R a B n) (Nat.pow p n)) 0)

def badOKc (sgn a B : Nat) (_fs : List Nat) : List Nat → Bool
  | [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] =>
    valOK sgn 2 R2 73 a B h0 && (valOK sgn 3 R3 47 a B h1 && (valOK sgn 7 R7 27 a B h2 &&
    (valOK sgn 11 R11 23 a B h3 && (valOK sgn 13 R13 21 a B h4 && (valOK sgn 19 R19 18 a B h5 &&
    (valOK sgn 23 R23 17 a B h6 && (valOK sgn 29 R29 16 a B h7 && (valOK sgn 37 R37 15 a B h8 &&
    (valOK sgn 41 R41_0 16 a B h9 && (valOK sgn 41 R41_1 16 a B h10 && (valOK sgn 41 R41_2 16 a B h11 &&
    (valOK sgn 73 R73 13 a B h12 && (valOK sgn 131 R131 12 a B h13 &&
    valOK sgn 167 R167 11 a B h14)))))))))))))
  | _ => false

def rowTwo1 (n f c1 c2 : Nat) (t : List Nat) : List Nat :=
  consIf (odd n) c1 (consIf (odd (Nat.sub f n)) c2 t)

def rowTwo2 (n f c1 c2 : Nat) (t : List Nat) : List Nat :=
  consIf (odd n) c1 (consIf (odd (Nat.div (Nat.sub f n) 2)) c2 t)

def rowThree (n0 n1 n2 c0 c1 c2 : Nat) (t : List Nat) : List Nat :=
  consIf (odd n0) c0 (consIf (odd n1) c1 (consIf (odd n2) c2 t))

def badRowc (_sgn _a _B : Nat) (fs hs : List Nat) : List Nat :=
  match fs, hs with
  | [f0, f1, _, f3, f4, f5, f6, f7, f8, f9, _, f11, f12, f13],
    [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] =>
    rowTwo1 h0 f0 65 66 (rowTwo2 h1 f1 97 98 (rowTwo2 h2 f3 225 226
      (rowTwo2 h3 f4 353 354 (rowTwo1 h4 f5 417 418 (rowTwo2 h5 f6 609 610
        (rowTwo2 h6 f7 737 738 (rowTwo1 h7 f8 929 930 (rowTwo2 h8 f9 1185 1186
          (rowThree h9 h10 h11 1313 1314 1315 (rowTwo2 h12 f11 2337 2338
            (rowTwo2 h13 f12 4193 4194 (rowTwo2 h14 f13 5345 5346 []))))))))))))
  | _, _ => []

def ratRows : List (List Nat) :=
  [[65], [97, 98], [225, 226], [353, 354], [417],
   [609, 610], [737, 738], [929], [1185, 1186], [1313, 1314, 1315],
   [2337, 2338], [4193, 4194], [5345, 5346], [15827207393]]

def badCols : List Nat :=
  [65, 66, 97, 98, 225, 226, 353, 354, 417, 418,
   609, 610, 737, 738, 929, 930, 1185, 1186, 1313, 1314, 1315,
   2337, 2338, 4193, 4194, 5345, 5346]

def badSpec : BadSpec := ⟨badOKc, badRowc, ratRows⟩

end Elkies31.Rel

namespace Elkies31.Cert
open Elkies31.Rel

inductive Tree where
  | b (v : Nat)
  | n (l r : Tree)

structure Cfg where
  nCol : Nat
  coreD : Nat
  coreD1 : Nat
  coreD2 : Nat
  mBound : Nat
  chartDepth : Nat
  ppDepth : Nat
  fBits : Nat
  hBits : Nat
  profIdxBits : Nat
  bBits : Nat
  kuBits : Nat
  stepM : Nat
  rCrt : Nat
  rNeg : Nat
  exc : List Nat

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

noncomputable def profAt (cfg : Cfg) (p : Tree) : Nat → Nat :=
  let pb := Nat.add 5 (Nat.add (Nat.mul 14 cfg.fBits) (Nat.mul 15 cfg.hBits))
  let pm := Nat.sub (Nat.shiftLeft 1 pb) 1
  sel (fun i => sl (get p cfg.ppDepth i) (Nat.mul pb (Nat.land i 63)) pm)

def wires (b : Nat) := Nat.shiftRight b (Nat.land b 255)

noncomputable def seqN (i : Nat) : Nat → List Nat :=
  @Nat.rec (fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih b => @Bool.rec (fun _ => List Nat)
      (Nat.land b 65535 :: ih (Nat.shiftRight b 16)) [] (Nat.beq b 1)) i

noncomputable def seq (b : Nat) := seqN 64 (wires b)

def slotList (cfg : Cfg) (i b : Nat) (l : List Nat) :=
  let j := sl b 8 31
  bif Nat.blt i cfg.coreD then l else l.take j ++ i :: l.drop j

def unpackList (bits mask : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => Nat.land v mask :: unpackList bits mask n (Nat.shiftRight v bits)

noncomputable def unpackFac (c : Tree) (i : Nat) : Nat → List Nat → List (Nat × Nat × Nat) :=
  @Nat.rec (fun _ => Nat → List Nat → List (Nat × Nat × Nat)) (fun _ _ => [])
    (fun _ ih e xs =>
      @Bool.rec (fun _ => List (Nat × Nat × Nat))
        (let y := colAt c (sl e 2 65535)
         (Nat.shiftRight y 21, Nat.land y 2097151, Nat.succ (Nat.land e 3)) ::
           ih (Nat.shiftRight e 18) xs)
        (@List.casesOn Nat (fun _ => List (Nat × Nat × Nat)) xs [] (fun y ys =>
          (Nat.shiftRight y 21, Nat.land y 2097151, Nat.succ (Nat.land e 3)) ::
            ih (Nat.shiftRight e 2) ys))
        (Nat.beq (Nat.land e 1) 0)) i

def compactA (cfg : Cfg) (sgn B ku : Nat) : Nat :=
  Nat.add (Nat.mul B (bif Nat.beq sgn 0 then cfg.rNeg else cfg.rCrt)) (Nat.mul ku cfg.stepM)

noncomputable def linearRow (cfg : Cfg) (c p : Tree) (b : Nat) (cs : List Nat) : Row :=
  let pMask := Nat.sub (Nat.shiftLeft 1 cfg.profIdxBits) 1
  let profile := profAt cfg p (sl b 15 pMask)
  let fMask := Nat.sub (Nat.shiftLeft 1 cfg.fBits) 1
  let hMask := Nat.sub (Nat.shiftLeft 1 cfg.hBits) 1
  let bf := unpackList cfg.fBits fMask 14 (Nat.shiftRight profile 5)
  let bh := unpackList cfg.hBits hMask 15 (Nat.shiftRight profile (Nat.add 5 (Nat.mul 14 cfg.fBits)))
  let sgnShift := Nat.add 15 cfg.profIdxBits
  let sgn := sl b sgnShift 1
  let bShift := Nat.add sgnShift 1
  let bMask := Nat.sub (Nat.shiftLeft 1 cfg.bBits) 1
  let B := sl b bShift bMask
  let kuShift := Nat.add bShift cfg.bBits
  let kuMask := Nat.sub (Nat.shiftLeft 1 cfg.kuBits) 1
  let ku := sl b kuShift kuMask
  let hdrBits := Nat.add kuShift cfg.kuBits
  let eh := Nat.shiftRight (Nat.land b (Nat.sub (Nat.shiftLeft 1 (Nat.land b 255)) 1)) hdrBits
  let facs := unpackFac c 64 eh (cs.drop (Nat.land profile 31))
  Row.lin sgn (compactA cfg sgn B ku) B bf bh facs

def splitRow : List Nat → Row
  | [a, b, c] => Row.split (Nat.shiftRight a 21) (Nat.land a 2097151) (Nat.land b 2097151) (Nat.land c 2097151)
  | _ => Row.split 0 0 0 0

noncomputable def materialize (cfg : Cfg) (c p : Tree) (b : Nat) (cs : List Nat) : Row :=
  let k := sl b 13 3
  bif Nat.beq k 0 then linearRow cfg c p b cs else
    bif Nat.beq k 1 then splitRow cs else
    bif Nat.beq k 2 then Row.exc (cs.headD 0) else
      Row.rat (sl b 15 15)

def same : List Nat → List Nat → Bool
  | [], [] => true
  | a :: s, b :: t => Nat.beq a b && same s t
  | _, _ => false

def bound (cfg : Cfg) (i : Nat) : Nat := bif Nat.blt i cfg.coreD then cfg.mBound else i

noncomputable def checked (cfg : Cfg) (c p : Tree) (i b : Nat) : Bool :=
  let s := seq b
  let cs := (slotList cfg i b s).map (colAt c)
  let w := materialize cfg c p b cs
  (s.all (fun j => Nat.blt j (bound cfg i))) &&
    (same cs (rowOf badSpec w) && (goodOK cfg.exc w && badOK badSpec w))

noncomputable def batch (cfg : Cfg) (c p : Tree) (t : Tree) : Nat → Nat → Bool :=
  @Tree.rec (fun _ => Nat → Nat → Bool)
   (fun b _ i => @Bool.rec (fun _ => Bool) true (checked cfg c p i b) (Nat.blt i cfg.nCol))
   (fun _ _ l r d i => @Bool.rec (fun _ => Bool) false
      (r (Nat.sub d 1) (Nat.add i (Nat.shiftLeft 1 d))) (l (Nat.sub d 1) i)) t

noncomputable def foldBit (f : Nat → Nat) (i : Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih b =>
     @Bool.rec (fun _ => Nat)
       (Nat.xor (sel f (Nat.land b 65535)) (ih (Nat.shiftRight b 16)))
       0 (Nat.beq b 1)) i

noncomputable def extend (l : Tree) (d lo : Nat) (f : Nat → Nat) (v : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) (Nat.add (get l d v) 0) (Nat.add (f v) 0) (Nat.blt v lo)

noncomputable def solve (coreD : Nat) (seed : Nat → Nat) (s : Tree) : Nat → Nat → (Nat → Nat) → Tree :=
  @Tree.rec (fun _ => Nat → Nat → (Nat → Nat) → Tree)
    (fun b _ i f => .b (@Bool.rec (fun _ => Nat) (foldBit f 64 (wires b))
      (seed i) (Nat.blt i coreD)))
    (fun _ _ l r d i f =>
      .n (l (Nat.sub d 1) i f)
        (r (Nat.sub d 1) (Nat.add i (Nat.shiftLeft 1 d))
          (extend (l (Nat.sub d 1) i f) (Nat.sub d 1) i f))) s

noncomputable def high (coreD1 : Nat) (i : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) (Nat.shiftLeft 1 (Nat.sub i coreD1)) 0 (Nat.blt i coreD1)

noncomputable def low (coreD1 chartDepth : Nat) (x : Tree) (i : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) (get x chartDepth (Nat.sub i coreD1)) (Nat.shiftLeft 1 i) (Nat.blt i coreD1)

noncomputable def advance (coreD : Nat) (s : Tree) (f : Nat → Nat) : Nat → Nat :=
  get (solve coreD f s 15 0 (fun _ => 0)) 15

noncomputable def raw (coreD : Nat) (s : Tree) (f : Nat → Nat) (i : Nat) : Nat :=
  foldBit (advance coreD s f) 64 (wires (get s 15 i))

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

noncomputable def partA (cfg : Cfg) (s : Tree) (q : List Nat) : Bool :=
  rankTest (raw cfg.coreD s (high cfg.coreD1)) cfg.coreD2 q cfg.coreD2 (fun i => i)

noncomputable def partB (cfg : Cfg) (s x : Tree) (q : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (rankTest (raw cfg.coreD s (low cfg.coreD1 cfg.chartDepth x)) cfg.coreD q cfg.coreD1 (fun i => i))
    (zeros (raw cfg.coreD s (low cfg.coreD1 cfg.chartDepth x)) cfg.coreD2)

noncomputable def keyAt (x : Tree) (i : Nat) : Nat :=
  sl (get x 15 i) (Nat.mul 16 (Nat.land i 255)) 65535

noncomputable def hit (nCol : Nat) (c : Tree) (entry : Nat → Nat × Nat) (x : Tree) (i : Nat) : Bool :=
  let j := keyAt x i
  let e := entry i
  Nat.blt j nCol && Nat.beq (colAt c j) (colId e.1 e.2)

noncomputable def hits (nCol : Nat) (c : Tree) (entry : Nat → Nat × Nat) (x : Tree) (lo : Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Bool) true
    (fun j ih => @Bool.rec (fun _ => Bool) false ih (hit nCol c entry x (Nat.add lo j)))

noncomputable def badHits (nCol : Nat) (c : Tree) (indices : List Nat) : Bool :=
  badCols.all fun k =>
    indices.any fun j => Nat.blt j nCol && Nat.beq (colAt c j) k

end Elkies31.Cert

namespace Elkies31.PTable

def powModAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, b, e, m, acc =>
    bif Nat.beq e 0 then acc
    else powModAux fuel (Nat.mod (Nat.mul b b) m) (Nat.div e 2) m
      (bif Nat.beq (Nat.mod e 2) 1 then Nat.mod (Nat.mul acc b) m else acc)

def powMod (D e p : Nat) : Nat := powModAux 20 (Nat.mod D p) e p (Nat.mod 1 p)

def coprimeB (n Q : Nat) : Bool := Nat.beq (Nat.gcd n Q) 1

def check3 (A C p r1 r2 r3 : Nat) : Bool :=
  Nat.beq ((r1 + r2 + r3 + 5) % p) 0 &&
  (Nat.beq ((r1 * r2 + r1 * r3 + r2 * r3 + A) % p) 0 &&
   Nat.beq ((r1 * r2 * r3 + C) % p) 0)

def qb (p r : Nat) : Nat := (r + 5) % p

def qc (A p r : Nat) : Nat := (r * qb p r + (p - A % p)) % p

def qD (A p r : Nat) : Nat := (qb p r * qb p r + 4 * (p - qc A p r)) % p

def check1 (A C p r : Nat) : Bool :=
  Nat.blt p 1048576 &&
  (Nat.beq ((r * qc A p r + C) % p) 0 && Nat.beq (powMod (qD A p r) ((p - 1) / 2) p) (p - 1))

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

def check0 (A C p : Nat) : Bool :=
  Nat.blt p 1048576 && check0t p ((p - C % p) % p) (A % p) ((p - 5 % p) % p)

def rootsCheck (A C p : Nat) : List Nat → Bool
  | [] => check0 A C p
  | [r] => Nat.blt r p && check1 A C p r
  | [r1, r2] => Nat.blt r1 r2 && (Nat.blt r2 p &&
      (check3 A C p r1 r1 r2 || check3 A C p r1 r2 r2))
  | [r1, r2, r3] => Nat.blt r1 r2 && (Nat.blt r2 r3 && (Nat.blt r3 p && check3 A C p r1 r2 r3))
  | _ => false

def walk (A C Q : Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, es => es.isEmpty
  | fuel + 1, n, es =>
    bif coprimeB n Q then
      rootsCheck A C n ((es.takeWhile (fun e => Nat.beq e.1 n)).map Prod.snd) &&
        walk A C Q fuel (n + 2) (es.dropWhile (fun e => Nat.beq e.1 n))
    else walk A C Q fuel (n + 2) es

structure Chunk where
  Q : Nat
  lo : Nat
  len : Nat
  s : Nat
  k : Nat

def chunkCheck (A C : Nat) (entry : Nat → Nat × Nat) (c : Chunk) : Bool :=
  walk A C c.Q c.len (c.lo + 1) ((List.range' c.s c.k).map entry)

def A4 : Nat := 20555644225817083652508762176252556301867322902653588194515587713000
def A6 : Nat := 35863572573072725712438997689722579989297270955836506038914807628765229483647299767251594888128395600

def Qbad : Nat := 922000114057852830
def Q29b : Nat := 15674001938983498110
def Q787 : Nat := 587711349675320102989400444802724115225082390560315736634930041277275195793926797047357491327110462658195324486047607003645301092965092456412595768353430843365413065818682917883304285583082671336687009563216918389800112386407484406460630913698814543629186115898642231481641279546576957597435648091657212688633258316137955056230

end Elkies31.PTable

namespace Elkies31.Cert.Stored
def oct (a b c d e f g h : Nat) : Tree :=
  .n (.n (.n (.b a) (.b b)) (.n (.b c) (.b d))) (.n (.n (.b e) (.b f)) (.n (.b g) (.b h)))
end Elkies31.Cert.Stored
