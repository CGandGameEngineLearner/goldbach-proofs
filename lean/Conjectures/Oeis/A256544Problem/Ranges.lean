import Conjectures.Oeis.A256544Problem.Grid

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad.Grid

def base (c l : Nat) : Vec :=
  ⟨-84*center c 1,84*center c 0,0,
   25*center c 0+50*(l/6:Nat),25*center c 1+50*(l % 6:Nat),25*center c 2⟩

def lift (w : Nat) : Vec :=
  let x : Int := (w/3:Nat)
  let y : Int := (w % 3:Nat)
  ⟨x,x+3*y,-2*x-3*y,7*x,7*x+3*y,4*x-3*y⟩

def baseResidue (c l s j : Nat) : Nat := ((sign s*obs (base c l).act j) % 2700).toNat
def stepResidue (w s j : Nat) : Nat := ((sign s*300*obs (lift w) j) % 2700).toNat
def res (c l s w j : Nat) := force j fun j => Nat.add (baseResidue c l s j) (stepResidue w s j)

structure Box where
  lo : Nat → Nat
  hi : Nat → Nat

def beginBox (c l caps s w : Nat) : Box :=
  let k := if Nat.beq s 0 then 0 else 15
  let m := if Nat.beq s 0 then 15 else 0
  ⟨fun jj => force jj fun j =>
    let u := take15 caps (Nat.add k j)
    Nat.add (Nat.sub 32768 u) (Nat.mod (Nat.add (Nat.add u 2516) (res c l s w j)) 2700),
   fun jj => force jj fun j =>
    let v := take15 caps (Nat.add m j)
    Nat.sub (Nat.add 1674 v) (Nat.mod (Nat.sub (Nat.add 6890 v) (res c l s w j)) 2700)⟩

def goal (s : Nat) := if Nat.beq s 0 then 49152 else 51852
def plus (x y z : Nat) := Nat.add (Nat.add x y) z
def Box.below (b : Box) (T j k : Nat) := Nat.sub T (Nat.add (b.hi j) (b.hi k))
def Box.above (b : Box) (T j k : Nat) := Nat.sub T (Nat.add (b.lo j) (b.lo k))

def lowerAxis (b : Box) (T i : Nat) :=
  let j := Nat.add (Nat.mul 2 i) 3
  Nat.max (b.lo i) (Nat.max (b.below T j (Nat.add j 6))
    (b.below T (Nat.add j 1) (Nat.add j 7)))
def upperAxis (b : Box) (T i : Nat) :=
  let j := Nat.add (Nat.mul 2 i) 3
  Nat.min (b.hi i) (Nat.min (b.above T j (Nat.add j 6))
    (b.above T (Nat.add j 1) (Nat.add j 7)))

def axes (b : Box) (T : Nat) : Box := ⟨fun i => force i (lowerAxis b T),fun i => force i (upperAxis b T)⟩

def centerBox (a : Box) (T : Nat) : Box :=
  ⟨fun ii => force ii fun i => Nat.max (a.lo i) (a.below T (Nat.mod (Nat.add i 1) 3) (Nat.mod (Nat.add i 2) 3)),
   fun ii => force ii fun i => Nat.min (a.hi i) (a.above T (Nat.mod (Nat.add i 1) 3) (Nat.mod (Nat.add i 2) 3))⟩

def leg (j : Nat) := Nat.div (Nat.mod (Nat.sub j 3) 6) 2
def other (j : Nat) := if Nat.ble j 8 then Nat.add j 6 else Nat.sub j 6

def closeBox (b a : Box) (T : Nat) : Box :=
  ⟨fun jj => force jj fun j =>
    if Nat.ble j 2 then a.lo j
    else Nat.max (b.lo j) (Nat.sub T (Nat.add (a.hi (leg j)) (b.hi (other j)))),
   fun jj => force jj fun j =>
    if Nat.ble j 2 then a.hi j
    else Nat.min (b.hi j) (Nat.sub T (Nat.add (a.lo (leg j)) (b.lo (other j))))⟩

def tight (b : Box) (T : Nat) := closeBox b (centerBox (axes b T) T) T

def Box.gap (b : Box) (i : Nat) := !(Nat.ble (b.lo i) (b.hi i))

def Box.fails (b : Box) (T i j k : Nat) :=
  !(Nat.ble (plus (b.lo i) (b.lo j) (b.lo k)) T &&
    Nat.ble T (plus (b.hi i) (b.hi j) (b.hi k)))

def Box.fix (b : Box) (i : Nat) : Box :=
  ⟨b.lo, fun jj => force jj fun j => if Nat.beq j i then b.lo i else b.hi j⟩

def Box.raise (b : Box) (i : Nat) : Box :=
  ⟨fun jj => force jj fun j => if Nat.beq j i then Nat.add (b.lo i) 2700 else b.lo j,b.hi⟩

def endAt (tbl i : Nat) := block 12 tbl i
def length (tbl l : Nat) := Nat.sub (endAt tbl (Nat.add l 1)) (endAt tbl l)
def serial (tbl l i : Nat) := Nat.add (endAt tbl l) i
def entry (tbl l i : Nat) := block 226 tbl (Nat.add 2 (serial tbl l i))
def polarity (e : Nat) := Nat.mul 4 (Nat.land 1 e)
def data (e : Nat) := Nat.shiftRight e 1

def Box.listed (b : Box) (s tbl l i : Nat) : Bool :=
  Nat.ble (Nat.add i 1) (length tbl l) &&
  (force (entry tbl l i) fun e =>
    Nat.beq (polarity e) s &&
    all (fun j => Nat.beq (b.lo j) (take15 (data e) j) && Nat.beq (b.lo j) (b.hi j)) 15)

def boundedRow (c s : Nat) (b : Box) (i : Nat) :=
  if Nat.ble i 16 then force i (rootCode c)
  else
    force (Nat.mod (Nat.sub i 17) 15) fun j =>
    let y := b.hi j
    if Nat.ble y 32767 then row s b.hi j else rootCode c 0

def walk (dict : Nat → Nat) (c l s tbl kids : Nat) : Nat → Box → Nat → Bool
  | 0, _, _ => false
  | n+1, b, cmd =>
    let T := goal s
    let u := tight b T
    if Nat.ble cmd 14 then b.gap cmd
    else if Nat.beq cmd 15 then b.fails T 0 1 2
    else if Nat.ble cmd 21 then
      let j := Nat.sub cmd 16
      b.fails T (Nat.div j 2) (Nat.add j 3) (Nat.add j 9)
    else if Nat.ble cmd 24 then (axes b T).gap (Nat.sub cmd 22)
    else if Nat.beq cmd 25 then (axes b T).fails T 0 1 2
    else if Nat.ble cmd 37 then u.listed s tbl l (Nat.sub cmd 26)
    else if Nat.ble cmd 4095 then conflict (boundedRow c s u) (dict (Nat.sub cmd 38))
    else
      let v := Nat.sub cmd 4096
      let j := Nat.mod v 9
      let a := Nat.mul 2 (Nat.div v 9)
      force j fun i =>
      (force (block 16 kids a) fun x => walk dict c l s tbl kids n (u.fix i) x) &&
      (force (block 16 kids (Nat.add a 1)) fun x => walk dict c l s tbl kids n (u.raise i) x)

def sweep (dict : Nat → Nat) (c l caps tbl roots kids : Nat) :=
  all (fun t =>
    let s := Nat.mul 4 (Nat.mod t 2)
    let w := Nat.div t 2
    force s fun i => force w fun j => force (block 16 roots t) fun r =>
    walk dict c l i tbl kids 10 (beginBox c l caps i j) r) 54

end Triad.Grid

namespace Triad.Grid

def inspect (dict : Nat → Nat) (c caps tbl roots kids : Nat) :=
  all (fun l =>
    force (block 864 roots l) fun r =>
    force (Nat.shiftRight kids (Nat.mul 16 (block 12 kids l))) fun k =>
    sweep dict c l caps tbl r k) 36

inductive Recorded (c tbl : Nat) : Prop
  | make (dict : Nat → Nat) (caps certs roots kids : Nat)
    (support : supports c caps certs=true)
    (check : inspect dict c caps tbl roots kids=true) : Recorded c tbl

end Triad.Grid

namespace Triad.Grid

def shiftH (flip : Bool) (c h : Int) : Int := if flip then -c-h else h

def alt (c l t h : Nat) : Nat :=
  let A := shiftH (!(Nat.beq t 3)) (center c 0) (h+(l/6:Nat) : Int)
  let B := shiftH (!(Nat.beq t 1)) (center c 1) (h+(l % 6:Nat) : Int)
  let D := shiftH (!(Nat.beq t 2)) (center c 2) h
  Nat.add (Nat.mul 6 ((A-D) % 6).toNat) ((B-D) % 6).toNat

def altD (c l d : Nat) := alt c l (Nat.add 1 (Nat.div d 3)) (Nat.mod d 3)
def axisD (d : Nat) := Nat.add 1 (Nat.div d 3)
def mark (book idx : Nat) := block 17 book idx
def whichL (z : Nat) := Nat.div z 2304
def whichD (z : Nat) := Nat.mod (Nat.div z 256) 9
def whichI (z : Nat) := Nat.mod (Nat.div z 16) 16
def whichJ (z : Nat) := Nat.mod z 16
def matchesAt (z l d i j : Nat) :=
  Nat.beq (whichL z) l && Nat.beq (whichD z) d &&
  Nat.beq (whichI z) i && Nat.beq (whichJ z) j

def certify (dict : Nat → Nat) (c tbl N book l d b i j key : Nat) :=
  if Nat.ble 12000 key then
    let idx := Nat.sub key 12000
    Nat.ble (Nat.add idx 1) N && (force (mark book idx) fun z => matchesAt z l d i j)
  else
    force (entry tbl l i) fun e =>
    force (entry tbl b j) fun f =>
    conflict (pairRow c (polarity e) (data e) (Nat.add (axisD d) (polarity f)) (data f)) (dict key)

def cascade (dict : Nat → Nat) (c tbl N book l d b proof : Nat) :=
  all (fun i =>
    all (fun j =>
      (Nat.beq b l && Nat.ble (Nat.add j 1) i) ||
      (force (block 14 proof (Nat.add (Nat.mul i (length tbl b)) j)) fun key =>
        certify dict c tbl N book l d b i j key)) (length tbl b)) (length tbl l)

def matchClass (dict : Nat → Nat) (c tbl N book l d mix : Nat) :=
  force (altD c l d) fun b =>
  Nat.ble (Nat.add b 1) l ||
  (force (Nat.shiftRight mix (Nat.mul 14 (block 14 mix (Nat.add (Nat.mul l 9) d)))) fun z =>
   cascade dict c tbl N book l d b z)

def matchesFor (dict : Nat → Nat) (c tbl N book mix : Nat) :=
  all (fun l => Nat.beq (length tbl l) 0 ||
    all (fun d => matchClass dict c tbl N book l d mix) 9) 36

inductive Matched (c tbl N book : Nat) : Prop
 | make (dict : Nat → Nat) (mix : Nat) (h : matchesFor dict c tbl N book mix=true) :
    Matched c tbl N book

end Triad.Grid

end A256544ProblemProof
