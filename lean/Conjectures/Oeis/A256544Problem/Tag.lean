import Conjectures.Oeis.A256544Problem.Ranges

-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

namespace Triad.Grid

structure Trio where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq, Repr

def Trio.perm (u : Trio) : Nat → Trio
  | 0 => u
  | 1 => ⟨u.a,u.c,u.b⟩
  | 2 => ⟨u.b,u.c,u.a⟩
  | 3 => ⟨u.b,u.a,u.c⟩
  | 4 => ⟨u.c,u.a,u.b⟩
  | _ => ⟨u.c,u.b,u.a⟩

def Trio.flip (u : Trio) : Nat → Trio
  | 0 => u
  | 1 => ⟨-u.a,u.b,-u.c⟩
  | 2 => ⟨-u.a,-u.b,u.c⟩
  | _ => ⟨u.a,-u.b,-u.c⟩

def Trio.turn (u : Trio) (p : Nat) :=
  let v := u.perm p
  if Nat.beq (Nat.mod p 2) 0 then v else ⟨-v.a,-v.b,-v.c⟩

def Trio.stage (u : Trio) (p g : Nat) := (u.perm p).flip g
def Trio.nth (u : Trio) : Nat → Int
  | 0 => u.a
  | 1 => u.b
  | _ => u.c

def Vec.diag (v : Vec) : Trio := ⟨v.a,v.b,v.c⟩
def Vec.off (v : Vec) : Trio := ⟨v.x,v.y,v.z⟩
def Vec.two (u w : Trio) : Vec := ⟨u.a,u.b,u.c,w.a,w.b,w.c⟩
def Vec.stage (v : Vec) (p g : Nat) :=
  two (v.diag.perm p) (v.off.stage p g)

def permAxis (p t : Nat) : Nat :=
  if Nat.beq t 0 then 0 else
  match p with
  | 0 => t
  | 1 => if Nat.beq t 1 then 2 else if Nat.beq t 2 then 1 else 3
  | 2 => if Nat.beq t 1 then 3 else if Nat.beq t 2 then 1 else 2
  | 3 => if Nat.beq t 1 then 3 else if Nat.beq t 2 then 2 else 1
  | 4 => if Nat.beq t 1 then 2 else if Nat.beq t 2 then 3 else 1
  | _ => if Nat.beq t 1 then 1 else if Nat.beq t 2 then 3 else 2

def orient (p g t : Nat) := Nat.xor g (permAxis p t)

structure Arrow where
  t : Nat
  s : Int
  D : Vec
  dst : Trio
  deriving DecidableEq, Repr

def Arrow.stage (e : Arrow) (p g : Nat) : Arrow :=
  ⟨orient p g e.t,e.s,e.D.stage p g,e.dst.turn p⟩

structure Tile where
  c : Trio
  u : Arrow
  v : Arrow
  deriving DecidableEq, Repr

def Tile.stage (Z : Tile) (p g : Nat) : Tile :=
  ⟨Z.c.turn p,Z.u.stage p g,Z.v.stage p g⟩
def Tile.swap (Z : Tile) : Tile := ⟨Z.c,Z.v,Z.u⟩

def rootTrio (c : Nat) : Trio := ⟨center c 0,center c 1,center c 2⟩
def fromVec (q : Nat → Int) (t : Nat) (s : Int) : Vec :=
  let a : Trio := ⟨s*q 0/25,s*q 1/25,s*q 2/25⟩
  let b : Trio := ⟨s*(q 3-q 4)/12,s*(q 5-q 6)/12,s*(q 7-q 8)/12⟩
  Vec.two a (b.flip t)
def moveCost (q : Nat → Int) (i j k : Nat) :=
  (25*(q i+q (i+1))-18*q j-32*q k)/2700
def fromCost (q : Nat → Int) : Trio :=
  ⟨moveCost q 3 1 2,moveCost q 5 2 0,moveCost q 7 0 1⟩
def edge (t e : Nat) : Arrow :=
  let s := sign (polarity e)
  let q := read15 (data e)
  ⟨t,s,fromVec q t s,fromCost q⟩
def startMod (c l h : Nat) : Trio :=
  ⟨(center c 0+2*((h:Int)+(l/6:Nat))) % 3,(center c 1+2*((h:Int)+(l % 6:Nat))) % 3,
   (center c 2+2*(h:Int)) % 3⟩

def takePair {α : Sort _} (c tbl z : Nat) (f : Trio → Tile → α) :=
  force (whichL z) fun l => force (whichD z) fun d =>
  force (entry tbl l (whichI z)) fun e =>
  force (entry tbl (altD c l d) (whichJ z)) fun u =>
  force (axisD d) fun t =>
  f (startMod c l (Nat.mod d 3)) ⟨rootTrio c,edge 0 e,edge t u⟩

def leg3 (s d x h : Int) := 139+x+277*d+100019*s+2143111*(h % 3)
def factors (s : Int) (D : Vec) (h : Trio) : Trio :=
  ⟨leg3 s D.a D.x h.a,leg3 s D.b D.y h.b,leg3 s D.c D.z h.c⟩

def Arrow.triple (e : Arrow) (h : Trio) :=
  factors e.s (e.D.stage 0 e.t) (h.flip e.t)

def Trio.prod (u : Trio) := u.a*u.b*u.c
def Trio.num (u : Trio) := u.a+10000019*(u.b+10000019*u.c)
def key3 (h : Trio) (e : Arrow) := (e.triple h).prod

def backwards (s : Int) (d : Vec) : Vec :=
  let y := d.act
  ⟨-s*y.a/9,-s*y.b/9,-s*y.c/9,-s*y.x/9,-s*y.y/9,-s*y.z/9⟩
def backMod (s : Int) (d : Vec) (h : Trio) : Trio :=
  ⟨s*(h.a-(d.x+2*d.a)/9) % 3,s*(h.b-(d.y+2*d.b)/9) % 3,s*(h.c-(d.z+2*d.c)/9) % 3⟩
def Arrow.backTriple (e : Arrow) (h : Trio) :=
  let d := e.D.stage 0 e.t
  factors e.s (backwards e.s d) (backMod e.s d (h.flip e.t))
def reverse3 (h : Trio) (e : Arrow) := (e.backTriple h).prod

def transport : Nat → Nat
  | 0 => 3
  | 3 => 0
  | t => t

def preAxis (post : Bool) (e : Arrow) := if post then transport e.t else e.t
def Tile.order (Z : Tile) (post : Bool) :=
  if Nat.ble (preAxis post Z.u) (preAxis post Z.v) then Z else Z.swap

def epsilon (t : Nat) : Trio := Trio.flip ⟨1,1,1⟩ t
def meansY (t : Nat) : Bool := Nat.beq t 0 || Nat.beq t 3

def uv (post : Bool) (c : Int) (e : Arrow) (t : Nat) : Int × Int :=
  let m := epsilon (transport t)
  let D := e.D
  if post then
    (m.b*(25*(D.b-D.a)+75*m.a*c),m.c*(25*(D.c-D.a)+75*m.a*c))
  else
    let ν : Int := if Nat.ble t 1 then -1 else 1
    let I := (18+21*m.a)*c
    let J := (-18+21*m.a)*c
    if meansY t then
      let r := 6*ν*D.y
      let x := 16*D.c+9*D.a-r
      let w := 54*e.s*e.dst.b
      (m.b*(25*D.b-x+I+w),m.c*(9*D.c+16*D.a+r-x+J+2*w))
    else
      let r := 6*ν*D.z
      let x := 9*D.a+16*D.b+r
      let w := 54*e.s*e.dst.c
      (m.b*(16*D.a+9*D.b-r-x+I-2*w),m.c*(25*D.c-x+J-w))

def diff25 (t : Nat) (d : Trio) :=
  (if meansY t then d.c-d.a else d.a-d.b) % 25

def push (x y : Int) := 17431*x+y
def Tile.key (Z : Tile) (post : Bool) : Int :=
  let a := Z.u
  let b := Z.v
  force (preAxis post a) fun i =>
  force (preAxis post b) fun j =>
    let x := uv post Z.c.a a i
    let y := uv post Z.c.a b j
    let z := push (push (push (push (i:Int) a.s) (x.1 % 375)) (x.2 % 375)) (diff25 i a.dst)
    push (push (push (push (push z j) b.s) (y.1-x.1)) (y.2-x.2)) (diff25 j b.dst)

def firstP : Nat → Nat
  | 0 | 1 => 0
  | 2 | 3 => 3
  | _ => 4

def firstG : Nat → Nat
  | 0 | 3 | 4 => 0
  | _ => 1

end Triad.Grid

end A256544ProblemProof
