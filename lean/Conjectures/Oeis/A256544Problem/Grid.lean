
-- SPDX-License-Identifier: Apache-2.0
namespace A256544ProblemProof

/-! Arithmetic certificates for a bounded family of systems of linear
inequalities. Components are stored in base 2^48. -/
namespace Triad.Grid

structure Vec where
  a : Int
  b : Int
  c : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def Vec.atN (v : Vec) (i : Nat) : Int :=
  match i with
  | 0 => v.a
  | 1 => v.b
  | 2 => v.c
  | 3 => v.x
  | 4 => v.y
  | _ => v.z
def Vec.dot (v w : Vec) := v.a*w.a+v.b*w.b+v.c*w.c+v.x*w.x+v.y*w.y+v.z*w.z
def Vec.add (v w : Vec) : Vec := ⟨v.a+w.a,v.b+w.b,v.c+w.c,v.x+w.x,v.y+w.y,v.z+w.z⟩
def Vec.sub (v w : Vec) : Vec := ⟨v.a-w.a,v.b-w.b,v.c-w.c,v.x-w.x,v.y-w.y,v.z-w.z⟩
def Vec.sc (v : Vec) (k : Int) : Vec := ⟨k*v.a,k*v.b,k*v.c,k*v.x,k*v.y,k*v.z⟩
def Vec.nn : Vec := ⟨0,0,0,0,0,0⟩
def Vec.num (v : Vec) : Int :=
  v.a+281474976710656*(v.b+281474976710656*(v.c+281474976710656*(v.x+
    281474976710656*(v.y+281474976710656*v.z))))
def padding := (Vec.num ⟨1024,1024,1024,1024,1024,1024⟩).toNat
def e48 : Nat := 281474976710656
def e96 : Nat := 79228162514264337593543950336

def vecCode (n : Vec) := Nat.add e48 (Nat.mul e96 (n.num+padding).toNat)
def codeOf (n : Vec) (b : Int) := Nat.add (vecCode n) (b+16384).toNat

def force {α : Sort _} (v : Nat) (f : Nat → α) :=
  match v with
  | 0 => f 0
  | n+1 => f (n+1)

def weight (w : Nat) := Nat.land 1073741823 (Nat.shiftRight w 6)
def index (w : Nat) := Nat.land 63 w

def collect (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | i+1, w =>
    Nat.add (Nat.mul (weight w) (f (index w))) (collect f i (Nat.shiftRight w 36))

def test (z : Nat) : Bool :=
  let w := Nat.mod (Nat.div z e48) e48
  Nat.beq (Nat.div z e96) (Nat.mul padding w) &&
  Nat.ble (Nat.add (Nat.mod z e48) 1) (Nat.mul 16384 w)

def conflict (f : Nat → Nat) (prf : Nat) :=
  force prf fun p => force (collect f 7 p) test

def upper (f : Nat → Nat) (p extra : Nat) :=
  force (Nat.add (collect f 6 p)
    (Nat.mul (Nat.land (Nat.shiftRight p 216) 1073741823) extra)) test

end Triad.Grid

namespace Triad.Grid

def Vec.mirror (v : Vec) (s : Nat) : Vec :=
  let x := if s % 2=0 then (1:Int) else -1
  let y := if s % 4<2 then (1:Int) else -1
  ⟨v.a,v.b,v.c,x*y*v.x,y*v.y,x*v.z⟩

def Vec.act (v : Vec) : Vec :=
  ⟨v.a+4*v.b+4*v.c+2*v.x-v.y-v.z,
   v.b+4*v.a+4*v.c+2*v.y-v.z-v.x,
   v.c+4*v.a+4*v.b+2*v.z-v.x-v.y,
   16*v.a-8*v.b-8*v.c+5*v.x+2*v.y+2*v.z,
   16*v.b-8*v.a-8*v.c+5*v.y+2*v.z+2*v.x,
   16*v.c-8*v.a-8*v.b+5*v.z+2*v.x+2*v.y⟩

def Vec.pull (v : Vec) : Vec :=
  ⟨v.a+4*v.b+4*v.c+16*v.x-8*v.y-8*v.z,
   v.b+4*v.a+4*v.c+16*v.y-8*v.z-8*v.x,
   v.c+4*v.a+4*v.b+16*v.z-8*v.x-8*v.y,
   2*v.a-v.b-v.c+5*v.x+2*v.y+2*v.z,
   2*v.b-v.a-v.c+5*v.y+2*v.z+2*v.x,
   2*v.c-v.a-v.b+5*v.z+2*v.x+2*v.y⟩

def coeff : Nat → Vec
  | 0 => ⟨25,0,0,0,0,0⟩
  | 1 => ⟨0,25,0,0,0,0⟩
  | 2 => ⟨0,0,25,0,0,0⟩
  | 3 => ⟨0,9,16,6,0,0⟩
  | 4 => ⟨0,9,16,-6,0,0⟩
  | 5 => ⟨16,0,9,0,6,0⟩
  | 6 => ⟨16,0,9,0,-6,0⟩
  | 7 => ⟨9,16,0,0,0,6⟩
  | 8 => ⟨9,16,0,0,0,-6⟩
  | 9 => ⟨0,16,9,-6,0,0⟩
  | 10 => ⟨0,16,9,6,0,0⟩
  | 11 => ⟨9,0,16,0,-6,0⟩
  | 12 => ⟨9,0,16,0,6,0⟩
  | 13 => ⟨16,9,0,0,0,-6⟩
  | 14 => ⟨16,9,0,0,0,6⟩
  | 15 => ⟨25,25,25,0,0,0⟩
  | _ => ⟨-25,-25,-25,0,0,0⟩

def sign (s : Nat) : Int := if s<4 then 1 else -1

def normal (s j : Nat) := (((coeff j).pull.mirror s).sc (sign s))
def obs (v : Vec) (j : Nat) := (coeff j).dot v

def field (c i : Nat) : Nat := Nat.land 63 (Nat.shiftRight c (Nat.mul 6 i))
def center (c i : Nat) : Int := (field c i:Int)-32
def rootCost (c j : Nat) : Int :=
  if j<3 then 0 else if j<9 then 6*center c ((j-3)/2) else
  if j<15 then -6*center c ((j-9)/2) else if j=15 then -114 else 186

def rootCode (c j : Nat) := codeOf (coeff j) (rootCost c j)
def rootRow (c i : Nat) := force (Nat.mod i 17) (rootCode c)

def take15 (q i : Nat) := Nat.land 32767 (Nat.shiftRight q (Nat.mul 15 i))
def read15 (q i : Nat) : Int := (take15 q i:Int)-16384

def vecCodes (s j : Nat) := vecCode (normal s j)

def row (s : Nat) (cost : Nat → Nat) (j : Nat) :=
  force s fun a => force j fun i => Nat.add (vecCodes a i) (cost i)

def single (c s : Nat) (cost : Nat → Nat) (j : Nat) :=
  if Nat.ble j 16 then force j (rootCode c)
  else row s cost (Nat.mod (Nat.sub j 17) 15)
def pairRow (c s p t q : Nat) (j : Nat) :=
  if Nat.ble j 31 then single c s (take15 p) j
  else row t (take15 q) (Nat.mod (Nat.sub j 32) 15)

def block (w z i : Nat) :=
  Nat.land (Nat.sub (Nat.shiftLeft 1 w) 1) (Nat.shiftRight z (Nat.mul w i))
def all (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && all f n

def supports (c caps certs : Nat) :=
  all (fun j =>
    let s := if j<15 then 0 else 4
    let b := read15 caps j
    upper (rootRow c) (block 246 certs j) (codeOf (normal s (j % 15)) (-b-1))) 30

end Triad.Grid

end A256544ProblemProof
