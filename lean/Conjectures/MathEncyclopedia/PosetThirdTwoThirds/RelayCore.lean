import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

namespace Balance.Relay

structure Rule where
  D : Nat
  W : Nat
  K : Nat

structure Cell where
  t : Nat
  a : Nat
  q : Nat
  z : Nat

def size (X : Nat) := Nat.land X 2047
def code (X i : Nat) := Nat.shiftRight X (Nat.add 11 (Nat.mul 102 i))
def get (X i : Nat) : Cell :=
  let k := code X i
  ⟨Nat.land k 134217727,Nat.land (Nat.shiftRight k 27) 134217727,
    Nat.land (Nat.shiftRight k 54) 134217727,Nat.land (Nat.shiftRight k 81) 2097151⟩

def mx (a b : Nat) := bif Nat.ble a b then b else a
def m1 (a : Nat) : Nat :=
  bif Nat.ble 3600000 a then 283200 else bif Nat.ble 3000000 a then 280800
  else bif Nat.ble 2400000 a then 277800 else 271800
def m2 (a : Nat) : Nat :=
  bif Nat.ble 6000000 a then 244200 else bif Nat.ble 4800000 a then 241800
  else bif Nat.ble 4200000 a then 238200 else bif Nat.ble 3600000 a then 234000 else 232200

def space (a b : Nat) :=
  let r := mx a b
  let s := Nat.add a b
  mx 400000 (mx (Nat.add (m1 r) (Nat.div (Nat.mul 938 r) 10000))
    (Nat.add (m2 s) (Nat.div (Nat.mul 735 s) 10000)))

def low (C : Rule) (j : Nat) :=
  mx (Nat.mul j 400000) (mx (Nat.sub (Nat.mul j 450000) 100000)
    (Nat.sub (Nat.mul j 600000) (Nat.mul C.D 2)))

def past (C : Rule) (j : Nat) (s : Cell) :=
  bif Nat.beq j 0 then 0 else mx s.t (low C (Nat.sub j 1))

def plane (C : Rule) (j y a w : Nat) :=
  bif Nat.beq j 0 then 0 else mx (low C j) (Nat.add y (space a w))

def mixture (z z' b p e n : Nat) :=
  Nat.ble 1 p &&
  Nat.ble (Nat.add (Nat.mul (Nat.add z b) n) (Nat.mul (Nat.add z e) p))
    (Nat.mul z' (Nat.add p n))

def price (j m v x y z z' : Nat) : Bool :=
  let p := Nat.mul (Nat.sub v (Nat.add x 405000)) 1000
  let c := Nat.mul (Nat.add y 546600) 1000
  let r := Nat.mul 497 v
  let u := Nat.mul (Nat.add y 578400) 1000
  let t := Nat.mul 772 v
  let b := Nat.mul (Nat.add y 631800) 1000
  bif Nat.beq m 0 then mixture z z' 0 p 600000 (Nat.mul (Nat.add x 405000) 1000)
  else (!Nat.beq j 0) &&
   (bif Nat.beq m 1 then mixture z z' 0 p 372000 c
    else bif Nat.beq m 2 then Nat.ble r u && mixture z z' 0 p 150600 (Nat.sub u r)
    else bif Nat.beq m 3 then Nat.ble t b && mixture z z' 0 p 46200 (Nat.sub b t)
    else bif Nat.beq m 4 then mixture z z' 150600 (Nat.sub r u) 372000 c
    else Nat.ble r u && mixture z z' 46200 (Nat.sub t b) 150600 (Nat.sub u r))

def accept (C : Rule) (Y d t a q : Nat) :=
  let s := get Y (Nat.sub d 1)
  Nat.ble 1 d && Nat.ble d (size Y) && Nat.ble s.t t && Nat.ble s.a a &&
    Nat.ble s.q q && Nat.ble s.z C.K

def skip (C : Rule) (j Y y : Nat) (s : Cell) (d : Nat) :=
  let x := mx (plane C j y s.a 600000) (Nat.add s.q 350000)
  Nat.beq j 0 || !(Nat.ble x (Nat.mul j 600000)) ||
   (accept C Y d x 600000 (mx x (Nat.add s.q 450000)) &&
    Nat.ble s.z (get Y (Nat.sub d 1)).z)

def segment (C : Rule) (j Y y : Nat) (s : Cell) (w v d m : Nat) :=
  let x := plane C j y s.a w
  !(Nat.ble x (Nat.mul j 600000)) ||
  !(Nat.ble (Nat.add x (space w 600000)) (Nat.mul (j+1) 600000)) ||
  (!(Nat.beq j 0) && Nat.ble v (Nat.add x 405000)) ||
  (accept C Y d x w x &&
    price j m v x y s.z (get Y (Nat.sub d 1)).z)

def routes (C : Rule) (j Y y : Nat) (s : Cell) : Nat → Nat → Nat → Bool
  | 0, w, _ => Nat.ble C.W w
  | n+1, w, P =>
    let v := Nat.land P 134217727
    let d := Nat.land (Nat.shiftRight P 27) 2047
    let m := Nat.land (Nat.shiftRight P 38) 7
    segment C j Y y s w v d m && routes C j Y y s n v (Nat.shiftRight P 41)

def rows (C : Rule) (j X Y : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, i, P =>
    let s := get X i
    let y := past C j s
    let a := Nat.land P 2047
    let b := Nat.land (Nat.shiftRight P 11) 63
    skip C j Y y s a && routes C j Y y s b 600000 (Nat.shiftRight P 17) &&
      rows C j X Y n (i+1) (Nat.shiftRight P (Nat.add 17 (Nat.mul b 41)))

def blocks (C : Rule) (j X Y : Nat) : List Nat → Nat → Bool
  | [], i => Nat.beq i (size X)
  | P::ps, i =>
    let n := Nat.land P 255
    rows C j X Y n i (Nat.shiftRight P 8) && blocks C j X Y ps (Nat.add i n)

def run (C : Rule) : List (Nat × List Nat) → Nat → Nat → Bool
  | [], j, _ => Nat.ble C.W (Nat.add (low C j) 405000)
  | (Y,ps)::l, j, X => blocks C j X Y ps 0 && run C l (j+1) Y

end Balance.Relay
