import Mathlib.Data.Nat.Basic

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH
def stride : Nat := 320
def mark : Nat → Nat
  | 0 => 1
  | 1 => 4
  | 2 => 13
  | 3 => 28
  | 4 => 33
  | 5 => 47
  | 6 => 54
  | 7 => 64
  | 8 => 70
  | _ => 72
def sid (i : Nat) := Nat.shiftLeft 1 (stride * mark i)

structure Jet where
  z : Nat
  y : Nat
  l : Nat
  m : Nat
  j : Nat
  k : Nat
  a : Nat
  b : Nat
  r : Nat
  u : Nat
  v : Nat
  w : Nat
def Jet.box (i z h : Nat) : Jet :=
  ⟨z,
    0,
    (Nat.mul h (sid i)),
    0,
    0,
    0,
    h,
    0,
    0,
    (Nat.mul (Nat.mul h (sid i)) (sid i)),
    0,
    0⟩
def Jet.plus (x y : Jet) : Jet :=
  ⟨(Nat.add x.z y.z),
    (Nat.add x.y y.y),
    (Nat.add x.l y.l),
    (Nat.add x.m y.m),
    (Nat.add x.j y.j),
    (Nat.add x.k y.k),
    (Nat.add x.a y.a),
    (Nat.add x.b y.b),
    (Nat.add x.r y.r),
    (Nat.add x.u y.u),
    (Nat.add x.v y.v),
    (Nat.add x.w y.w)⟩
def Jet.minus (x y : Jet) : Jet :=
  ⟨(Nat.add x.z y.y),
    (Nat.add x.y y.z),
    (Nat.add x.l y.m),
    (Nat.add x.m y.l),
    (Nat.add x.j y.k),
    (Nat.add x.k y.j),
    (Nat.add x.a y.a),
    (Nat.add x.b y.b),
    (Nat.add x.r y.r),
    (Nat.add x.u y.u),
    (Nat.add x.v y.v),
    (Nat.add x.w y.w)⟩
def Jet.scale (x : Jet) (c : Nat) : Jet :=
  ⟨(Nat.mul x.z c),
    (Nat.mul x.y c),
    (Nat.mul x.l c),
    (Nat.mul x.m c),
    (Nat.mul x.j c),
    (Nat.mul x.k c),
    (Nat.mul x.a c),
    (Nat.mul x.b c),
    (Nat.mul x.r c),
    (Nat.mul x.u c),
    (Nat.mul x.v c),
    (Nat.mul x.w c)⟩
def Jet.mul (x y : Jet) : Jet :=
  let f := (Nat.add (Nat.sub x.z x.y) (Nat.sub x.y x.z))
  let g := (Nat.add (Nat.sub y.z y.y) (Nat.sub y.y y.z))
  let s := (Nat.add (Nat.add (Nat.add f x.a) x.b) x.r)
  let t := (Nat.add (Nat.add g y.a) y.b)
  ⟨(Nat.add (Nat.mul x.z y.z) (Nat.mul x.y y.y)),
    (Nat.add (Nat.mul x.z y.y) (Nat.mul x.y y.z)),
    (Nat.add (Nat.add (Nat.add (Nat.mul x.z y.l) (Nat.mul x.y y.m)) (Nat.mul x.l y.z)) (Nat.mul x.m y.y)),
    (Nat.add (Nat.add (Nat.add (Nat.mul x.z y.m) (Nat.mul x.y y.l)) (Nat.mul x.l y.y)) (Nat.mul x.m y.z)),
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul x.z y.j) (Nat.mul x.y y.k)) (Nat.mul x.l y.l)) (Nat.mul x.m y.m)) (Nat.mul x.j y.z)) (Nat.mul x.k y.y)),
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul x.z y.k) (Nat.mul x.y y.j)) (Nat.mul x.l y.m)) (Nat.mul x.m y.l)) (Nat.mul x.j y.y)) (Nat.mul x.k y.z)),
    (Nat.add (Nat.mul x.a g) (Nat.mul f y.a)),
    (Nat.add (Nat.add (Nat.mul x.b g) (Nat.mul f y.b)) (Nat.mul x.a y.a)),
    (Nat.add (Nat.add (Nat.add (Nat.mul x.r t) (Nat.mul s y.r)) (Nat.mul (Nat.add x.a x.b) y.b)) (Nat.mul x.b y.a)),
    (Nat.add (Nat.mul x.u g) (Nat.mul f y.u)),
    (Nat.add (Nat.add (Nat.add (Nat.mul x.v g) (Nat.mul f y.v)) (Nat.mul x.u y.a)) (Nat.mul x.a y.u)),
    (Nat.add (Nat.add (Nat.add (Nat.mul x.w t) (Nat.mul s y.w)) (Nat.mul (Nat.add x.a x.b) y.v)) (Nat.mul x.v y.a))⟩

def Jet.val (z : Nat) : Jet := ⟨z,0,0,0,0,0,0,0,0,0,0,0⟩
def Jet.flip (x : Jet) : Jet := ⟨x.y,x.z,x.m,x.l,x.k,x.j,x.a,x.b,x.r,x.u,x.v,x.w⟩

structure Packed where
  u : Nat
  v : Nat
  n : Nat

def Packed.plus (x y : Packed) : Packed :=
  ⟨Nat.add x.u y.u, Nat.add x.v y.v, Nat.add x.n y.n⟩

def Packed.scale (x : Packed) (k : Nat) : Packed :=
  ⟨Nat.mul x.u k, Nat.mul x.v k, Nat.mul x.n k⟩

def Packed.flip (x : Packed) : Packed := ⟨x.v,x.u,x.n⟩

def Packed.mul (x y : Packed) : Packed :=
  ⟨Nat.add (Nat.mul x.u y.u) (Nat.mul x.v y.v),
   Nat.add (Nat.mul x.u y.v) (Nat.mul x.v y.u),
   Nat.mul x.n y.n⟩

def Packed.num (n : Nat) : Packed := ⟨n,0,n⟩
def Packed.var (i : Nat) : Packed := ⟨sid i,0,1⟩
def Packed.bound (i : Nat) : Packed :=
  if Nat.ble 10 i then ⟨Nat.add 1 (sid (Nat.sub i 10)),0,2⟩ else ⟨1,sid i,2⟩

def Jet.affine (x : Jet) : Packed :=
  let z := Nat.add x.z (Nat.add x.b x.r)
  ⟨Nat.add z x.l,Nat.add x.y x.m,Nat.add (Nat.add z x.y) x.a⟩

def Jet.quad (x : Jet) : Packed :=
  ⟨Nat.add (Nat.mul 2 (Nat.add x.z (Nat.add x.l x.j))) x.w,
   Nat.mul 2 (Nat.add x.y (Nat.add x.m x.k)),
   Nat.mul 2 (Nat.add (Nat.add x.z x.y) (Nat.add x.a (Nat.add x.b x.r)))⟩

def Jet.cross (x : Jet) (i : Nat) : Packed :=
  let a := Nat.add x.z x.l
  let b := Nat.add x.y x.m
  let k := sid (Nat.div i 2)
  let h := Nat.beq (Nat.mod i 2) 0
  let u := Nat.mul k (if h then a else b)
  let v := Nat.mul k (if h then b else a)
  ⟨Nat.add (Nat.mul 2 (Nat.add (Nat.add a x.j) (Nat.add u x.w))) x.v,
   Nat.mul 2 (Nat.add (Nat.add b x.k) v),
   Nat.mul 4 (Nat.add (Nat.add x.z x.y) (Nat.add x.a (Nat.add x.b x.r)))⟩

def base : Nat := 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576
def halfBase : Nat := 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468288
def rept : Nat := (base ^ 145 - 1) / (base - 1)
def highBits : Nat := halfBase * rept

def Packed.check (x : Packed) (r : Nat) : Bool :=
  let off := Nat.mul (Nat.add halfBase r) rept
  Nat.blt (Nat.add x.n r) halfBase &&
  Nat.beq ((Nat.sub (Nat.add off x.u) x.v) &&& highBits) highBits &&
  Nat.beq ((Nat.sub (Nat.add off x.v) x.u) &&& highBits) highBits

end BDH
