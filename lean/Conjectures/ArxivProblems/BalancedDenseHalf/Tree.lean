import Conjectures.ArxivProblems.BalancedDenseHalf.Forms

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

def part (v pos len : Nat) : Nat := Nat.mod (Nat.shiftRight v pos) (Nat.shiftLeft 1 len)

structure Cell where
  low : Nat → Nat
  high : Nat → Nat

def cell (lo hi : Nat) : Cell :=
  ⟨fun i => part lo (Nat.mul 20 i) 20,fun i => part hi (Nat.mul 20 i) 20⟩

def Cell.mid (b : Cell) (i : Nat) := Nat.add (b.low i) (b.high i)
def Cell.rad (b : Cell) (i : Nat) := Nat.sub (b.high i) (b.low i)

def Cell.set (b : Cell) (j n : Nat) : Cell :=
  let i := Nat.div j 2
  if Nat.beq (Nat.mod j 2) 0 then
    ⟨fun k => if Nat.beq k i then n else b.low k,b.high⟩
  else ⟨b.low,fun k => if Nat.beq k i then n else b.high k⟩

def Cell.input (b : Cell) (t i : Nat) : Jet :=
  if Nat.blt i 10 then Jet.box i (b.mid i) (b.rad i)
  else if Nat.beq i 10 then (Jet.val (part t 0 15)).minus (Jet.val 10000)
  else if Nat.beq i 11 then (Jet.val (part t 15 15)).minus (Jet.val 10000)
  else Jet.val (Nat.shiftRight t 30)

def rowTerm (mask : Nat) (b : Cell) (i t kind : Nat) : Packed :=
  if Nat.ble 128 i then
    if Nat.blt i 148 && Nat.ble kind 21 then
      let p := Packed.bound (Nat.sub i 128)
      if Nat.ble kind 1 then p else p.mul (Packed.bound (Nat.sub kind 2))
    else Packed.num 0
  else if Nat.beq (part mask i 1) 1 then
    let a := (formula i).apply (b.input t)
    if Nat.beq kind 0 then a.affine else
    if Nat.beq kind 1 then a.quad else
    if Nat.ble kind 21 then a.cross (Nat.sub kind 2) else Packed.num 0
  else Packed.num 0

def termAt (mask : Nat) (b : Cell) (bits w : Nat) : Packed :=
  let i := part w 1 8
  let g := part w 9 5
  let k := part w 14 9
  let x := part w 23 bits
  let t := if Nat.beq (Nat.mod w 2) 0 then 0 else part w (Nat.add 23 bits) 44
  (rowTerm mask b i t g).scale (Nat.shiftLeft x k)

def weights (mask : Nat) (b : Cell) (bits : Nat) : Nat → Nat → Packed
  | 0, _ => Packed.num 0
  | n+1, w =>
    if Nat.beq w 0 then Packed.num 0 else
    let d := Nat.add (Nat.add 23 bits) (Nat.mul 44 (Nat.mod w 2))
    (termAt mask b bits w).plus (weights mask b bits n (Nat.shiftRight w d))

def lineEntry (bits v j : Nat) : Packed :=
  let c := Nat.div (Nat.mod v (Nat.shiftLeft 1 bits)) 2
  let u := if Nat.beq j 0 then Packed.num c
    else if Nat.ble j 10 then (Packed.var (Nat.sub j 1)).scale c else Packed.num 0
  if Nat.beq (Nat.mod v 2) 0 then u else u.flip

def line (bits : Nat) : Nat → Nat → Nat → Packed
  | 0, _, _ => Packed.num 0
  | n+1, v, j => (lineEntry bits v j).plus
      (line bits n (Nat.shiftRight v bits) (Nat.add j 1))

def squares (bits : Nat) : Nat → Nat → Packed
  | 0, _ => Packed.num 0
  | n+1, v =>
    let l := line bits (n+1) v (Nat.sub 10 n)
    (l.mul l).plus (squares bits n (Nat.shiftRight v (Nat.mul bits (n+1))))

def psdCheck (mask : Nat) (b : Cell) (v : Nat) : Bool :=
  let k := part v 0 9
  let s := part v 9 9
  let d := part v 18 6
  let bits := part v 24 6
  let body := Nat.shiftRight v 30
  let w := weights mask b bits 120 (Nat.shiftRight body (Nat.mul 66 d))
  let q := (squares d 11 body).scale (Nat.shiftLeft 1 (Nat.mul 2 s))
  let r := Nat.shiftLeft 1 k
  ((w.plus q).plus (Packed.num (Nat.mul 128 r))).check r

def cutTarget (b : Cell) (j val : Nat) (w : Packed) : Packed :=
  if Nat.blt j 20 then
    let i := Nat.div j 2
    let h := b.rad i
    let z := b.mid i
    let a := (Packed.num val).plus
      (((Packed.num z).plus ((Packed.var i).scale h)).flip)
    (w.scale h).plus ((if Nat.beq (Nat.mod j 2) 0 then a else a.flip).scale
      (Nat.shiftLeft 1 256))
  else w

def cutCheck (mask : Nat) (b : Cell) (v : Nat) : Bool :=
  let j := part v 0 5
  let val := part v 5 20
  let x := part v 25 9
  let r := Nat.shiftLeft 1 (part v 34 9)
  let bits := part v 43 6
  let w := weights mask b bits 120 (Nat.shiftRight v 49)
  Nat.ble 128 x && Nat.beq (Nat.mod val 2) 0 &&
   ((cutTarget b j val w).plus (Packed.num (Nat.mul x r))).check r


end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

def Cell.shrink (b : Cell) (v : Nat) : Cell :=
  let j := part v 0 5
  if Nat.blt j 20 then b.set j (part v 6 19)
  else ⟨fun _ => 1, fun _ => 0⟩

def Cell.applyCuts (b : Cell) (cuts : List Nat) : Cell :=
  cuts.foldl Cell.shrink b

def Cell.dead (b : Cell) : Bool :=
  (List.range 10).any fun i => Nat.blt (b.high i) (b.low i)

def Cell.agrees (x y : Cell) : Bool :=
  (List.range 10).all fun i =>
    Nat.beq (x.low i) (y.low i) && Nat.beq (x.high i) (y.high i)

def Cell.left (b : Cell) (i a : Nat) := b.set (Nat.add (Nat.mul 2 i) 1) a
def Cell.right (b : Cell) (i a : Nat) := b.set (Nat.mul 2 i) a

inductive Tree where
  | leaf : Nat → Tree
  | clip : List Nat → Tree → Tree
  | split : Nat → Nat → Tree → Tree → Tree

def Tree.check (mask : Nat) : Tree → Cell → Bool
  | .leaf v, b =>
    if Nat.beq v 0 then b.dead else psdCheck mask b v
  | .clip cuts t, b =>
    cuts.all (cutCheck mask b) && t.check mask (b.applyCuts cuts)
  | .split i a t u, b =>
    Nat.blt i 10 && t.check mask (b.left i a) && u.check mask (b.right i a)

def linkChecks (mask : Nat) (dest : Cell) : List (List Nat) → Cell → Bool
  | [], b => b.agrees dest
  | cuts :: l, b => cuts.all (cutCheck mask b) && linkChecks mask dest l (b.applyCuts cuts)

inductive Refuted (mask : Nat) : Cell → Prop where
  | ofTree {b : Cell} (t : Tree) (h : t.check mask b = true) : Refuted mask b
  | ofClip {b c : Cell} (cuts : List (List Nat))
      (p : Refuted mask c) (h : linkChecks mask c cuts b = true) : Refuted mask b
  | ofSplit {b c d : Cell} (i a : Nat) (p : Refuted mask c) (q : Refuted mask d)
      (h : (Nat.blt i 10 && (b.left i a).agrees c && (b.right i a).agrees d) = true) :
      Refuted mask b


end BDH
