import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Inverse
import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.Masks

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace Shards
abbrev Output := Nat × Nat × Nat

def foldWords (bits : Nat) : Nat → Nat → Nat
  | 0, v => v
  | k+1, v =>
    let s := bits <<< k
    foldWords bits k ((v >>> s) ||| (v &&& (pow2 s - 1)))

def expandWords (bits v : Nat) : Nat → Nat
  | 0 => v
  | k+1 =>
    let u := expandWords bits v k
    u + (u <<< (bits <<< k))

def project (p sel v : Nat) := foldWords (wide*p) 10 (sel &&& v)

def checkWords (p sel v y : Nat) : Bool :=
  decide (y < pow2 (wide*p)) &&
    (((expandWords (wide*p) y 10 ^^^ v) &&& sel) == 0)

def compute (a skip : Nat) : Output :=
  let c := unpack a
  let v := x c skip
  (pack (full c v skip >>> part), project p1 mark1 v, project p2 mark2 v)

def verify (a skip : Nat) (s : Output) : Bool :=
  let c := unpack a
  let v := x c skip
  let f := full c v skip
  (f &&& (pow2 size - 1) == unpack s.1 <<< part) &&
    (v &&& mask == v) &&
    checkWords p1 mark1 v s.2.1 && checkWords p2 mark2 v s.2.2

end Shards
