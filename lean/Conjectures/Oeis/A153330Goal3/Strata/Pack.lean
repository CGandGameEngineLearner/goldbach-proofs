
-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Packed
def force {α : Sort _} (x : Nat) (f : Nat → α) :=
  match x with
  | 0 => f 0
  | n+1 => f (n+1)

def rep (w n x : Nat) := (((1 <<< (w*n)) - 1) / ((1 <<< w) - 1)) * x
def ones (w n : Nat) := rep w n 1
def rot (w n x j : Nat) :=
  (x >>> (w*j)) ||| ((x &&& ((1 <<< (w*j)) - 1)) <<< (w * (n-j)))

def sliceMask (w k i : Nat) :=
  rep (2*w*(1 <<< i)) ((1 <<< k) >>> i) ((1 <<< (w*(1 <<< i))) - 1)

def spread (w k : Nat) : Nat → Nat → Nat
  | 0, x => x
  | i+1, x => spread w k i ((x ||| (x <<< (w*(1 <<< i)))) &&& sliceMask w k i)

def weave (w k a b : Nat) :=
  spread w k k a ||| (spread w k k b <<< w)

end Strata.Packed

namespace Strata.Term
open Strata.Packed
def W := 32
def guard := 1 <<< 20
def inner := 1 <<< 22
def band (k : Nat) := 1 <<< k
def data : Nat → Nat
  | 0 => 0x37
  | 1 => 0x3800370000
  | 2 => 0x6800370000003800510000006000480000
  | 3 => 0x8e0040000000380079000000ad0048000000c5003700000039008a0000006000680000006800390000004000510000007f00530000
  | _ => 0x139004c00000038008d000000d0004800000104003a0000003b00c30000006200680000006e0039000000440051000000b100530000008e0046000000380079000000ad004a000000dd003a0000003b00ce00000085007f00000068003a0000004000560000007f006a0000011400400000003d00880000013e004f000000c5003700000039008a0000006000b70000007600410000006b005d00000095005a0000
def cut (u r : Nat) := (data u >>> (16*r)) &&& 65535
def m (u : Nat) := 3^(min 4 u)
def rho (u r : Nat) := 41*r % m u
def om (u r : Nat) := 41*(3*r+1) % m (u+1)

def inv3 (k : Nat) := ((if k % 2 == 0 then 2 else 1) * band k + 1) / 3
def off (k u : Nat) :=
  (((3^(u+1)+1)/2) * (inv3 k)^(u+1)) % band k


def adjust (k x base sub : Nat) :=
  let n := band k
  let top := rep W n inner
  let t := ((x + rep W n (inner-base)) &&& top) >>> 22
  let a := t * (inner-1)
  (rep W n (base-sub) + ((x &&& a) - t * base))

def tau : Nat → Nat → Nat → Nat → Nat
  | 0, _, q, r => cut q r
  | k+1, u, q, r =>
    let a := force (rho q r) (fun j => tau k u q j)
    let b := force (u+1) fun v => force (min 4 (q+1)) fun h => force (om q r) fun j => tau k v h j
    let e := adjust k (a <<< 1) (cut q r) 0
    let o := ((b * 341) >>> 9) &&& rep W (band k) (inner-1)
    let o' := adjust k o (cut q r + 16) 16
    weave W k e (rot W (band k) o' (off k u))

def lookup (u r : Nat) :=
  force u fun a => force (min 1 u) fun q => force (r % m q) fun b => tau 14 a q b
end Strata.Term

end A153330Goal3Proof
