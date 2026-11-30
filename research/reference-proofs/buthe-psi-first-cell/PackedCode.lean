module
public import FastNumeric
public section
namespace ButheNumeric.Pack

abbrev B : Nat := 2^100
abbrev C : Nat := 2^60
abbrev S : Nat := 2^40
@[expose] def mask : Nat → Nat
  | 0 => 0
  | n+1 => (S-1)+B*mask n
@[expose] def encoded : List Nat→Nat
  | [] => 0
  | a::t => a+B*encoded t
@[expose] def digit (tag : Int) (d : Nat) : Nat :=
  if Fast.mu d=tag then 1000000000000/d else 0
@[expose] def word (tag : Int) : Nat→Nat→Nat
  | 0,_ => 0
  | n+1,a => digit tag a+B*word tag n (a+1)
@[expose] def extract (x m : Nat) : Nat := ((x >>> 60) &&& m)
@[expose] def part (x m l : Nat) : Nat := extract (x*l) m % (B-1)
@[expose] def multiplier (i : Nat) : Nat := C/i+1

end ButheNumeric.Pack
