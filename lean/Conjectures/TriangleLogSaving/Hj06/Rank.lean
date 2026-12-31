import Mathlib.Data.Nat.Basic

namespace H6

def stripe : Nat → Nat
  | 0 => 0
  | n+1 => Nat.lor (Nat.shiftLeft (stripe n) 128) 1

def cut : Nat := 340282366920938463463374607431768211455

def low (x : Nat) := Nat.xor x (Nat.land x (Nat.sub x 1))

def hits (i x : Nat) := Nat.land (Nat.shiftRight x i) (stripe 127)

def pivot (x c : Nat) := Nat.land (Nat.div x (low c)) cut

def step (i x : Nat) :=
  let c := hits i x
  Nat.xor x (Nat.mul c (pivot x c))

def rank : Nat → Nat → Bool
  | 0, _ => true
  | i+1, x => bif Nat.beq (hits i x) 0 then false else rank i (step i x)

end H6
