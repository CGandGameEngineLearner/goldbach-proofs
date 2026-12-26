import Conjectures.TriangleLogSaving.Oj02.Weights

namespace OJ.Pack
open Alg

def base : ℕ := 2^56
def permit (m : ℕ) := slots.filter (fun i => keep i m)
def coeff (m : ℕ) := ((permit m).map (fun i => base ^ weight i)).sum

def push (f : ℕ → ℕ) (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | m::ms => (if fits m v then coeff m * normalize f (v ^^^ m) else 0) + push f v ms

def packed : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, v => push (packed n) v (starting (pivot v))

def result (m : ℕ) : ℕ := (packed 6 (xMask ^^^ m) / base^63) % base
end OJ.Pack
