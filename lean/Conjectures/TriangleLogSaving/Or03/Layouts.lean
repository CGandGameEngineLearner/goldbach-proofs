import Conjectures.TriangleLogSaving.Or03.Test
import Conjectures.TriangleLogSaving.Or03.Roots

namespace OR03
open Finset

def trials : List Trial := [(0,92,0,126),(12,46,12,126),(46,43,46,47),(63,34,63,95),(91,37,91,62),(126,0,126,42),(148,100,148,134),(158,112,158,139),(164,99,164,121),(14,126,15,117),(32,80,42,139),(55,154,101,108),(90,140,40,142)]

def options (t : Trial) : List (ℕ × ℕ) :=
  let (x,y,z,u) := t
  if x = z then [(2^x, 2^y ||| 2^u), (2^y ||| 2^u, 2^x)]
  else [(2^x, 2^y ||| (2^z ||| 2^u)), (2^x ||| (2^z ||| 2^u), 2^y),
    (2^y, 2^x ||| (2^z ||| 2^u)), (2^y ||| (2^z ||| 2^u), 2^x)]

def layouts : List Trial → List (ℕ × ℕ)
  | [] => [(0,0)]
  | t :: l => (options t).flatMap fun p =>
    ((layouts l).map fun q => (p.1 ||| q.1,p.2 ||| q.2)).filter fun v => (v.1 &&& v.2) == 0

def groups : List (List Trial) :=
  ((List.sublistsLen 2 trials).reverse.filter fun g => g.any (fun t => decide (t ∈ W))) ++
  (List.sublistsLen 3 (trials.filter fun t => decide (t ∉ W))).reverse

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
lemma enumerated : groups.flatMap layouts = roots := by
  apply eq_of_beq
  decide +kernel

end OR03
