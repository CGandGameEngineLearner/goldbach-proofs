import Conjectures.TriangleLogSaving.Or02.Test
import Conjectures.TriangleLogSaving.Or02.Roots

namespace OR02
open Finset

def trials : List Trial := [(46,43,46,47),(91,37,91,62),(148,100,148,134),(158,112,158,139),(164,99,164,121),(55,154,101,108),(0,92,0,126),(126,0,126,42),(32,80,42,139)]

def options (t : Trial) : List (ℕ × ℕ) :=
  let (x,y,z,u) := t
  if x = z then [(2^x, 2^y ||| 2^u), (2^y ||| 2^u, 2^x)]
  else [(2^x, 2^y ||| (2^z ||| 2^u)), (2^x ||| (2^z ||| 2^u), 2^y),
    (2^y, 2^x ||| (2^z ||| 2^u)), (2^y ||| (2^z ||| 2^u), 2^x)]

def layouts : List Trial → List (ℕ × ℕ)
  | [] => [(0,0)]
  | t :: l => (options t).flatMap fun p =>
    ((layouts l).map fun q => (p.1 ||| q.1,p.2 ||| q.2)).filter fun v => (v.1 &&& v.2) == 0

def groups : List (List Trial) := (List.sublistsLen 2 trials).reverse

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma enumerated : groups.flatMap layouts = roots := by
  apply eq_of_beq
  decide +kernel

end OR02
