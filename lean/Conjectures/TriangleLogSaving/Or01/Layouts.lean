import Conjectures.TriangleLogSaving.Or01.Residual
import Conjectures.TriangleLogSaving.Or01.Roots

namespace OR01
open Finset

def trials : List Trial := [(164,99,164,121),(17,6,17,130),(126,0,126,71),(158,112,158,139),(169,81,169,124),(46,1,46,92),(86,31,86,62),(91,26,91,107)]

def options (t : Trial) : List (ℕ × ℕ) :=
  let (x,y,z,u) := t
  if x = z then [(2^x, 2^y ||| 2^u), (2^y ||| 2^u, 2^x)]
  else [(2^x, 2^y ||| (2^z ||| 2^u)), (2^x ||| (2^z ||| 2^u), 2^y),
    (2^y, 2^x ||| (2^z ||| 2^u)), (2^y ||| (2^z ||| 2^u), 2^x)]

def layouts : List Trial → List (ℕ × ℕ)
  | [] => [(0,0)]
  | t :: l => (options t).flatMap fun p =>
    ((layouts l).map fun q => (p.1 ||| q.1,p.2 ||| q.2)).filter fun v => (v.1 &&& v.2) == 0

def groups : List (List Trial) := residual.flatMap fun t => trials.map fun u => [t,u]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
lemma enumerated : groups.flatMap layouts = roots := by
  apply eq_of_beq
  decide +kernel

end OR01
