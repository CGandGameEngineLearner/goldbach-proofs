import Conjectures.TriangleLogSaving.Os01.Test

namespace OS01
open Finset


def options (t : Trial) : List (ℕ × ℕ) :=
  let (x,y,z,u) := t
  if x = z then [(2^x, 2^y ||| 2^u), (2^y ||| 2^u, 2^x)]
  else [(2^x, 2^y ||| (2^z ||| 2^u)), (2^x ||| (2^z ||| 2^u), 2^y),
    (2^y, 2^x ||| (2^z ||| 2^u)), (2^y ||| (2^z ||| 2^u), 2^x)]

def layouts : List Trial → List (ℕ × ℕ)
  | [] => [(0,0)]
  | t :: l => (options t).flatMap fun p =>
    ((layouts l).map fun q => (p.1 ||| q.1,p.2 ||| q.2)).filter fun v => (v.1 &&& v.2) == 0


end OS01
