import Conjectures.TriangleLogSaving.Oe03.HiQData

namespace O3.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S M : Finset ℕ}


/- With two independent zero labels, a preferred representative is checked
against three weights from their span and the common set of moved points. -/
def proper (p : Atom × Atom) (b : Atom) : Bool :=
  usable p b.t && fits p.1 p.2 b && near b

def pool4 (p : Atom × Atom) : List Atom :=
  ((patterns ++ fours).flatMap cells).filter (proper p)

def absent (p : Atom × Atom) : Bool :=
  ss.all fun b => !proper p b

def separate (p : Atom × Atom) : Bool :=
  (pool4 p).all fun b => (pool4 p).all fun c => b.y == c.y || !joined b c

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
theorem absent_ok : bases.all absent = true := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
theorem separate_ok : bases.all separate = true := by decide +kernel

end O3.Hi
