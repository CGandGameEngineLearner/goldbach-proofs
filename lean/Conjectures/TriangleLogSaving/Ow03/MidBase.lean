import Conjectures.TriangleLogSaving.Ow03.FastPack
import Conjectures.TriangleLogSaving.Ow03.MidPlan
import Conjectures.TriangleLogSaving.Ow03.Probes
import Conjectures.TriangleLogSaving.Ow03.Sound

namespace OW03.Mid
open PairErasure Finset

/- Reduce the projected rank condition to two rows. We use the
   absolute value at the pivot and orient the entire row consistently.
   This lets the kernel batch nonnegative arithmetic on packed rows. -/
def minor (i j b : ℕ) : Vec := det3 u p (fastR b) i j

def packed (i j b : ℕ) : ℤ :=
  det2 p (fastR b) i j * pack u - det2 u (fastR b) i j * pack p +
    det2 u p i j * fastPack b

def weight (i j k b : ℕ) := (minor i j b k).natAbs

def oriented (i j k b : ℕ) : ℕ :=
  ((tops:ℤ) + (if minor i j b k < 0 then -packed i j b else packed i j b)).toNat

def signal (i j k b c : ℕ) : ℕ :=
  let x := weight i j k b
  let y := weight i j k c
  let a := oriented i j k b
  let d := oriented i j k c
  let m := (x*d + tops + y*tops) - (y*a + x*tops)
  ((m &&& lows) + lows) &&& tops

def combined (i j k b c : ℕ) : ℕ :=
  let other := if i == 21 then mask4 u p q (fastR b) i j k else 0
  signal i j k b c ||| other

def test (i j k r : ℕ) : Bool :=
  (catalog r).all fun bc => combined i j k bc.1 bc.2 == tags i j k

def check (tr : Trio × ℕ) : Bool :=
  let i := tr.1.1
  let j := tr.1.2.1
  let k := tr.1.2.2
  if det2 u p i j == 0 then test i k j tr.2 else test i j k tr.2

def chunk (lo n : ℕ) : Bool := ((plans.drop lo).take n).all check

end OW03.Mid
