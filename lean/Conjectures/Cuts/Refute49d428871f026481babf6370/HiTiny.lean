import Conjectures.Cuts.Refute49d428871f026481babf6370.HiCloud
namespace RH.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S : Finset ℕ}

def markers : List ℕ := [164,61,108,105,107,119,155,68,101,126,156,48,120]

def tailTest (j : ℕ) (a b c : Atom) : Bool :=
  (List.range 175).all fun i =>
    markers.idxOf i != j || !(b.y ||| c.y).testBit i ||
    (triples (ep i)).all fun l => l.length != 3 || l.contains i || (cells (i::l)).all (clear a b c)

def pairTest (j : ℕ) (a : Atom) : Bool :=
  let ys := ss.filter (pick a)
  ys.all fun b => ys.all fun c =>
    !decide (b.t < c.t) || !link a b c || tailTest j a b c

def testBlock (j : ℕ) := zs.all (pairTest j)

end RH.Hi

