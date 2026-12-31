import Conjectures.TriangleLogSaving.Lp06.First
import Conjectures.TriangleLogSaving.Lp06.Second
open Finset
namespace BandProof

set_option maxHeartbeats 0 in
theorem pairGcd : ∀ a b, Nat.gcd (keyprod (First.tbl a)) (keyprod (Second.tbl b)) = 1 :=
  by decide +kernel

theorem between (a b : Atom) :
    Disjoint (First.pos a ∪ First.neg a) (Second.pos b ∪ Second.neg b) :=
  separate (First.linKnown a) (Second.linKnown b) (First.known a) (Second.known b) (pairGcd a b)
end BandProof
