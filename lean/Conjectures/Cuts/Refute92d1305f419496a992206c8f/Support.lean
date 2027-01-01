import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Energy
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Admit

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AsymG

open scoped Topology


def noise (n D : ℕ) (C : Finset ℕ) := ((C \ B n) ∪ (B n \ C)) ∪
 (flip n (move n D \ keep n D C) ∪ flip n ((move n D \ keep n D C).image (· + D)))
def whole (n D : ℕ) (C : Finset ℕ) := noise n D C ∪
 (flip n (move n D) ∪ flip n ((move n D).image (· + D)))

def ready (n : ℕ) (C : Finset ℕ) : Prop := admissible n C ∧
 (∑ x ∈ B n, x) = ∑ x ∈ C, x ∧
 (C \ B n).card + (B n \ C).card + 4*(A n ∩ B n).card = 4*(A n ∩ C).card

end AsymG
