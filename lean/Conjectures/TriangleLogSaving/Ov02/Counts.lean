import Conjectures.TriangleLogSaving.Ou01.Assembly
import Conjectures.TriangleLogSaving.Ou02.Winners
import Conjectures.TriangleLogSaving.Ov02.Defs

/- Numeric part of OV02. The masks and indexing are those of the verified
   OU01 and OU02 tables by rrnadesuwa and wcwishson respectively. -/
namespace OV2
open Finset PairErasure

def crosses (a b : ℕ) : Bool :=
  let w := a &&& b
  w != 0 && w != a && w != b

def edges := (fam ×ˢ fam).filter fun p =>
  p.1 < p.2 ∧ crosses (code p.1) (code p.2) = true

def losses (p : ℕ × ℕ) := (range 42).filter fun k =>
  crosses (code p.1) (OU02.mark (OU02.winner k)) &&
    crosses (code p.2) (OU02.mark (OU02.winner k))

def freq (n : ℕ) := (edges.filter fun p => (losses p).card = n).card

set_option maxRecDepth 16000 in
set_option maxHeartbeats 50000000 in
theorem sizeMasks : (∀ i ∈ I, (row i).card ≤ 56 ∧ OU02.mark (row i) = code i) ∧
    (∀ k ∈ range 42, (OU02.winner k).card ≤ 4) := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 100000000 in
theorem numerical :
    (28,29) ∈ edges ∧ (losses (28,29)).card = 0 ∧
    freq 0 = 145 ∧ freq 1 = 36 ∧ freq 2 = 3 ∧ freq 3 = 3 ∧
    ∀ p ∈ edges, (losses p).card ≤ 3 := by
  decide +kernel

end OV2
