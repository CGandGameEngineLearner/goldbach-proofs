import Conjectures.TriangleLogSaving.Ot01.Row
import Conjectures.TriangleLogSaving.Ok01.Weights

namespace OT01.Exclusion
open Finset

/- An entry (i,j,s) names two retained rows. The four bits of s specify
   which of the new cuts and then the retained rows to complement before
   applying the OK01 five-cell test. -/
def plans : List (ℕ × ℕ × ℕ) :=
  [(3,10,3), (8,10,12), (0,17,0), (5,12,0), (2,11,0), (6,15,0), (4,9,0), (12,24,0)]

lemma legal : ∀ z ∈ plans, z.1 ∈ I \ L ∧ z.2.1 ∈ I \ L ∧ z.1 < z.2.1 := by
  decide +kernel

def conflict (x y : ℕ) (z : ℕ × ℕ × ℕ) : Bool :=
  let s := z.2.2
  K.bmCheck (K.bmFlip x (s.testBit 0)) (K.bmFlip y (s.testBit 1))
    (K.bmFlip (K.code false z.1) (s.testBit 2))
    (K.bmFlip (K.code false z.2.1) (s.testBit 3))

end OT01.Exclusion

namespace OT01

def compatible (x y : ℕ) : Bool :=
  (x == y) || !(Exclusion.plans.any (Exclusion.conflict x y))

end OT01
