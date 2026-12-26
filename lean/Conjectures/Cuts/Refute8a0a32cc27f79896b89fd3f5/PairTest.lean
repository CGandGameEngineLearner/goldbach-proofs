import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.Probes
import Conjectures.TriangleLogSaving.Ok01.Weights

namespace OT03.Exclusion
open Finset

/- An entry (i,j,s) names two retained rows. The four bits of s specify
   which of the new cuts and then the retained rows to complement before
   applying the OK01 five-cell test. -/
def plans : List (ℕ × ℕ × ℕ) :=
  [(3,10,3), (8,10,12), (5,12,0), (0,17,0), (4,9,0), (2,11,0), (6,15,0)]

lemma legal : ∀ z ∈ plans, z.1 ∈ I \ L ∧ z.2.1 ∈ I \ L ∧ z.1 < z.2.1 := by
  decide +kernel

def conflict (x y : ℕ) (z : ℕ × ℕ × ℕ) : Bool :=
  let s := z.2.2
  K.bmCheck (K.bmFlip x (s.testBit 0)) (K.bmFlip y (s.testBit 1))
    (K.bmFlip (K.code false z.1) (s.testBit 2))
    (K.bmFlip (K.code false z.2.1) (s.testBit 3))

def light (k : ℕ) : Bool := k == 3 || k == 4 || k == 5

def allowed (x y : ℕ × ℕ) : Bool :=
  light x.2 && light y.2 &&
  [10,11,12,13].any fun i => !(flag x.1 i) && !(flag y.1 i)

def check (x y : ℕ × ℕ) : Bool :=
  (x.2 == y.2 || allowed x y) || (x.1 != y.1 && plans.any (conflict x.1 y.1))

def scan : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: xs => xs.all (check x) && scan xs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 64000000 in
theorem complete : scan special = true := by
  decide +kernel

end OT03.Exclusion
