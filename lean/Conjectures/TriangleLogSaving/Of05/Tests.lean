import Conjectures.TriangleLogSaving.Of05.Examples

namespace OF05
open OA07Frame Finset

def blocks (p : Pattern) (a b : ℕ) : Bool :=
  p.flips.any fun i =>
    (!(rb i).testBit a && !(rb i).testBit b) ||
    ((rb i).testBit a && (rb i).testBit b &&
      (rows i).any fun x => x != a && x != b && p.d x != 0)

def passes (p : Pattern) (a b : ℕ) : Bool :=
  p.d a + p.d b != 0 && blocks p a b

def allPass (a b : ℕ) := patterns.all fun p => passes p a b

def fails (a b : ℕ) : Bool :=
  (patterns.any fun p => p.d a + p.d b == 0) ||
  (examples.any fun z => z.a == a && z.b == b)

set_option maxRecDepth 8192 in
lemma test135 : allPass 134 135 = true := by decide +kernel

set_option maxRecDepth 8192 in
lemma test150 : (patterns.all fun p => p.er == 118 || passes p 134 150) = true := by decide +kernel

set_option maxRecDepth 8192 in
lemma miss150 : (patterns.any fun p => p.er == 118 && p.d 134 + p.d 150 == 0) = true := by
  decide +kernel

end OF05
