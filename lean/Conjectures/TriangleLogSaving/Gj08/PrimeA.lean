import Conjectures.TriangleLogSaving.Gj08.Sieve
import Conjectures.TriangleLogSaving.Gj08.SegmentA0
import Conjectures.TriangleLogSaving.Gj08.SegmentA1
import Conjectures.TriangleLogSaving.Gj08.SegmentA2
import Conjectures.TriangleLogSaving.Gj08.SegmentA3
import Conjectures.TriangleLogSaving.Gj08.SegmentA4
import Conjectures.TriangleLogSaving.Gj08.SegmentA5
import Conjectures.TriangleLogSaving.Gj08.SegmentA6
import Conjectures.TriangleLogSaving.Gj08.SegmentA7
import Conjectures.TriangleLogSaving.Gj08.SegmentA8
import Conjectures.TriangleLogSaving.Gj08.SegmentA9
import Conjectures.TriangleLogSaving.Gj08.SegmentA10
import Conjectures.TriangleLogSaving.Gj08.SegmentA11
import Conjectures.TriangleLogSaving.Gj08.SegmentA12
import Conjectures.TriangleLogSaving.Gj08.SegmentA13
import Conjectures.TriangleLogSaving.Gj08.SegmentA14
import Conjectures.TriangleLogSaving.Gj08.SegmentA15
import Conjectures.TriangleLogSaving.Gj08.SegmentA16

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8

def fullA := (Nat.lor (Nat.shiftLeft segmentA0 8000000) (Nat.lor (Nat.shiftLeft segmentA1 8475136) (Nat.lor (Nat.shiftLeft segmentA2 8950272) (Nat.lor (Nat.shiftLeft segmentA3 9425408) (Nat.lor (Nat.shiftLeft segmentA4 9900544) (Nat.lor (Nat.shiftLeft segmentA5 10375680) (Nat.lor (Nat.shiftLeft segmentA6 10850816) (Nat.lor (Nat.shiftLeft segmentA7 11325952) (Nat.lor (Nat.shiftLeft segmentA8 11801088) (Nat.lor (Nat.shiftLeft segmentA9 12276224) (Nat.lor (Nat.shiftLeft segmentA10 12751360) (Nat.lor (Nat.shiftLeft segmentA11 13226496) (Nat.lor (Nat.shiftLeft segmentA12 13701632) (Nat.lor (Nat.shiftLeft segmentA13 14176768) (Nat.lor (Nat.shiftLeft segmentA14 14651904) (Nat.lor (Nat.shiftLeft segmentA15 15127040) (Nat.shiftLeft segmentA16 15602176)))))))))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
theorem correctA : fullA = bmA := by decide +kernel

lemma exactA : bitsOf fullA A := by
  rw [correctA]
  exact specA

end JG8
end
