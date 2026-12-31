import Conjectures.TriangleLogSaving.Gj08.Sieve
import Conjectures.TriangleLogSaving.Gj08.SegmentB0
import Conjectures.TriangleLogSaving.Gj08.SegmentB1
import Conjectures.TriangleLogSaving.Gj08.SegmentB2
import Conjectures.TriangleLogSaving.Gj08.SegmentB3
import Conjectures.TriangleLogSaving.Gj08.SegmentB4
import Conjectures.TriangleLogSaving.Gj08.SegmentB5
import Conjectures.TriangleLogSaving.Gj08.SegmentB6
import Conjectures.TriangleLogSaving.Gj08.SegmentB7
import Conjectures.TriangleLogSaving.Gj08.SegmentB8
import Conjectures.TriangleLogSaving.Gj08.SegmentB9
import Conjectures.TriangleLogSaving.Gj08.SegmentB10
import Conjectures.TriangleLogSaving.Gj08.SegmentB11
import Conjectures.TriangleLogSaving.Gj08.SegmentB12
import Conjectures.TriangleLogSaving.Gj08.SegmentB13
import Conjectures.TriangleLogSaving.Gj08.SegmentB14
import Conjectures.TriangleLogSaving.Gj08.SegmentB15
import Conjectures.TriangleLogSaving.Gj08.SegmentB16

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8

def fullB := (Nat.lor (Nat.shiftLeft segmentB0 8000000) (Nat.lor (Nat.shiftLeft segmentB1 8475136) (Nat.lor (Nat.shiftLeft segmentB2 8950272) (Nat.lor (Nat.shiftLeft segmentB3 9425408) (Nat.lor (Nat.shiftLeft segmentB4 9900544) (Nat.lor (Nat.shiftLeft segmentB5 10375680) (Nat.lor (Nat.shiftLeft segmentB6 10850816) (Nat.lor (Nat.shiftLeft segmentB7 11325952) (Nat.lor (Nat.shiftLeft segmentB8 11801088) (Nat.lor (Nat.shiftLeft segmentB9 12276224) (Nat.lor (Nat.shiftLeft segmentB10 12751360) (Nat.lor (Nat.shiftLeft segmentB11 13226496) (Nat.lor (Nat.shiftLeft segmentB12 13701632) (Nat.lor (Nat.shiftLeft segmentB13 14176768) (Nat.lor (Nat.shiftLeft segmentB14 14651904) (Nat.lor (Nat.shiftLeft segmentB15 15127040) (Nat.shiftLeft segmentB16 15602176)))))))))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
theorem correctB : fullB = bmB := by decide +kernel

lemma exactB : bitsOf fullB B := by
  rw [correctB]
  exact specB

end JG8
end
