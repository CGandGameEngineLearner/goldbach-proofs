import Conjectures.TriangleLogSaving.Of04.Books

namespace OF04
open OF05

def checked (t : Bool) (check : Bool → Pattern → Book → Bool) : Bool :=
  (patterns.zip (books t)).all fun r => check t r.1 r.2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 240000000 in
lemma checkSound : ∀ t : Bool, checked t soundBook = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 240000000 in
lemma checkCovers : ∀ t : Bool, checked t covers = true := by decide +kernel

set_option maxRecDepth 16384 in
lemma enough : patterns.all plenty = true := by decide +kernel

end OF04
