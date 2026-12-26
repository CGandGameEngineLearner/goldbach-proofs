import Conjectures.TriangleLogSaving.Oe02.HiExtend

namespace OE.Hi
open Finset

def candidates (a : Atom) : List Atom :=
  ss.filter fun b => decide (b.t < a.t ^^^ b.t) && agrees a b

def lineFit (a b c : Atom) : Bool :=
  b.y != c.y && agrees b c && agrees (plus a b) c

def noLineAt (a : Atom) : Bool :=
  (candidates a).all fun b => (candidates a).all fun c =>
    !lineFit a b c || (triples 0).all (finalRow a b c)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 40000 in
private theorem first_part : (zs.take 6).all noLineAt = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 40000 in
private theorem second_part : (zs.drop 6).all noLineAt = true := by decide +kernel

theorem line_check : zs.all noLineAt = true := by
  have he : (zs.take 6 ++ zs.drop 6).all noLineAt = true := by
    rw [List.all_append, first_part, second_part]
    rfl
  rwa [List.take_append_drop] at he

end OE.Hi
