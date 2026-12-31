import Conjectures.TriangleLogSaving.Hj05.CodeTable
import Conjectures.TriangleLogSaving.Hj05.DataP
import Conjectures.TriangleLogSaving.Hj05.DataQ

namespace H5

def validWord (i w : ℕ) : Bool :=
  let m := w &&& 2047
  let a := (w >>> 11) &&& 127
  let b := (w >>> 18) &&& 127
  let c := (w >>> 25) &&& 127
  let v := available dataP dataQ (joint fastCol a b c) (center i)
  decide (a < 127 ∧ ((b = 127 ∧ c = 127) ∨ (b < a ∧ (c = 127 ∨ c < b)))) &&
  decide (bits 12 m = 6) && run 12 m v && run 12 (4095-m) v

def batch : ℕ → ℕ → ℕ → Bool
  | 0, i, w => validWord i w
  | h+1, i, w => batch h i (w &&& ones (32 <<< h)) &&
      batch h (i+(1 <<< h)) (w >>> (32 <<< h))

end H5
