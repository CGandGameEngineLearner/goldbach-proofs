import Mathlib.Data.Nat.Basic

namespace H5

def loMask (n : ℕ) : ℕ :=
  (2^4096 - 1) / (2^(2^n) + 1)

def combineBit (t : Bool) (u w : ℕ) : ℕ :=
  if t then u &&& w else u ||| w

def stage (n : ℕ) (r : Bool) (v : ℕ) : ℕ :=
  let w := v >>> (2^n)
  let lo := loMask n
  (combineBit r v w &&& lo) ||| ((combineBit (!r) v w &&& lo) <<< (2^n))

def wire (r : Bool) : ℕ → ℕ → ℕ
  | 0, v => v
  | n+1, v => wire r n (stage n r v)

def rankMask : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => rankMask n k |||
      ((if k = 0 then 0 else rankMask n (k-1)) <<< (2^n))

def fastBad (v : ℕ) : ℕ :=
  wire false 12 v &&& wire true 12 v &&& rankMask 12 6

end H5
