import Conjectures.TriangleLogSaving.Oe03.Data

namespace O3
open OE JG13KPrime

def slot (w n : ℕ) := (w >>> (24*n)) % 16777216

/-! The search result is antitone in t for any table contents. Its
validity at the required records is checked by probing each triple. -/
def count : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s => s
  | n+1, w, t, s =>
    let m := s + (1 <<< n)
    if slot w (m-1) < t then count n w t s else count n w t m

def enc (a b c : ℕ) := 65536*a+256*b+c

def locate (w p : ℕ) : Bool :=
  let n := count 8 w p 0
  (n != 0) && (slot w (n-1) == p)

def eval3 (f : ℕ → ℕ) (i j k : ℕ) := f i ^^^ (f j ^^^ f k)

def locate3 (a b c : ℕ) : Bool :=
  locate (directory (eval3 key a b c)) (enc a b c)

def rear (a : ℕ) := rangeSliceAll (a+1) (174-a) fun b =>
  rangeSliceAll (b+1) (174-b) (locate3 a b)

def cost (p : ℕ) := eval3 price (p/65536) ((p/256) % 256) (p % 256)

def pricePass (f v p : ℕ) : Bool :=
  !(priceOK (v ^^^ cost p)) ||
  (f == enc 21 22 44 && p == enc 96 102 122) ||
  (f == enc 30 37 47 && p == enc 103 121 173)

def examine (i j k : ℕ) : Bool :=
  let w := directory (10 ^^^ eval3 key i j k)
  let t := (k+1)*65536
  rangeAll (count 8 w t 0) (fun z => pricePass (enc i j k) (eval3 price i j k) (slot w z))

def mid (i j : ℕ) := rangeSliceAll (j+1) (171-j) (examine i j)

def front (i : ℕ) := rangeSliceAll (i+1) (170-i) (mid i)

end O3
