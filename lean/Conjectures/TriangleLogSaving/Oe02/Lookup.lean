import Conjectures.TriangleLogSaving.Oe02.BucketB

namespace OE
open JG13KPrime

def found : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n+1, w, p =>
    let q := w % 65536
    if q < p then false else (q == p) || found n (w >>> 16) p

def passes : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n+1, w, t, v =>
    let p := w % 65536
    if p < t then true else
      !priceOK (v ^^^ (price (p/256) ^^^ price (p % 256))) && passes n (w >>> 16) t v

def triple (i j k : ℕ) : Bool :=
  passes 11 (bucket (10 ^^^ (key i ^^^ (key j ^^^ key k)))) (max 1 (256*k))
    (price i ^^^ (price j ^^^ price k))

def checkFirst (i : ℕ) : Bool :=
  rangeSliceAll i (176-i) fun j => rangeSliceAll j (176-j) (triple i j)

def checkPair (a : ℕ) : Bool :=
  let u := min 175 (a+1)
  rangeSliceAll u (176-u) fun b => found 11 (bucket (key a ^^^ key b)) (256*a+b)

end OE
